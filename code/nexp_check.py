"""One physical realization test for the three-switch construction; Python >= 3.10.

Test both input polarities and constant Skolem choices; use a normalized
counterexample CNF with 3 controls and no auxiliary Y variables. This is a
test of the specified tables, NOT an enumeration of all realizations.
Run: python -I -B nexp_check.py
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random
from time import monotonic
import os


def instance():
    # Controls 0..2 are U bits using phase (1,0,1), 3..5 are guards.
    # Controls 6..11 govern one anchor and its forbidden literal each.
    groups, signs, layers, switch = [], [], [], {}
    def gate(g,s):
        groups.append(g)
        signs.append(s)
        return len(groups)-1
    for i in range(3):
        layers.append([gate(3+i,0)])
        r=gate(-1,0)
        layers.append([r])
        # A^1 is in the group of the negative literal; A^0 in the positive.
        A1,A0=gate(6+2*i,1),gate(7+2*i,1)
        layers.append([A1,A0])
        switch[r]=(i,A1,A0)
    for i in range(3):
        xp,xm=gate(7+2*i,0),gate(6+2*i,0)
        up,um=gate(i,1^phase[i]),gate(i,phase[i])
        # Counterexample: X1 != U1 AND X2 == U2 AND X3 != U3.
        layers.extend([[xp,up],[xm,um]] if i!=1 else [[xp,um],[xm,up]])
    edges={(i,j) for a,b in zip(layers,layers[1:]+layers[:1]) for i in a for j in b}
    edges.update((i,j) for i,g in enumerate(groups) if g>=0 for j,h in enumerate(groups)
                 if g==h and i!=j)
    assert len(groups)==24 and len(set(groups))==13
    return groups,sorted(edges),signs,switch


def f(i,p,good):
    u=p^phase[i]
    if good:
        return (u,0,1)[i]
    return (1^u,u,1^u)[i]


def cycle(graph, present):
    """Return one tuple of vertices of a directed cycle, or ()."""
    done, stack = set(), []
    def dfs(i):
        if i in stack:
            return tuple(stack[stack.index(i):])
        if i in done or i not in present:
            return ()
        stack.append(i)
        for j in graph[i]:
            ans = dfs(j)
            if ans:
                return ans
        stack.pop()
        done.add(i)
        return ()
    for i in present:
        ans = dfs(i)
        if ans:
            return ans
    return ()


def _build(groups,edges,signs,sw,good):
    V = len(groups)
    G = max(groups)+1

    p = {f"p{g}":g for g in range(G)}
    x = [f"x{i}" for i in range(V)]
    wire, use, tx = {}, defaultdict(list), {}
    ctr = 0
    def emit(k,u,v,w,fn,extra=()):
        word=(u,v,w)+extra
        assert k in word and len(set(word))==len(word)
        wire[k]=word
        tx[k]=sum(fn(*[(s>>j)&1 for j in range(len(word))])<<s for s in range(1<<len(word)))
        for j in wire[k]:
            use[j].append(k)
        return k
    def xor(k,u,v):
        return emit(k,k,u,v,lambda a,b,c:a^b^c)
    def choose(k,g,a,c):
        return emit(k,g,a,c,lambda g,a,c:c if g else a)
    transfers, leaves = [], {}
    def relay(j):
        nonlocal ctr
        a,b,c,d,q = [f"{s}{ctr}" for s in "abcdq"]
        ctr += 1
        xor(q,a,b)
        xor(a,x[j],c)
        xor(b,x[j],d)
        choose(c,x[j],a,c)
        choose(d,x[j],b,d)
        transfers.append((x[j],q,a,b,c,d))
        return q
    for i,j in edges:
        leaves[i,j] = relay(j)
    branches = []
    switches=[]
    for i in range(V):
        if i in sw:
            j,A1,A0=sw[i]
            z1,z0=f"plus{j}",f"minus{j}"
            q1,q0=leaves[i,A1],leaves[i,A0]
            switches.append((x[i],z1,z0,q1,q0))
            xor(x[i],z1,q1)
            emit(z0,x[i],z0,q0,lambda a,b,c:a^b^c)
            emit(z1,f"p{j}",f"p{j+3}",z1,
                 lambda P,S,a,b:P^(a if f(j,P,good)^S else b), (z0,))
            continue
        leaf = [v for (k,_),v in leaves.items() if k == i]
        while len(leaf) > 1:
            z,u,v = f"w{len(branches)}",leaf.pop(),leaf.pop()
            branches.append((z,u,v))
            leaf.append(xor(z,u,v))
        emit(x[i],x[i],f"p{groups[i]}",leaf[0],lambda a,b,c:a^((b==signs[i]) & c))
    aux = []
    indeg = Counter(j for _,j in edges)
    for k,g in p.items():
        dest = sorted((i for i,h in enumerate(groups) if h==g), key=indeg.get)
        if len(dest)==1:
            assert dest[0]+1 in sw
            dest.append(dest[0]+1)
        u,v = relay(dest[0]),relay(dest[1])
        t,r = xor(f"t{g}",u,v),xor(f"r{g}",u,v)
        xor(k,t,r)
        aux.append((k,t,r))
    assert set(use) == set(tx) and len(tx) == 6*len(edges)+13*G+len(sw)
    # Copy order is the order of occurrence for each symbol.
    ids = {}
    owner = {}
    for sym, hits in use.items():
        if sym in p:
            ids[sym] = [len(owner)]
        else:
            ids[sym] = list(range(len(owner),len(owner)+len(hits)))
        for j in ids[sym]:
            owner[j] = sym
    def idx(k,sym):
        return ids[sym][0 if sym in p else use[sym].index(k)]
    rs = [tuple(idx(k,v) for v in w) for k,w in wire.items()]
    tb = list(tx.values())
    mat = {idx(k,k):row for k,row in zip(wire,rs)}
    for sym, path in ids.items():
        pivot = idx(sym,sym)
        for a,b in zip(path,path[1:]):
            rs.append((a,b))
            tb.append(6)
            mat[a if a < pivot else b] = (a,b)
    pc = [ids[k][0] for k in p]
    detail = wire, owner, ids, p, x, aux, branches, leaves, transfers, mat, switches
    return rs, tb, pc, detail


def inspect(groups,edges,signs,sw,good):
    rs,tb,pc,meta = _build(groups,edges,signs,sw,good)
    wire,owner,ids,p,x,aux,branches,leaves,transfers,mat,switches = meta
    n = 18*len(edges) + 39*len(pc) - len(groups) + 3*len(sw)
    assert len(rs)==len(tb)==len(mat)==len(owner)==n
    assert set(mat)==set(range(n))
    assert max(map(len,ids.values())) <= 21
    deg = Counter(j for r in rs for j in r)
    assert {j for j,d in deg.items() if d==4}==set(pc[:3])
    assert 2 <= min(deg.values()) <= max(deg.values()) <= 4
    assert sum(len(r)==4 for r in rs)==3
    assert len(set(j for r in rs if len(r)==4 for j in r))==12
    assert len({(min(a,b),max(a,b)) for r in rs for a in r for b in r if a<b}) == sum(
        len(r)*(len(r)-1)//2 for r in rs)
    assert set(Counter(j for r in rs if len(r)>=3 for j in r if j not in pc).values())=={1}
    rev = {j:[] for j in mat}
    for a,vs in mat.items():
        assert a in vs
        for j in vs:
            rev[j].append(a)
    for graph in (mat,rev):
        got = {0}
        todo = [0]
        while todo:
            for j in graph[todo.pop()]:
                if j not in got:
                    got.add(j)
                    todo.append(j)
        assert len(got)==n
    for r,t in zip(rs,tb):
        for j in range(len(r)):
            assert any(((t >> i)^(t >> (i^(1<<j)))) & 1 for i in range(1<<len(r)))
    return rs,tb,pc,meta


def ev(rs,tb,X):
    return [(t >> sum(X[j] << i for i,j in enumerate(r))) & 1 for r,t in zip(rs,tb)]


def collision(data, control, cyc):
    rs,tb,pc,meta = data
    wire,owner,ids,p,x,aux,branches,leaves,transfers,mat,switches = meta
    d = {s:0 for s in ids}
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        d[x[i]]=1
        d[leaves[i,j]]=1
    for z,u,v in branches:
        d[z] = d[u]^d[v]
    for j,z1,z0,q1,q0 in switches:
        d[z1]=d[j]^d[q1]
        d[z0]=d[j]^d[q0]
    for j,q,a,b,c,r in transfers:
        assert not d[q] or d[j]
        d[a]=d[q]
        d[c]=d[j]^d[a]
        d[r]=d[j]
    X = [None]*len(rs)
    for j,v in zip(pc,control):
        X[j]=v
    for row,t in zip(rs,tb):
        if len(row)==2:
            continue
        delta = sum(d[owner[j]] << k for k,j in enumerate(row))
        for w in range(1<<len(row)):
            if ((t>>w)^(t>>(w^delta))) & 1:
                continue
            if any(X[j] is not None and X[j] != ((w>>k)&1) for k,j in enumerate(row)):
                continue
            for k,j in enumerate(row):
                X[j]=(w>>k)&1
            break
        else:
            raise AssertionError("no compatible base")
    Y = [u^d[owner[j]] for j,u in enumerate(X)]
    assert X!=Y and ev(rs,tb,X)==ev(rs,tb,Y)


def recover(data, control, rng):
    rs,tb,pc,meta = data
    wire,owner,ids,p,x,aux,branches,leaves,transfers,mat,switches = meta
    n = len(rs)
    X = [rng.randrange(2) for _ in range(n)]
    for j,v in zip(pc,control):
        X[j]=v
    out = ev(rs,tb,X)
    offset = [0]*n
    for r,z in zip(rs,out):
        if len(r)==2:
            a,b = r
            offset[b]=offset[a]^z
    known = {}
    ix = {k:i for i,k in enumerate(wire)}
    for group in aux:
        s=0
        for k in group:
            s ^= out[ix[k]]
            for j in rs[ix[k]]:
                s ^= offset[j]
        known[group[0]]=s
    # Propagate the individual truth-table constraints to a fixed point.
    todo = set(range(len(wire)))
    while len(known)<len(wire):
        before = len(known)
        for i in list(todo):
            r,t = rs[i],tb[i]
            partial = [(k,known[owner[j]]^offset[j]) for k,j in enumerate(r) if owner[j] in known]
            if len(partial)==len(r):
                todo.remove(i)
                continue
            vals = [w for w in range(1<<len(r)) if (t>>w)&1 == out[i] and
                    all((w>>k)&1 == val for k,val in partial)]
            assert vals
            for k,j in enumerate(r):
                v = {(w>>k)&1 for w in vals}
                if len(v)==1:
                    known[owner[j]]=v.pop()^offset[j]
        assert len(known)>before
    assert all(known[owner[j]]^offset[j]==v for j,v in enumerate(X))


def check_local():
    # Any truth table for the two-bit slice F, not just the proposed selector.
    def allowed(t, n):
        return sum(1<<d for d in range(n) if any(
            ((t>>x)^(t>>(x^d)))&1==0 for x in range(n)))
    tables=Counter(allowed(t,8) for t in range(256)
                   if t.bit_count()==4 and all(any(
                       ((t>>x)^(t>>(x^(1<<j))))&1 for x in range(8))
                       for j in range(3)))
    slices=Counter(allowed(t,4) for t in range(16))
    assert sum(tables.values())==58 and sum(slices.values())==16
    rigid=stable=0
    for a,b,h in product(tables,tables,slices):
        mult=tables[a]*tables[b]*slices[h]
        def ok(x,w,u,v):
            return ((h>>w)&1 and (a>>(x+2*(w&1)+4*u))&1 and
                    (b>>(x+2*(w>>1)+4*v))&1)
        if any(ok(1,w,0,0) for w in range(4)):
            continue
        rigid+=mult
        assert any(ok(1,w,i,1-i) for i in (0,1) for w in range(4))
        if not any(ok(0,w,0,0) for w in range(1,4)):
            stable+=mult
    print(f"local triples=53824 rigid={rigid} stable={stable} PASS")


def check(good):
    groups,edges,signs,sw=instance()
    data=inspect(groups,edges,signs,sw,good)
    reg=defaultdict(list)
    for i,j in edges:
        if i not in sw:
            reg[i].append(j)
    cases=defaultdict(set)
    fails=[]
    decoded=0
    rng=Random(20261214)
    for idx,p in enumerate(product(range(2),repeat=12)):
        if idx % 128 == 0:
            guard()
        for i,(j,A1,A0) in sw.items():
            reg[i]=[A1 if f(j,p[j],good)^p[3+j] else A0]
        present = {i for i,g in enumerate(groups) if g<0 or signs[i]==p[g]}
        path=cycle(reg,present)
        cases[p[:6]].add(bool(path))
        if path:
            fails.append((p,path))
        elif idx in (0,1,123,2304,4095):
            recover(data,p,rng)
            decoded+=1
    assert len(cases)==64
    for c,realized in cases.items():
        x=[f(i,c[i],good) for i in range(3)]
        u=[c[i]^phase[i] for i in range(3)]
        bad=not any(c[3:]) and x[0]!=u[0] and x[1]==u[1] and x[2]!=u[2]
        assert (True in realized)==bad
    assert bool(fails)==(not good)
    for p,path in fails:
        collision(data,p,path)
    print(f"good={good} V={len(groups)} E={len(edges)} G=12 n={len(data[0])} "
          f"controls=4096 explicit_collisions={len(fails)} decoded={decoded} PASS")
    guard()


def guard():
    if monotonic() > deadline:
        raise TimeoutError("5 s budget")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    if os.name=="nt":
        import ctypes
        k=ctypes.WinDLL("kernel32",use_last_error=True)
        if not k.SetPriorityClass(ctypes.c_void_p(-1),0x4000):
            raise RuntimeError("BelowNormal priority unavailable")
    phase=(1,0,1)
    deadline=monotonic()+5
    check_local()
    check(True)
    check(False)
