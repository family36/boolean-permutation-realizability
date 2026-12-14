"""One end-to-end test of the subcubic reduction, not a completeness proof.

phi=(x or y) and (not x or not y) and y.  For x=1, phi cannot hold;
for x=0 it holds at y=1.  Enumerate 32 settings of five gate pairs.
Use python -I -B subcubic_check.py (no other modules from this directory).
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random
from time import monotonic
import os


pairs = [('L','R'), ('T','XM'), ('F','XP'), ('YA','YB1'), ('YC','YB2')]
gates = {v:(f'p{i}',sign) for i,pair in enumerate(pairs) for sign,v in enumerate(pair)}
stages = [[['L','P','T'],['N','R','F']], [['XP'],['YA']], [['XM'],['YB1','YB2']], [['YC']]]
edges = {(a,b) for layer in stages for path in layer for a,b in zip(path,path[1:])}
for layer,nxt in zip(stages,stages[1:]+stages[:1]):
    edges.update((u[-1],v[0]) for u in layer for v in nxt)
for u,v in pairs:
    edges.update(((u,v),(v,u)))
edges = sorted(edges)


def graph_cycle(truth, ctrl):
    # Gate vertices are always retained, but lose all outgoing ordinary arcs
    # if inactive.  P may depend on R even when P is not the chosen route.
    on = {f'p{i}':v for i,v in enumerate(ctrl)}
    outgoing = defaultdict(list)
    for u,v in edges:
        if u in gates:
            p,sign=gates[u]
            if on[p]!=sign:
                continue
        elif (u=='P')!=truth:
            continue
        outgoing[u].append(v)
    outgoing['P'].append('R')
    done,stack=set(),[]
    def dfs(u):
        if u in stack:
            return tuple(stack[stack.index(u):])
        if u in done:
            return ()
        stack.append(u)
        for v in outgoing[u]:
            path=dfs(v)
            if path:
                return path
        stack.pop()
        done.add(u)
        return ()
    for i in list(gates)+['P','N']:
        seq=dfs(i)
        if seq:
            assert not truth and 'N' in seq and 'P' not in seq
            return seq
    return ()


def build(truth):
    rows, table, incid = {},{},defaultdict(list)
    def emit(k,word,fn=lambda a,b,c:a^b^c):
        assert k not in rows and k in word
        rows[k]=word
        table[k]=sum(fn(a,b,c)<<(a+2*b+4*c) for a,b,c in product(range(2), repeat=3))
        for j,v in enumerate(word):
            incid[v].append((k,j))
        return k
    H=[]
    def relay(j):
        q,h,k,c,d=[f'{name}{len(H)}' for name in 'qhkcd']
        emit(q,(q,h,k))
        emit(h,(j,h,c))
        emit(k,(j,k,d))
        emit(c,(j,h,c),lambda z,a,b:b if z else a)
        emit(d,(j,k,d),lambda z,a,b:b if z else a)
        H.append((j,q,h,k,c,d))
        return q
    leaves={(v,w):relay(w) for v,w in edges}
    branches=[]
    for v,(p,sign) in gates.items():
        L=[q for (w,_),q in leaves.items() if w==v]
        while len(L)>1:
            b,u,w=f'w{len(branches)}',L.pop(),L.pop()
            branches.append((b,u,w))
            L.append(emit(b,(b,u,w)))
        emit(v,(v,p,L[0]),lambda a,b,c:a^((b==sign)&c))
    U=leaves['P','T']
    V=leaves['N','R']
    fn=lambda a,b,c:b if c else a
    emit('a',('P',U,'a'))
    emit('N',('N',V,'b'))
    if truth:
        emit('P',('P','P','N'))
        emit('b',('a','a','b'),fn)
    else:
        emit('P',('P','P','N'),fn)
        emit('b',('a','a','b'))
    aux=[]
    for i,(v,w) in enumerate(pairs):
        u1,u2=relay(v),relay(w)
        p,t,r=f'p{i}',f't{i}',f'r{i}'
        emit(t,(t,u1,u2))
        emit(r,(r,u1,u2))
        emit(p,(p,r,t))
        aux.append((p,t,r))
    assert len(rows)==len(incid)==6*len(edges)+2+13*len(pairs)
    # Distinct copies even within one row. Separate the two repeated
    # positions of P and of a by the corresponding slot from row 'a'.
    slot,owner,paths={},[],{}
    for v,occ in incid.items():
        if v in ('P','a'):
            middle=[s for s in occ if s[0]=='a']
            ends=[s for s in occ if s[0]==('P' if v=='P' else 'b')]
            assert len(middle)==1 and len(ends)==2
            occ=ends[:1]+middle+ends[1:]+[s for s in occ if s not in middle+ends]
        assert len(occ)>=2
        if v.startswith('p'):
            assert len(occ)==3
            for s in occ:
                slot[s]=len(owner)
            paths[v]=[len(owner)]
            owner.append(v)
        else:
            paths[v]=[]
            for s in occ:
                slot[s]=len(owner)
                paths[v].append(len(owner))
                owner.append(v)
    physical={k:tuple(slot[k,j] for j in range(3)) for k in rows}
    mats={slot[k,word.index(k)]:physical[k] for k,word in rows.items()}
    for v,chain in paths.items():
        pivot=slot[v,rows[v].index(v)]
        for a,b in zip(chain,chain[1:]):
            id_=a if a<pivot else b
            mats[id_]=physical[id_]=(a,b)
            table[id_]=6
    n=18*len(edges)+6+37*len(pairs)
    assert n==len(physical)==len(owner)==len(table)==len(mats)
    deg=Counter(v for r in physical.values() for v in r)
    assert set(deg.values())=={2,3}
    assert len({tuple(sorted((a,b))) for r in physical.values() for a,b in product(r,r) if a<b})==sum(
        len(r)*(len(r)-1)//2 for r in physical.values())
    shared={v for v,nv in Counter(v for k in rows for v in physical[k]).items() if nv>1}
    assert shared=={paths[p][0] for p,_,_ in aux}
    assert all(sum(v in shared for v in r)<=1 for r in physical.values())
    rev=defaultdict(list)
    for j,r in mats.items():
        assert j in r
        for v in r:
            rev[v].append(j)
    for adj in (mats,rev):
        todo=[0]
        seen={0}
        while todo:
            for v in adj[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        assert len(seen)==n
    for k,r in physical.items():
        for j in range(len(r)):
            assert any(((table[k]>>w)^(table[k]>>(w^(1<<j))))&1 for w in range(1<<len(r)))
    return rows,table,physical,paths,owner,aux,H,leaves,branches


def evaluate(X,table,physical):
    return {k:(table[k]>>sum(X[v]<<j for j,v in enumerate(r)))&1 for k,r in physical.items()}


def recover(data,ctrl,rng):
    rows,table,physical,paths,owner,aux,H,leaves,branches=data
    X=[rng.getrandbits(1) for v in owner]
    for (p,_,_),value in zip(aux,ctrl):
        X[paths[p][0]]=value
    out=evaluate(X,table,physical)
    offset=[0]*len(owner)
    for k,r in physical.items():
        if len(r)==2:
            a,b=r
            offset[b]=offset[a]^out[k]
    fixed={}
    for triple in aux:
        s=0
        for label in triple:
            s^=out[label]
            for j in physical[label]:
                s^=offset[j]
        fixed[triple[0]]=s
    pending=set(rows)
    while len(fixed)<len(rows):
        before=len(fixed)
        for k in list(pending):
            r=physical[k]
            word=rows[k]
            if all(s in fixed for s in word):
                pending.remove(k)
                continue
            possible=[]
            for w in range(8):
                if (table[k]>>w)&1 != out[k]:
                    continue
                values=[((w>>j)&1)^offset[v] for j,v in enumerate(r)]
                cur=dict(zip(word,values))
                if any(cur[s]!=val for s,val in zip(word,values)):
                    continue
                if all(s not in fixed or fixed[s]==v for s,v in cur.items()):
                    possible.append(cur)
            assert possible
            for s in word:
                if all(t[s]==possible[0][s] for t in possible):
                    fixed[s]=possible[0][s]
        assert len(fixed)>before
    assert all(fixed[s]^offset[i]==X[i] for i,s in enumerate(owner))


def collide(data,ctrl,path):
    rows,table,physical,paths,owner,aux,H,leaves,branches=data
    d={v:0 for v in rows}
    for i,j in zip(path,path[1:]+path[:1]):
        d[i]=d[leaves[i,j]]=1
    for z,u,v in branches:
        d[z]=d[u]^d[v]
    for j,q,h,k,c,r in H:
        assert d[j] or not d[q]
        d[h]=d[q]
        d[c]=d[j]^d[q]
        d[r]=d[j]
    X=[None]*len(owner)
    for (p,_,_),value in zip(aux,ctrl):
        X[paths[p][0]]=value
    for k in rows:
        r=physical[k]
        delta=sum(d[s]<<j for j,s in enumerate(rows[k]))
        for w in range(8):
            if ((table[k]>>w)^(table[k]>>(w^delta)))&1:
                continue
            if any(X[v] is not None and X[v]!=((w>>j)&1) for j,v in enumerate(r)):
                continue
            for j,v in enumerate(r):
                X[v]=(w>>j)&1
            break
        else:
            raise AssertionError("no local base")
    Y=[x^d[s] for x,s in zip(X,owner)]
    assert X!=Y and evaluate(X,table,physical)==evaluate(Y,table,physical)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    if os.name=='nt':
        import ctypes
        k=ctypes.WinDLL('kernel32',use_last_error=True)
        if not k.SetPriorityClass(ctypes.c_void_p(-1),0x4000):
            raise RuntimeError("BelowNormal priority unavailable")
    deadline=monotonic()+5
    rng=Random(63014)
    for truth in (False,True):
        data=build(truth)
        decoded=collisions=0
        for ctrl in product(range(2),repeat=len(pairs)):
            path=graph_cycle(truth,ctrl)
            if path:
                collide(data,ctrl,path)
                collisions+=1
            else:
                recover(data,ctrl,rng)
                decoded+=1
            if monotonic()>=deadline:
                raise TimeoutError("5 s budget")
        assert bool(collisions)==any((truth or y) and (not truth or not y) and y for y in (0,1))
        print(f"x={int(truth)} G={len(pairs)} E={len(edges)} n={len(data[4])} "
              f"control_words=32 decoded={decoded} explicit_collisions={collisions} PASS")
