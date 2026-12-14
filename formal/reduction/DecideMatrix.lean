import Layout
import Star
import Graph
import Source

/-! Executable access to a matrix entry, not a decision procedure for
realizability. Each existential in a row or arc has a potential witness
determined by the queried tags; test that witness, not a whole vertex set.
No enumeration of a matrix, local truth tables, or strategies is used. -/
namespace NRed
set_option synthInstance.maxSize 1024
namespace MatrixEntry

private def either {P Q : Prop} (a : Decidable P) (b : Decidable Q) :
    Decidable (P ∨ Q) := by
  letI := a
  letI := b
  infer_instance

private def both {P Q : Prop} (a : Decidable P) (b : Decidable Q) :
    Decidable (P ∧ Q) := by
  letI := a
  letI := b
  infer_instance

private def transfer {P Q : Prop} (a : Decidable P) (e : P ↔ Q) : Decidable Q :=
  match a with
  | .isTrue h => .isTrue (e.mp h)
  | .isFalse h => .isFalse (fun u => h (e.mpr u))

/-- A partial left inverse recovers the only possible existential witness.
The image test is still necessary: the partial inverse may accept extra tags. -/
private def recover {X Y : Type} [DecidableEq X] (tag : Y → X) (read : X → Option Y)
    (inv : ∀ i, read (tag i) = some i)
    (P : Y → Prop) (test : ∀ i, Decidable (P i)) (x : X) :
    Decidable (∃ i, P i ∧ x = tag i) :=
  match h : read x with
  | none => .isFalse (by
      rintro ⟨i,_,e⟩
      rw [e,inv] at h
      cases h)
  | some i => transfer (both (test i) (decEq x (tag i))) (by
      constructor
      · exact fun z => ⟨i,z⟩
      · rintro ⟨j,hj,e⟩
        have ji : j = i := Option.some.inj ((inv j).symm.trans
          ((congrArg read e.symm).trans h))
        subst j
        exact ⟨hj,e⟩)

private def leftTag {X Y : Type} : X ⊕ Y → Option X
  | .inl x => some x
  | .inr _ => none

private def rightTag {X Y : Type} : X ⊕ Y → Option Y
  | .inl _ => none
  | .inr y => some y

section Graph
open Layer
variable {U K : Type} [DecidableEq U] [DecidableEq K] {k : ℕ}

private def literalTag : O U K → Option ((U ⊕ Ix) × Bool)
  | (.inl u,d,_) => some (.inl u,d)
  | (.inr (i,some d),_,_) => some (.inr i,!d)
  | (.inr (_,none),_,_) => none

private def entryDec (F : Form U K) (lit : ∀ c v d, Decidable (F.lit c v d)) :
    ∀ (q : Stage K) (o : O U K), Decidable (entry F q o)
  | .inl i, o => decEq o (gate i)
  | .inr c, o =>
    transfer (recover (fun z : (U ⊕ Ix) × Bool => occurrence c z.1 z.2)
      literalTag (by
        rintro ⟨u|i,d⟩
        · rfl
        · cases d <;> rfl)
      (fun z => F.lit c z.1 z.2) (fun z => lit c z.1 z.2) o) (by
        constructor
        · rintro ⟨⟨v,d⟩,h⟩; exact ⟨v,d,h⟩
        · rintro ⟨v,d,h⟩; exact ⟨(v,d),h⟩)

private def nextTag : Option (Stage K) × V (O U K) → Option (Stage K × O U K)
  | (some q, .inl r) => some (q,r)
  | _ => none

private def nextDec (e : Stage K ≃ Fin k) (F : Form U K)
    (lit : ∀ c v d, Decidable (F.lit c v d)) (o : O U K) (t : V (O U K)) :
    Decidable (∃ q r, route o = some q ∧ entry F (advance e q) r ∧ t = .inl r) :=
  transfer (recover (fun z : Stage K × O U K => (some z.1, Sum.inl z.2))
    nextTag (fun _ => rfl)
    (fun z => entry F (advance e z.1) z.2)
    (fun z => entryDec F lit (advance e z.1) z.2)
    (route o,t)) (by
      constructor
      · rintro ⟨⟨q,r⟩,h,eq⟩
        exact ⟨q,r,congrArg Prod.fst eq,h,congrArg Prod.snd eq⟩
      · rintro ⟨q,r,hq,h,ht⟩
        exact ⟨(q,r),h,Prod.ext hq ht⟩)

def arcDec (e : Stage K ≃ Fin k) (F : Form U K)
    (lit : ∀ c v d, Decidable (F.lit c v d)) (o : O U K) (t : V (O U K)) :
    Decidable (arc e F o t) :=
  either
    (recover Sum.inl leftTag (fun _ => rfl) (opposite o)
      (fun r => by unfold opposite; infer_instance) t)
    (either
      (recover Sum.inr rightTag (fun _ => rfl) (fun i => o = gate i)
        (fun i => decEq o (gate i)) t)
      (nextDec e F lit o t))
end Graph

section Layout
variable {U O : Type}

private abbrev sumEq {X Y : Type} (a : DecidableEq X) (b : DecidableEq Y) :
    DecidableEq (X ⊕ Y) := by
  letI := a
  letI := b
  infer_instance

private abbrev codeEq (O : Type) [DecidableEq O] : DecidableEq (Sig.Code O) :=
  let ix : DecidableEq Ix := inferInstance
  let e : DecidableEq (E O) := inferInstance
  let v : DecidableEq (V O) := inferInstance
  sumEq v (sumEq inferInstance
    (sumEq e (sumEq e (sumEq e (sumEq e (sumEq e (sumEq ix ix)))))))

local instance sigEq [DecidableEq O] : DecidableEq (Sig O) :=
  fun x y => transfer (codeEq O (Sig.encode x) (Sig.encode y))
    ⟨fun h => Sig.equivCode.injective h, fun h => congrArg Sig.encode h⟩

private def ctlDec [DecidableEq U] (n : Net U O) (dep : ∀ i u, Decidable (n.dep i u)) :
    ∀ (i : Sig O) (g : G U), Decidable (n.body.ctl i g)
  | .x (.inl o), g => decEq g (n.grp o)
  | .t i, g =>
    either (recover Sum.inl leftTag (fun _ => rfl) (n.dep i) (dep i) g)
      (decEq g (.inr (i,none)))
  | .x (.inr _), _ | .b _, _ | .q _, _ | .a _, _ | .w _, _ | .c _, _ | .d _, _ | .z _, _ =>
    .isFalse id

private def terminal : Sig O → Option (V O)
  | .q (.inl (_,v)) => some v
  | _ => none

private def two [DecidableEq O] (j a b : Sig O) : Decidable (j = a ∨ j = b) :=
  either (decEq j a) (decEq j b)

private def three [DecidableEq O] (j a b c : Sig O) : Decidable (j = a ∨ j = b ∨ j = c) :=
  either (decEq j a) (two j b c)

private def sigDec [DecidableEq O] (n : Net U O) (edge : ∀ o v, Decidable (n.edge o v)) :
    ∀ i j, Decidable (n.body.sig i j)
  | .x (.inl o), j => two j (.x (.inl o)) (.b o)
  | .x (.inr i), j => three j (.x (.inr i)) (.z i) (.q (.inr (i,true)))
  | .b o, j => either (decEq j (.b o))
      (recover (fun v => Sig.q (.inl (o,v))) terminal (fun _ => rfl) (n.edge o) (edge o) j)
  | .q e, j => three j (.q e) (.a e) (.w e)
  | .a e, j | .c e, j => three j (.x (n.dst e)) (.a e) (.c e)
  | .w e, j | .d e, j => three j (.x (n.dst e)) (.w e) (.d e)
  | .z i, j => three j (.x (.inr i)) (.t i) (.q (.inr (i,false)))
  | .t i, j => two j (.z i) (.t i)

private def starDec {A S : Type} [DecidableEq A] [DecidableEq S] (m : Body A S)
    (ctl : ∀ i g, Decidable (m.ctl i g)) (sig : ∀ i j, Decidable (m.sig i j)) :
    ∀ i j, Decidable (m.star i j)
  | .inl a, j => decEq j (.inl a)
  | .inr (.inl i), .inl g => ctl i g
  | .inr (.inl _), .inr (.inl _) => .isFalse id
  | .inr (.inl i), .inr (.inr (l,j)) => both (decEq l i) (sig i j)
  | .inr (.inr (i,j)), y =>
    either (decEq y (.inr (.inl j))) (decEq y (.inr (.inr (i,j))))

@[instance_reducible] def netDec [DecidableEq U] [DecidableEq O] (n : Net U O)
    (dep : ∀ i u, Decidable (n.dep i u)) (edge : ∀ o v, Decidable (n.edge o v)) :
    DecidableRel n.body.star :=
  starDec n.body (ctlDec n dep) (sigDec n edge)
end Layout
end MatrixEntry

namespace Circuit
variable {U : Type} [DecidableEq U] {m k : ℕ}

private def gateLitsDec {X : Type} [DecidableEq X] (l t o : X) (a b r : Bool)
    (v : X) (d : Bool) : Decidable (gateLits l t o a b r v d) := by
  unfold gateLits
  infer_instance

private def litDec (C : Circuit U m) : ∀ c v d, Decidable (C.cnf.lit c v d)
  | .inl (g,a,b), v, d =>
    gateLitsDec (encode (earlier g) (C.left g)) (encode (earlier g) (C.right g))
      (.inl (.inr g)) a b (C.gate g a b) v d
  | .inr _, v, d => MatrixEntry.both (decEq v (encode id C.out)) (decEq d false)

private def depDec (C : Circuit U m) [dd : ∀ i u, Decidable (C.dep i u)] :
    ∀ i v, Decidable (C.cnf.dep i v)
  | i, .inl u => dd i u
  | _, .inr _ => .isFalse id

@[instance_reducible] def entryDec (C : Circuit U m) [∀ i u, Decidable (C.dep i u)]
    (e : Layer.Stage (Clauses m) ≃ Fin k) :
    DecidableRel (Layer.buildWith e C.cnf).body.star :=
  MatrixEntry.netDec (Layer.buildWith e C.cnf) (depDec C)
    (MatrixEntry.arcDec e C.cnf (litDec C))

/-- A single Boolean entry of the output matrix. All external computation
is supplied by the circuit data, the dependency test and the stage order. -/
def entryBit (C : Circuit U m) [∀ i u, Decidable (C.dep i u)]
    (e : Layer.Stage (Clauses m) ≃ Fin k)
    (i j : StarIx (G (Extended U m)) (Sig (Layer.O (Extended U m) (Clauses m)))) : Bool :=
  @decide _ (entryDec C e i j)

theorem entryBit_spec (C : Circuit U m) [∀ i u, Decidable (C.dep i u)]
    (e : Layer.Stage (Clauses m) ≃ Fin k)
    (i j : StarIx (G (Extended U m)) (Sig (Layer.O (Extended U m) (Clauses m)))) :
    C.entryBit e i j = true ↔ (Layer.buildWith e C.cnf).body.star i j :=
  @decide_eq_true_iff _ (entryDec C e i j)

#print axioms entryBit
#print axioms entryBit_spec
end Circuit
end NRed
