import Size
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Direct finite encodings for the reduction

No rank is obtained by traversing a finite set.  Sums concatenate the
two ranges, products use mixed radix (right coordinate fastest), and
an option uses 0 for none.  The only casts below convert proofs of the
sizes; they do not change how either direction computes an index.
-/

namespace NRed.Circuit

private structure Numbering (A : Type) where
  size : ℕ
  equiv : A ≃ Fin size

private def addCode {A B : Type} (a : Numbering A) (b : Numbering B) :
    Numbering (A ⊕ B) :=
  ⟨a.size + b.size, (Equiv.sumCongr a.equiv b.equiv).trans finSumFinEquiv⟩

private def mulCode {A B : Type} (a : Numbering A) (b : Numbering B) :
    Numbering (A × B) :=
  ⟨a.size * b.size, (Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv⟩

private def optCode {A : Type} (a : Numbering A) : Numbering (Option A) :=
  ⟨a.size + 1, (Equiv.optionCongr a.equiv).trans (finSuccEquiv a.size).symm⟩

private def numCode (k : ℕ) : Numbering (Fin k) := ⟨k, Equiv.refl _⟩
private def bitCode : Numbering Bool := ⟨2, finTwoEquiv.symm⟩
private def unitCode : Numbering Unit := ⟨1, finOneEquiv.symm⟩
private def ixCode : Numbering Ix := numCode 3

private def clausesCode (m : ℕ) : Numbering (Clauses m) :=
  addCode (mulCode (numCode m) (mulCode bitCode bitCode)) unitCode

private def groupsCode (u m : ℕ) : Numbering (G (Extended (Fin u) m)) :=
  addCode (addCode (numCode u) (numCode m)) (mulCode ixCode (optCode bitCode))

private def ordinaryCode (u m : ℕ) : Numbering (Ordinary (Fin u) m) :=
  mulCode (groupsCode u m) (mulCode bitCode (optCode (clausesCode m)))

private def signalCode {O : Type} (o : Numbering O) : Numbering (Sig O) :=
  let v : Numbering (V O) := addCode o ixCode
  let e : Numbering (E O) := addCode (mulCode o v) (mulCode ixCode bitCode)
  let code : Numbering (Sig.Code O) := addCode v (addCode o (addCode e (addCode e
    (addCode e (addCode e (addCode e (addCode ixCode ixCode)))))))
  ⟨code.size, Sig.equivCode.trans code.equiv⟩

private def physicalCode (u m : ℕ) : Numbering (Idx (Fin u) m) :=
  let s := signalCode (ordinaryCode u m)
  addCode (groupsCode u m) (addCode s (mulCode s s))

private theorem size_of_code {A : Type} [Fintype A] (c : Numbering A) :
    c.size = Fintype.card A :=
  (Fintype.card_fin c.size).symm.trans (Fintype.card_congr c.equiv.symm)

private def codeAs {A : Type} {n : ℕ} (c : Numbering A) (h : c.size = n) :
    A ≃ Fin n :=
  h ▸ c.equiv

/-- The three choice stages, then four clauses per gate and the output clause. -/
def stageEquiv (m : ℕ) :
    Layer.Stage (Clauses m) ≃ Fin (Fintype.card (Layer.Stage (Clauses m))) :=
  codeAs (addCode ixCode (clausesCode m)) (size_of_code _)

/-- An independently computable coding of all physical rows and columns. -/
def indexEquiv (u m : ℕ) :
    Idx (Fin u) m ≃ Fin (Fintype.card (Idx (Fin u) m)) :=
  codeAs (physicalCode u m) (size_of_code _)

/-- Prefer this equivalent codomain when constructing concrete numeric
    addresses: even the bound of the Fin type is evaluated arithmetically. -/
def indexEquivOrder (u m : ℕ) : Idx (Fin u) m ≃ Fin (order u m) :=
  codeAs (physicalCode u m) (by
    rw [size_of_code, card_idx, Fintype.card_fin])


/-- Fixed arithmetic stage count; the three switches occupy ranks 0,1,2. -/
def stageEquivOrder (m : ℕ) : Layer.Stage (Clauses m) ≃ Fin (3 + (m * 4 + 1)) :=
  (addCode ixCode (clausesCode m)).equiv

-- Smoke test only: sparse lookups, not a scan of the physical index type.
#eval (let e := indexEquivOrder 1 1
       let s := stageEquivOrder 1
       let probe := fun x : Fin (order 1 1) => (e (e.symm x)).val
       (order 1 1, probe ⟨0, by decide⟩, probe ⟨10, by decide⟩, probe ⟨11, by decide⟩, probe ⟨123456, by decide⟩,
        probe ⟨order 1 1 - 1, by decide⟩,
        (s (.inr (.inr ()))).val))

end NRed.Circuit
