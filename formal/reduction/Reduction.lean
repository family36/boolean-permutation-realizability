import Size
import Bridge
import Reindex

/-! Semantic core. All enumerations below are arbitrary bijections used only
as orderings, not as advice about possible witnesses. The executable wrapper
fixes both of them independently of the input data. -/
namespace NRed.Circuit

variable {U : Type} {m t k : ℕ}

def relation (C : Circuit U m) (e : Layer.Stage (Clauses m) ≃ Fin t) :
    Idx U m → Idx U m → Prop :=
  (Layer.buildWith e C.cnf).body.star

theorem correct [Fintype U] (C : Circuit U m) (e : Layer.Stage (Clauses m) ≃ Fin t) :
    C.Sat ↔ MatrixReal (C.relation e) := by
  constructor
  · intro h
    exact Net.realize _ (Layer.strongWith e C.cnf (C.sat_iff.mp h))
  · intro h
    exact C.sat_iff.mpr (Layer.soundWith e C.cnf (Net.sound _ h))

theorem binary_correct [Fintype U] (C : Circuit U m)
    (e : Layer.Stage (Clauses m) ≃ Fin t) (b : Idx U m ≃ Fin k) :
    C.Sat ↔ BinaryReal (toBinary b (C.relation e)) :=
  (C.correct e).trans (matrix_equiv b (C.relation e))

/-- The fully expanded quantifiers and both implications at once.
The size counts bits of the dense matrix, not its number of nonzero entries. -/
theorem reduction [Fintype U] (C : Circuit U m)
    (e : Layer.Stage (Clauses m) ≃ Fin t) (b : Idx U m ≃ Fin k) :
    k = order (Fintype.card U) m ∧
    k ^ 2 ≤ (8 * (Fintype.card U + m) + 32) ^ 16 ∧
    ((∃ f : Ix → (U → Bool) → Bool,
        (∀ i x y, (∀ u, C.dep i u → x u = y u) → f i x = f i y) ∧
        ∀ x : U → Bool, C.eval x (fun i => f i x) = true) ↔
     ∃ F : (Fin k → Bool) → Fin k → Bool, Function.Bijective F ∧
        ∀ i j, (∃ x : Fin k → Bool, F x i ≠ F (Function.update x j (!x j)) i) ↔
          toBinary b (C.relation e) i j = true) := by
  have h : k = Fintype.card (Idx U m) :=
    (Fintype.card_fin k).symm.trans (Fintype.card_congr b.symm)
  refine ⟨h.trans (card_idx U m), ?_, C.binary_correct e b⟩
  rw [h]
  exact bits_bound U m

end NRed.Circuit
#print axioms NRed.Circuit.correct
#print axioms NRed.Circuit.binary_correct
#print axioms NRed.Circuit.reduction

