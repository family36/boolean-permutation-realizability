import Reduction
import Enumerate
import DecideMatrix

/-!
# The new reduction, as an executable finite matrix and a closed equivalence

A circuit input stores three Boolean masks, two (strictly earlier) references
and a four-bit table for each gate, and one output reference. No Skolem
functions or realizing functions are input fields. The data below describe
a dense matrix by an addressable entry operation, not an algorithm solving it.
-/
namespace NRed

structure Instance (u m : ℕ) where
  mask : Ix → Fin u → Bool
  left : (g : Fin m) → WireRef (Fin u) g.val
  right : (g : Fin m) → WireRef (Fin u) g.val
  gate : Fin m → Bool → Bool → Bool
  out : WireRef (Fin u) m

namespace Instance
open Circuit
variable {u m : ℕ}

def circuit (D : Instance u m) : Circuit (Fin u) m :=
  ⟨fun i j => D.mask i j = true, D.left, D.right, D.gate, D.out⟩

def sat (D : Instance u m) : Prop := D.circuit.Sat

/-- A fixed arithmetic enumeration and a decision procedure for a single
matrix entry.  No matrix-sized array or truth table is allocated. -/
def matrix (D : Instance u m) : Fin (order u m) → Fin (order u m) → Bool :=
  letI : ∀ i j, Decidable (D.circuit.dep i j) :=
    fun i j => inferInstanceAs (Decidable (D.mask i j = true))
  fun a b => D.circuit.entryBit (stageEquivOrder m)
    ((indexEquivOrder u m).symm a) ((indexEquivOrder u m).symm b)

theorem entry (D : Instance u m) (a b : Fin (order u m)) :
    D.matrix a b = true ↔
      D.circuit.relation (stageEquivOrder m)
        ((indexEquivOrder u m).symm a) ((indexEquivOrder u m).symm b) := by
  let _ : ∀ i j, Decidable (D.circuit.dep i j) :=
    fun i j => inferInstanceAs (Decidable (D.mask i j = true))
  exact D.circuit.entryBit_spec (stageEquivOrder m)
    ((indexEquivOrder u m).symm a) ((indexEquivOrder u m).symm b)

theorem exact_matrix (D : Instance u m) :
    D.matrix = toBinary (indexEquivOrder u m) (D.circuit.relation (stageEquivOrder m)) := by
  funext a b
  exact Bool.eq_iff_iff.mpr ((D.entry a b).trans (toBinary_spec _ _ a b).symm)

theorem correct (D : Instance u m) : D.sat ↔ BinaryReal D.matrix := by
  rw [D.exact_matrix]
  exact D.circuit.binary_correct (stageEquivOrder m) (indexEquivOrder u m)

theorem size (u m : ℕ) : (order u m)^2 ≤ (8 * (u + m) + 32)^16 := by
  simpa only [card_idx, Fintype.card_fin] using bits_bound (Fin u) m

/-- The source and target quantifiers are displayed explicitly.  There is
no hypothesis about the unknown local tables, graph, or realizations. -/
theorem end_to_end (D : Instance u m) :
    (order u m)^2 ≤ (8 * (u + m) + 32)^16 ∧
    ((∃ f : Ix → (Fin u → Bool) → Bool,
        (∀ i x y, (∀ j, D.mask i j = true → x j = y j) → f i x = f i y) ∧
        ∀ x : Fin u → Bool, D.circuit.eval x (fun i => f i x) = true) ↔
     ∃ F : (Fin (order u m) → Bool) → Fin (order u m) → Bool,
        Function.Bijective F ∧
        ∀ i j, (∃ x : Fin (order u m) → Bool,
          F x i ≠ F (Function.update x j (!x j)) i) ↔ D.matrix i j = true) :=
  ⟨size u m, D.correct⟩

/-- The nonempty disjoint source class needed for the Fung--Tan corollary.
The reduction in fact works without these restrictions. -/
def disjointSource (D : Instance u m) : Prop :=
  (∀ i, ∃ j, D.mask i j = true) ∧
  (∀ i i' j, D.mask i j = true → D.mask i' j = true → i = i')

/-- Semantic and size transfer only.  An external reduction to disjoint
three-choice DQBF supplies the family, its correctness, and its size bound.
This theorem does not define a complexity class or a machine time model. -/
theorem transfer {W : Type} (L : W → Prop) (a b s : W → ℕ)
    (D : ∀ w : W, Instance (a w) (b w))
    (upstream : ∀ w, (D w).disjointSource ∧ (L w ↔ (D w).sat) ∧ a w + b w ≤ s w) :
    ∀ w, (L w ↔ BinaryReal (D w).matrix) ∧
      (order (a w) (b w))^2 ≤ (8 * s w + 32)^16 := by
  intro w
  have h := (upstream w).2
  refine ⟨h.1.trans (D w).correct, (size _ _).trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h.2) 32) 16
end Instance
end NRed

#check NRed.Instance.end_to_end
#print axioms NRed.Instance.matrix
#print axioms NRed.Instance.end_to_end
#print axioms NRed.Instance.transfer

