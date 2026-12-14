import Layout
import Star
import Source
import Graph

/-!
# Size of the explicit square relation

All slots, including absent edges and unused signal ports, are charged.
This is a bound on the number of output entries, not by itself a machine
running-time bound for a construction of the entries.
-/
namespace NRed.Circuit

abbrev Ordinary (U : Type) (m : ℕ) := Layer.O (Extended U m) (Clauses m)

abbrev Idx (U : Type) (m : ℕ) := StarIx (G (Extended U m)) (Sig (Ordinary U m))

/-- Groups, ordinary vertices, vertices, potential edges, signals,
then the physical order of the matrix. -/
def order (u m : ℕ) : ℕ :=
  let g := u + m + 9
  let o := g * (2 * (m * 4 + 2))
  let v := o + 3
  let e := o * v + 6
  let s := v + (o + (5 * e + 6))
  g + (s + s * s)

private theorem generic_card (A O : Type) [Fintype A] [Fintype O] :
    Fintype.card (StarIx A (Sig O)) =
      let g := Fintype.card A
      let o := Fintype.card O
      let v := o + 3
      let e := o * v + 6
      let s := v + (o + (5 * e + 6))
      g + (s + s * s) := by
  simp [StarIx,Sig.card,V,E,Ix]

theorem card_idx (U : Type) [Fintype U] (m : ℕ) :
    Fintype.card (Idx U m) = order (Fintype.card U) m := by
  have cg : Fintype.card (G (Extended U m)) = Fintype.card U + m + 9 := by
    simp [G,Ix,Extended]
  unfold Idx Ordinary
  rw [generic_card,cg,Layer.card_O,card_extended,card_clauses]
  rfl

private theorem star_pad (g s u : ℕ) (h : g + s + 1 ≤ u) :
    g + (s + s * s) ≤ u * u := by
  have hs : s * s ≤ u * s := Nat.mul_le_mul_right s (by omega)
  have hu : u * (s + 1) ≤ u * u := Nat.mul_le_mul_left u (by omega)
  rw [Nat.mul_add,Nat.mul_one] at hu
  omega

private theorem signal_pad (g o q : ℕ) (hg : g ≤ o) (ho : 3 * o + 21 ≤ q * q) :
    g + ((o + 3) + (o + (5 * (o * (o + 3) + 6) + 6))) + 1 ≤ (q * q) * (q * q) := by
  have h₁ : (3 * o) * (3 * (o + 3)) ≤ (3 * o) * (3 * o + 21) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_assoc 3 o, Nat.mul_left_comm o 3] at h₁
  have h₂ := Nat.mul_le_mul ho ho
  rw [Nat.add_mul (3 * o) 21] at h₂
  omega

/-- Order grows at most as the eighth power of a linear bound. -/
theorem order_bound (u m : ℕ) : order u m ≤ (8 * (u + m) + 32) ^ 8 := by
  let g := u + m + 9
  let k := 2 * (m * 4 + 2)
  let q := 8 * (u + m) + 32
  have h₁ : g ≤ g * k := by
    have hk : 1 ≤ k := by unfold k; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left g hk
  have h₂ : 3 * (g * k) + 21 ≤ q * q := by
    calc
      _ ≤ (3 * g) * (k + 1) := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 3 g]
        have : 9 ≤ g := by unfold g; omega
        omega
      _ ≤ _ := Nat.mul_le_mul (by unfold g q; omega) (by unfold k q; omega)
  have h₃ := signal_pad g (g * k) q h₁ h₂
  rw [show (8 : ℕ) = 4 + 4 by rfl, Nat.pow_add,
    show (4 : ℕ) = 2 + 2 by rfl, Nat.pow_add, Nat.pow_two]
  exact star_pad _ _ _ h₃

/-- A dense binary table has one bit per ordered pair of indices. -/
theorem bits_bound (U : Type) [Fintype U] (m : ℕ) :
    (Fintype.card (Idx U m)) ^ 2 ≤ (8 * (Fintype.card U + m) + 32) ^ 16 := by
  rw [card_idx, Nat.pow_two, show (16 : ℕ) = 8 + 8 by rfl, Nat.pow_add]
  exact Nat.mul_le_mul (order_bound _ _) (order_bound _ _)

end NRed.Circuit

#print axioms NRed.Circuit.card_idx
#print axioms NRed.Circuit.bits_bound
