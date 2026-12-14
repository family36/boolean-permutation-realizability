import Base

namespace NRed

/-- A Boolean function on a finite cube depends only on its essential coordinates. -/
theorem uses_congr {A : Type} [Fintype A] (f : (A → Bool) → Bool) {x y : A → Bool}
    (h : ∀ i, Uses f i → x i = y i) : f x = f y := by
  classical
  have step (s : Finset A) (z : A → Bool) (hz : ∀ i, Uses f i → z i = y i)
      (hs : ∀ i, i ∉ s → z i = y i) : f z = f y := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
        exact congrArg f (funext fun i => hs i (by simp))
    | @insert i s _ ih =>
        let w := Function.update z i (y i)
        have hw : w i = y i := Function.update_self _ _ _
        have same (j : A) (hj : j ≠ i) : w j = z j := Function.update_of_ne hj _ _
        have hz' : f z = f w := by
          by_contra hne
          have hi : Uses f i := ⟨z,w,fun j hj => (same j hj).symm,hne⟩
          apply hne
          apply congrArg f
          funext j
          by_cases hj : j = i
          · subst j; exact (hz i hi).trans hw.symm
          · exact (same j hj).symm
        refine hz'.trans (ih w ?_ ?_)
        · intro j hu
          by_cases hj : j = i
          · subst j; exact hw
          · exact (same j hj).trans (hz j hu)
        · intro j hjs
          by_cases hj : j = i
          · subst j; exact hw
          · exact (same j hj).trans (hs j (by simp [hj,hjs]))
  exact step Finset.univ x h (by simp)

end NRed
