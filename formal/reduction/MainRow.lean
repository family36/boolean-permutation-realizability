import Rows

/-! A main row reads exactly one control and two distinct signal coordinates. -/

namespace NRed

variable {A S : Type}

private theorem flip_for_main (u v : Bool) (h : u ≠ v) : (!v) = u := by
  cases u <;> cases v <;> first | rfl | exact False.elim (h rfl)

private theorem main_a (a : S) (g : A) (b : S) (hne : a ≠ b) (f : Wire.F) :
    (∃ p, Uses (mainEval a g b f p) a) ↔ Wire.Essential f Wire.E := by
  classical
  constructor
  · rintro ⟨p, x, y, h, hit⟩
    have hb := h b (Ne.symm hne)
    have ha : x a ≠ y a := by
      intro ha
      exact hit (by simp only [mainEval, ha, hb])
    refine ⟨(y a, p g, y b), ?_⟩
    simpa only [mainEval, Wire.plus, Wire.E, Bool.xor_true, Bool.xor_false,
      flip_for_main _ _ ha, hb] using hit
  · rintro ⟨⟨v, z, w⟩, h⟩
    refine ⟨fun _ => z, fun i => if i = a then !v else w,
      fun i => if i = a then v else w, ?_, ?_⟩
    · intro i hi; simp [hi]
    · simpa [mainEval, Ne.symm hne, Wire.plus, Wire.E] using h

private theorem main_g (a : S) (g : A) (b : S) (hne : a ≠ b) (f : Wire.F) :
    (∃ x, Uses (fun p => mainEval a g b f p x) g) ↔ Wire.Essential f Wire.T := by
  classical
  constructor
  · rintro ⟨x, p, q, _, hit⟩
    have hg : p g ≠ q g := by
      intro hg
      exact hit (by simp only [mainEval, hg])
    refine ⟨(x a, q g, x b), ?_⟩
    simpa only [mainEval, Wire.plus, Wire.T, Bool.xor_true, Bool.xor_false,
      flip_for_main _ _ hg] using hit
  · rintro ⟨⟨v, z, w⟩, h⟩
    refine ⟨fun i => if i = a then v else w, fun j => if j = g then !z else z,
      fun _ => z, ?_, ?_⟩
    · intro j hj; simp [hj]
    · simpa [mainEval, Ne.symm hne, Wire.plus, Wire.T] using h

private theorem main_b (a : S) (g : A) (b : S) (hne : a ≠ b) (f : Wire.F) :
    (∃ p, Uses (mainEval a g b f p) b) ↔ Wire.Essential f Wire.C := by
  classical
  constructor
  · rintro ⟨p, x, y, h, hit⟩
    have ha := h a hne
    have hb : x b ≠ y b := by
      intro hb
      exact hit (by simp only [mainEval, ha, hb])
    refine ⟨(y a, p g, y b), ?_⟩
    simpa only [mainEval, Wire.plus, Wire.C, Bool.xor_true, Bool.xor_false,
      flip_for_main _ _ hb, ha] using hit
  · rintro ⟨⟨v, z, w⟩, h⟩
    refine ⟨fun _ => z, fun i => if i = b then !w else v,
      fun i => if i = b then w else v, ?_, ?_⟩
    · intro i hi; simp [hi]
    · simpa [mainEval, hne, Wire.plus, Wire.C] using h

theorem main_exact (a : S) (g : A) (b : S) (hne : a ≠ b) (f : Wire.F) :
    (mainRow a g b).Exact (mainEval a g b f) ↔ Wire.Full f := by
  constructor
  · intro h
    exact ⟨(main_a a g b hne f).mp ((h.2 a).mpr (Or.inl rfl)),
      (main_g a g b hne f).mp ((h.1 g).mpr rfl),
      (main_b a g b hne f).mp ((h.2 b).mpr (Or.inr rfl))⟩
  · rintro ⟨ha, hg, hb⟩
    constructor
    · intro k
      change _ ↔ k = g
      constructor
      · rintro ⟨x, p, q, h, hit⟩
        by_contra hk
        exact hit (by simp only [mainEval, h g (Ne.symm hk)])
      · rintro rfl
        exact (main_g a _ b hne f).mpr hg
    · intro j
      change _ ↔ j = a ∨ j = b
      constructor
      · rintro ⟨p, x, y, h, hit⟩
        by_contra hj
        have hja : j ≠ a := fun h => hj (Or.inl h)
        have hjb : j ≠ b := fun h => hj (Or.inr h)
        exact hit (by simp only [mainEval, h a (Ne.symm hja), h b (Ne.symm hjb)])
      · rintro (rfl | rfl)
        · exact (main_a _ g _ hne f).mpr ha
        · exact (main_b _ g _ hne f).mpr hb

theorem main_fit [Fintype A] [Fintype S] (a : S) (g : A) (b : S) (hne : a ≠ b)
    (r : Table A S) (he : (mainRow a g b).Exact r) : ∃ f, r = mainEval a g b f := by
  classical
  refine ⟨fun z => r (fun _ => z.2.1) (fun i => if i = a then z.1 else z.2.2), ?_⟩
  funext p x
  change r p x = r (fun _ => p g) (fun i => if i = a then x a else x b)
  apply he.congr
  · intro k hk; change k = g at hk; exact congrArg p hk
  · intro i hi; change i = a ∨ i = b at hi
    rcases hi with rfl | rfl <;> simp [Ne.symm hne]

theorem main_hit (a : S) (g : A) (b : S) (hne : a ≠ b) (f : Wire.F)
    (p : A → Bool) (d : S → Bool) :
    RowHit (mainEval a g b f) p d ↔ MainHit f (p g) (d a) (d b) := by
  classical
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x a, x b, h⟩
  · rintro ⟨v, w, h⟩
    refine ⟨fun i => if i = a then v else w, ?_⟩
    simpa [mainEval, Ne.symm hne] using h

end NRed

