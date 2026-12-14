import Rows

/-!
A row on three distinct signal ports is equivalent, without further
hypotheses, to a three-bit function. Its essential directions and its
collision directions are precisely the ones used in the wire lemmas.
-/
namespace NRed
variable {A S : Type}

private def spread [DecidableEq S] (a b c : S) (z : Wire.P) (j : S) : Bool :=
  if j = a then z.1 else if j = b then z.2.1 else if j = c then z.2.2 else false

private theorem spread_eq [DecidableEq S] (a b c : S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Wire.P) :
    (spread a b c z a, spread a b c z b, spread a b c z c) = z := by
  simp [spread,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

private theorem tri_shift [DecidableEq S] (a b c : S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Wire.F) (k : S) :
    Uses (fun x => f (x a,x b,x c)) k ↔
      Wire.Essential f (decide (a = k),decide (b = k),decide (c = k)) := by
  constructor
  · rintro ⟨x,y,he,hn⟩
    have hxy : x k ≠ y k := by
      intro eq
      have h : x = y := by
        funext j
        by_cases hj : j = k
        · subst j; exact eq
        · exact he j hj
      exact hn (congrArg (fun z : S → Bool => f (z a,z b,z c)) h)
    have shift (j : S) : (y j ^^ decide (j = k)) = x j := by
      by_cases hj : j = k
      · subst j
        rw [decide_eq_true rfl]
        exact (show ∀ u v : Bool, u ≠ v → (v ^^ true) = u by decide) _ _ hxy
      · simp [hj,he j hj]
    refine ⟨(y a,y b,y c),?_⟩
    simp only [Wire.plus,shift]
    exact hn
  · rintro ⟨z,hz⟩
    let x := spread a b c z
    refine ⟨fun j => x j ^^ decide (j = k), x, ?_, ?_⟩
    · intro j hj; simp [hj]
    · change f (Wire.plus (x a,x b,x c) (decide (a = k),decide (b = k),decide (c = k))) ≠
        f (x a,x b,x c)
      rw [show (x a,x b,x c) = z from spread_eq a b c hab hac hbc z]
      exact hz

theorem tri_exact (a b c : S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Wire.F) :
    (triRow (A := A) a b c).Exact (triEval a b c f) ↔ Wire.Full f := by
  classical
  have equiv (k : S) :
      (∃ p, Uses (triEval (A := A) a b c f p) k) ↔
        Wire.Essential f (decide (a = k),decide (b = k),decide (c = k)) := by
    refine Iff.trans ?_ (tri_shift a b c hab hac hbc f k)
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨fun _ => false,h⟩⟩
  constructor
  · intro h
    have ha := (equiv a).mp ((h.2 a).mpr (.inl rfl))
    have hb := (equiv b).mp ((h.2 b).mpr (.inr (.inl rfl)))
    have hc := (equiv c).mp ((h.2 c).mpr (.inr (.inr rfl)))
    refine ⟨?_,?_,?_⟩
    · simpa [Wire.E,Ne.symm hab,Ne.symm hac] using ha
    · simpa [Wire.T,hab,Ne.symm hbc] using hb
    · simpa [Wire.C,hac,hbc] using hc
  · rintro ⟨ha,hb,hc⟩
    constructor
    · intro i
      constructor
      · rintro ⟨_,_,_,_,hn⟩
        exact hn rfl
      · intro hf
        exact False.elim hf
    · intro k
      rw [equiv k]
      constructor
      · rintro ⟨z,hz⟩
        by_contra hn
        have na : a ≠ k := fun e => hn (.inl e.symm)
        have nb : b ≠ k := fun e => hn (.inr (.inl e.symm))
        have nc : c ≠ k := fun e => hn (.inr (.inr e.symm))
        apply hz
        simp [Wire.plus,na,nb,nc]
      · rintro (h|h|h)
        · subst k; simpa [Wire.E,Ne.symm hab,Ne.symm hac] using ha
        · subst k; simpa [Wire.T,hab,Ne.symm hbc] using hb
        · subst k; simpa [Wire.C,hac,hbc] using hc

theorem tri_fit [Fintype A] [Fintype S] (a b c : S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : Table A S) (he : (triRow a b c).Exact r) : ∃ f, r = triEval a b c f := by
  classical
  refine ⟨fun z => r (fun _ => false) (spread a b c z),?_⟩
  funext p x
  apply he.congr
  · intro i hi
    exact False.elim hi
  · intro j hj
    rcases hj with h|h|h
    · subst j; simp [spread]
    · subst j; simp [spread,Ne.symm hab]
    · subst j; simp [spread,Ne.symm hac,Ne.symm hbc]

theorem tri_hit (a b c : S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Wire.F) (p : A → Bool) (d : S → Bool) :
    RowHit (triEval a b c f) p d ↔ Wire.Ok f (d a,d b,d c) := by
  classical
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(x a,x b,x c),h⟩
  · rintro ⟨z,h⟩
    let x := spread a b c z
    refine ⟨x,?_⟩
    change f (Wire.plus (x a,x b,x c) (d a,d b,d c)) = f (x a,x b,x c)
    rw [show (x a,x b,x c) = z from spread_eq a b c hab hac hbc z]
    exact h

end NRed

#print axioms NRed.tri_exact
#print axioms NRed.tri_fit
#print axioms NRed.tri_hit
