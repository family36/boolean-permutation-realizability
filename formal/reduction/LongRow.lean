import Rows

/-! A long switch row: the essential controls are the prescribed universal
bits and a single guard.  The two free pins are different signal coordinates.
We extend local valuations by zero on all other guard and signal coordinates;
this choice matters for the witnesses to essentiality. -/

namespace NRed

variable {U S : Type}

private def longControl (i : Ix) (u : U → Bool) (s : Bool) : G U → Bool :=
  Sum.elim u (fun k => if k = (i, none) then s else false)

private noncomputable def longPins (z t : S) (a b : Bool) : S → Bool := by
  classical
  exact fun j => if j = z then a else if j = t then b else false

private theorem long_extend (z t : S) (h : z ≠ t) (i : Ix)
    (H : (U → Bool) → Bool → Wire.BitRow) (u : U → Bool) (s a b : Bool) :
    longEval z t i H (longControl i u s) (longPins z t a b) = H u s a b := by
  classical
  simp [longEval, longControl, longPins, h.symm]

/-- A local equal-output pair can always be lifted to the whole signal word.
No equality of base points across different rows is imposed here. -/
theorem long_hit (z t : S) (h : z ≠ t) (i : Ix)
    (H : (U → Bool) → Bool → Wire.BitRow) (p : G U → Bool) (d : S → Bool) :
    RowHit (longEval z t i H) p d ↔
      Wire.Equal (H (fun u => p (.inl u)) (p (.inr (i, none)))) (d z) (d t) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x z, x t, hx⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨longPins z t a b, ?_⟩
    simpa [longEval, longPins, h.symm] using hab

/-- An arbitrary row with the required support factors through these inputs. -/
theorem long_fit [Fintype U] [Fintype S] (z t : S) (h : z ≠ t) (i : Ix)
    (D : U → Prop) (r : Table (G U) S) (he : (longRow z t i D).Exact r) :
    ∃ H, r = longEval z t i H := by
  classical
  refine ⟨fun u s a b => r (longControl i u s) (longPins z t a b), ?_⟩
  funext p x
  unfold longEval
  apply he.congr
  · rintro g (⟨u, _, rfl⟩ | rfl)
    · rfl
    · simp [longControl]
  · rintro j (rfl | rfl) <;> simp [longPins, h.symm]

private theorem long_gap (f : Bool → Bool) (a b : Bool) (h : f a ≠ f b) :
    f false ≠ f true := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact h
  · exact Ne.symm h
  · exact (h rfl).elim

/-- Extract the four kinds of witnesses: a universal bit, the guard, and
the two signal pins.  Locality on all universal bits follows by congruence. -/
private theorem long_extract [Fintype U] [Fintype S] (z t : S) (h : z ≠ t)
    (i : Ix) (D : U → Prop) (H : (U → Bool) → Bool → Wire.BitRow)
    (he : (longRow z t i D).Exact (longEval z t i H)) : LongFull D H := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    funext s a b
    rw [← long_extend z t h i H u s a b, ← long_extend z t h i H v s a b]
    apply he.congr
    · rintro g (⟨j, hj, rfl⟩ | rfl)
      · exact huv j hj
      · rfl
    · exact fun _ _ => rfl
  · intro j hj
    obtain ⟨x, p, q, hpq, hd⟩ := (he.1 (.inl j)).mpr (.inl ⟨j, hj, rfl⟩)
    refine ⟨fun k => p (.inl k), fun k => q (.inl k), p (.inr (i, none)), x z, x t,
      fun k hk => hpq _ (fun e => hk (Sum.inl.inj e)), ?_⟩
    simp only [longEval] at hd
    rw [← hpq (.inr (i, none)) (by simp)] at hd
    exact hd
  · obtain ⟨x, p, q, hpq, hd⟩ := (he.1 (.inr (i, none))).mpr (.inr rfl)
    have eu : (fun j => p (.inl j)) = (fun j => q (.inl j)) :=
      funext fun j => hpq (.inl j) (by simp)
    simp only [longEval] at hd
    rw [← eu] at hd
    refine ⟨fun j => p (.inl j), x z, x t, ?_⟩
    exact long_gap (fun s => H (fun j => p (.inl j)) s (x z) (x t)) _ _ hd
  · obtain ⟨p, x, y, hxy, hd⟩ := (he.2 z).mpr (.inl rfl)
    simp only [longEval] at hd
    rw [← hxy t h.symm] at hd
    refine ⟨fun j => p (.inl j), p (.inr (i, none)), x t, ?_⟩
    exact long_gap (fun a => H (fun j => p (.inl j)) (p (.inr (i, none))) a (x t)) _ _ hd
  · obtain ⟨p, x, y, hxy, hd⟩ := (he.2 t).mpr (.inr rfl)
    simp only [longEval] at hd
    rw [← hxy z h] at hd
    exact ⟨fun j => p (.inl j), p (.inr (i, none)), x z, long_gap _ _ _ hd⟩

private theorem long_insert (z t : S) (h : z ≠ t) (i : Ix)
    (D : U → Prop) (H : (U → Bool) → Bool → Wire.BitRow)
    (hf : LongFull D H) : (longRow z t i D).Exact (longEval z t i H) := by
  classical
  obtain ⟨hloc, hdep, hs, hz, ht⟩ := hf
  constructor
  · intro g
    constructor
    · rintro ⟨x, p, q, hpq, hd⟩
      by_contra hn
      have eu : H (fun j => p (.inl j)) = H (fun j => q (.inl j)) :=
        hloc _ _ (fun j hj => hpq _ (fun e => hn (.inl ⟨j, hj, e.symm⟩)))
      have es := hpq (.inr (i, none)) (fun e => hn (.inr e.symm))
      apply hd
      simp only [longEval, eu, es]
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · obtain ⟨u, v, s, a, b, huv, hd⟩ := hdep j hj
        refine ⟨longPins z t a b, longControl i u s, longControl i v s, ?_, ?_⟩
        · intro k hk
          cases k with
          | inl k => exact huv k (fun e => hk (congrArg Sum.inl e))
          | inr _ => rfl
        · simpa only [long_extend z t h i H] using hd
      · obtain ⟨u, a, b, hd⟩ := hs
        refine ⟨longPins z t a b, longControl i u false, longControl i u true, ?_, ?_⟩
        · intro k hk
          cases k with
          | inl _ => rfl
          | inr k =>
            have hki : k ≠ (i, none) := fun e => hk (congrArg Sum.inr e)
            simp [longControl, hki]
        · simpa only [long_extend z t h i H] using hd
  · intro j
    constructor
    · rintro ⟨p, x, y, hxy, hd⟩
      by_contra hn
      have ez := hxy z (fun e => hn (.inl e.symm))
      have et := hxy t (fun e => hn (.inr e.symm))
      apply hd
      simp only [longEval, ez, et]
    · rintro (e | e) <;> subst j
      · obtain ⟨u, s, b, hd⟩ := hz
        refine ⟨longControl i u s, longPins z t false b, longPins z t true b, ?_, ?_⟩
        · intro k hk
          simp [longPins, hk]
        · simpa only [long_extend z t h i H] using hd
      · obtain ⟨u, s, a, hd⟩ := ht
        refine ⟨longControl i u s, longPins z t a false, longPins z t a true, ?_, ?_⟩
        · intro k hk
          simp [longPins, hk]
        · simpa only [long_extend z t h i H] using hd

theorem long_exact [Fintype U] [Fintype S] (z t : S) (h : z ≠ t) (i : Ix)
    (D : U → Prop) (H : (U → Bool) → Bool → Wire.BitRow) :
    (longRow z t i D).Exact (longEval z t i H) ↔ LongFull D H :=
  ⟨long_extract z t h i D H, long_insert z t h i D H⟩

#print axioms long_fit
#print axioms long_hit
#print axioms long_exact

end NRed
