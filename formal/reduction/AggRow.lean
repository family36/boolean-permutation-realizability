import Rows

/-! The aggregate row has no control inputs. Its ports consist of the
aggregate signal b and the distinct terminals q v; only D-terminals are
essential. The lifting below also handles empty and singleton port sets. -/
namespace NRed

variable {A S V : Type}

/-- Extend arbitrary local values to one physical row's base point. -/
private noncomputable def aggExtend (b : S) (q : V → S)
    (a : Bool) (x : V → Bool) (j : S) : Bool := by
  classical
  exact if j = b then a else if h : ∃ i, j = q i then x h.choose else false

private theorem aggExtend_b (b : S) (q : V → S) (a : Bool) (x : V → Bool) :
    aggExtend b q a x b = a := by
  simp [aggExtend]

private theorem aggExtend_q (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (a : Bool) (x : V → Bool) (i : V) :
    aggExtend b q a x (q i) = x i := by
  classical
  have h : ∃ j, q i = q j := ⟨i,rfl⟩
  unfold aggExtend
  rw [ite_eq_right (sep i).symm, dite_eq_left h]
  exact congrArg x (inj h.choose_spec.symm)

private theorem aggExtend_agree {b : S} {q : V → S} {a a' : Bool} {x y : V → Bool} {j : S}
    (hb : j = b → a = a') (hq : ∀ i, j = q i → x i = y i) :
    aggExtend b q a x j = aggExtend b q a' y j := by
  classical
  unfold aggExtend
  by_cases h : j = b
  · rw [ite_eq_left h, ite_eq_left h, hb h]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases e : ∃ i, j = q i
  · rw [dite_eq_left e, dite_eq_left e]
    exact hq _ e.choose_spec
  · rw [dite_eq_right e, dite_eq_right e]

private theorem aggExtend_eval (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (f : Agg V) (p : A → Bool) (a : Bool) (x : V → Bool) :
    aggEval b q f p (aggExtend b q a x) = f a x := by
  unfold aggEval
  rw [aggExtend_b, show (fun i => aggExtend b q a x (q i)) = x from
    funext (aggExtend_q b q inj sep a x)]

private theorem agg_uses_b (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (f : Agg V) (p : A → Bool) :
    Uses (aggEval b q f p) b ↔ ∃ x, f false x ≠ f true x := by
  constructor
  · rintro ⟨x,y,hxy,ne⟩
    have e : (fun i => y (q i)) = (fun i => x (q i)) :=
      funext fun i => (hxy _ (sep i).symm).symm
    unfold aggEval at ne
    rw [e] at ne
    refine ⟨fun i => x (q i), ?_⟩
    intro h
    apply ne
    cases x b <;> cases y b <;> simp [h]
  · rintro ⟨x,ne⟩
    refine ⟨aggExtend b q false x, aggExtend b q true x, ?_, ?_⟩
    · intro j hj
      exact aggExtend_agree (fun e => (hj e).elim) (fun _ _ => rfl)
    · rwa [aggExtend_eval b q inj sep, aggExtend_eval b q inj sep]

private theorem agg_uses_q (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (f : Agg V) (p : A → Bool) (i : V) :
    Uses (aggEval b q f p) (q i) ↔ ∃ a, Uses (f a) i := by
  constructor
  · rintro ⟨x,y,hxy,ne⟩
    refine ⟨x b, fun j => x (q j), fun j => y (q j), ?_, ?_⟩
    · exact fun j hj => hxy _ (fun e => hj (inj e))
    · unfold aggEval at ne
      rwa [← hxy b (sep i)] at ne
  · rintro ⟨a,x,y,hxy,ne⟩
    refine ⟨aggExtend b q a x, aggExtend b q a y, ?_, ?_⟩
    · intro j hj
      apply aggExtend_agree (fun _ => rfl)
      intro v e
      exact hxy v (fun h => hj (e.trans (congrArg q h)))
    · rwa [aggExtend_eval b q inj sep, aggExtend_eval b q inj sep]

theorem agg_exact [Fintype V] (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (D : V → Prop) (f : Agg V) :
    (aggRow (A:=A) b q D).Exact (aggEval b q f) ↔ Agg.Full f D := by
  let p₀ : A → Bool := fun _ => false
  constructor
  · intro he
    have eq (i : V) : (∃ a, Uses (f a) i) ↔ D i := by
      constructor
      · intro h
        have hu := (agg_uses_q b q inj sep f p₀ i).mpr h
        rcases (he.2 (q i)).mp ⟨p₀,hu⟩ with e | ⟨j,hj,e⟩
        · exact (sep i e.symm).elim
        · exact (inj e).symm ▸ hj
      · intro h
        obtain ⟨p,hp⟩ := (he.2 (q i)).mpr (.inr ⟨i,h,rfl⟩)
        exact (agg_uses_q b q inj sep f p i).mp hp
    obtain ⟨p,hp⟩ := (he.2 b).mpr (.inl rfl)
    refine ⟨?_, (agg_uses_b b q inj sep f p).mp hp, fun i => (eq i).mpr⟩
    intro a x y h
    exact uses_congr (f a) (fun i hi => h i ((eq i).mp ⟨a,hi⟩))
  · intro hf
    constructor
    · intro a
      constructor
      · rintro ⟨x,p,p',_,ne⟩
        exact (ne rfl).elim
      · exact fun h => False.elim h
    · intro j
      constructor
      · rintro ⟨p,x,y,hxy,ne⟩
        by_contra h
        have hb : x b = y b := hxy _ (fun e => h (.inl e.symm))
        have hq : ∀ i, D i → x (q i) = y (q i) :=
          fun i hi => hxy _ (fun e => h (.inr ⟨i,hi,e.symm⟩))
        apply ne
        unfold aggEval
        rw [hb]
        exact hf.1 _ _ _ hq
      · rintro (rfl | ⟨i,hi,rfl⟩)
        · exact ⟨p₀, (agg_uses_b _ q inj sep f p₀).mpr hf.2.1⟩
        · exact ⟨p₀, (agg_uses_q b q inj sep f p₀ i).mpr (hf.2.2 i hi)⟩

/-- Any exact global table factors through the local aggregate ports. -/
theorem agg_fit [Fintype A] [Fintype S] (b : S) (q : V → S)
    (inj : Function.Injective q) (sep : ∀ v, b ≠ q v) (D : V → Prop)
    (r : Table A S) (he : (aggRow b q D).Exact r) :
    ∃ f, r = aggEval b q f := by
  refine ⟨fun a x => r (fun _ => false) (aggExtend b q a x), ?_⟩
  funext p x
  unfold aggEval
  apply he.congr
  · exact fun _ h => False.elim h
  · intro j hj
    rcases hj with rfl | ⟨i,_,rfl⟩
    · exact (aggExtend_b _ _ _ _).symm
    · exact (aggExtend_q b q inj sep (x b) (fun v => x (q v)) i).symm

/-- There is no constraint on the base values at unused ports. -/
theorem agg_hit (b : S) (q : V → S) (inj : Function.Injective q)
    (sep : ∀ v, b ≠ q v) (f : Agg V) (p : A → Bool) (d : S → Bool) :
    RowHit (aggEval b q f) p d ↔ Agg.Hit f (d b) (fun v => d (q v)) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x b, fun v => x (q v), hx⟩
  · rintro ⟨a,x,hx⟩
    refine ⟨aggExtend b q a x, ?_⟩
    rw [aggExtend_eval b q inj sep]
    unfold aggEval
    simp only [aggExtend_b, aggExtend_q b q inj sep]
    exact hx

#print axioms agg_exact
#print axioms agg_fit
#print axioms agg_hit

end NRed
