import NetworkDefs

/-! Local facts for the two ordinary outputs. -/
namespace NRed
variable {T : Type}

theorem MainHit.zero (f : Wire.F) (p : Bool) : MainHit f p false false :=
  ⟨false,false,rfl⟩

theorem Agg.zero (f : Agg T) : Agg.Hit f false (fun _ => false) := by
  refine ⟨false,fun _ => false,?_⟩
  rfl

private theorem twice {a b c : Bool} (h : a ≠ b) (k : b ≠ c) : a = c :=
  (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ h k

/-- The state is forced to flip first. A witness for the last
variable then gives a control value at which the state can follow it. -/
theorem MainHit.color {f : Wire.F} (hf : Wire.Full f)
    (h : ∀ p, ¬ MainHit f p true false) :
    ∃ p, MainHit f p true true := by
  obtain ⟨⟨a,p,b⟩,ht⟩ := hf.2.2
  change f (a ^^ false,p ^^ false,b ^^ true) ≠ f (a,p,b) at ht
  simp only [Bool.xor_false] at ht
  refine ⟨p,a,b,twice ?_ ht⟩
  intro hx
  apply h p
  exact ⟨a,b ^^ true,by simpa only [Bool.xor_false] using hx⟩

def spike (v : T) [DecidableEq T] : T → Bool := fun w => decide (w = v)

/-- A single essential terminal can be passed on by a compensating
flip of the aggregate bit. Only its difference, not its origin, is fixed. -/
theorem Agg.pass [DecidableEq T] {f : Agg T} {D : T → Prop} (hf : Agg.Full f D)
    (h : ¬ Agg.Hit f true (fun _ => false)) {v : T} (hv : D v) :
    Agg.Hit f true (spike v) := by
  obtain ⟨b,x,y,hxy,ne⟩ := hf.2.2 v hv
  have flip : x v ≠ y v := by
    intro h₀
    apply ne
    have he : x = y := by
      funext w
      by_cases hw : w = v
      · rw [hw,h₀]
      · exact hxy w hw
    rw [he]
  have same : (fun w => x w ^^ spike v w) = y := by
    funext w
    by_cases hw : w = v
    · subst w
      simp only [spike, decide_true]
      exact (show ∀ a b : Bool, a ≠ b → (a ^^ true) = b by decide) _ _ flip
    · simpa [spike,hw] using hxy w hw
  refine ⟨b,x,?_⟩
  rw [same]
  refine twice ?_ (Ne.symm ne)
  intro t
  apply h
  exact ⟨b,y,by simpa only [Bool.xor_false] using t⟩

def chosenMain (k : Bool) : Wire.F := fun y =>
  y.1 ^^ (if y.2.1 = k then y.2.2 else false)

theorem chosenMain_full (k : Bool) : Wire.Full (chosenMain k) := by
  refine ⟨⟨(false,k,false),?_⟩,⟨(false,k,true),?_⟩,⟨(false,k,false),?_⟩⟩ <;>
    cases k <;> decide

theorem chosenMain_on {k p b : Bool} (h : MainHit (chosenMain k) p true b) :
    p = k ∧ b = true := by
  obtain ⟨a,c,eq⟩ := h
  by_cases hp : p = k
  · refine ⟨hp,?_⟩
    cases b
    · simp [chosenMain,hp] at eq
    · rfl
  · simp [chosenMain,hp] at eq

/-- OR instead of parity suffices at an unbounded-arity output. -/
noncomputable def chosenAgg (D : T → Prop) : Agg T := by
  classical
  exact fun b x => if ∃ v, D v ∧ x v = true then !b else b

theorem chosenAgg_full (D : T → Prop) : Agg.Full (chosenAgg D) D := by
  classical
  refine ⟨?_,⟨fun _ => false,?_⟩,?_⟩
  · intro b x y he
    have hy : (∃ v, D v ∧ x v = true) ↔ (∃ v, D v ∧ y v = true) := by
      constructor
      · rintro ⟨v,hv,hs⟩
        exact ⟨v,hv,(he v hv).symm.trans hs⟩
      · rintro ⟨v,hv,hs⟩
        exact ⟨v,hv,(he v hv).trans hs⟩
    simp only [chosenAgg,hy]
  · simp [chosenAgg]
  · intro v hv
    refine ⟨false,fun _ => false,spike v,?_,?_⟩
    · intro w hw; simp [spike,hw]
    · have h : ∃ w, D w ∧ spike v w = true := ⟨v,hv,by simp [spike]⟩
      simp [chosenAgg,h]

theorem chosenAgg_clear {D : T → Prop} {b : Bool} {q : T → Bool}
    (h : Agg.Hit (chosenAgg D) b q)
    (hz : ∀ v, D v → q v = false) : b = false := by
  obtain ⟨a,x,e⟩ := h
  have same : ∀ v, D v → (x v ^^ q v) = x v := by
    intro v hv; simp [hz v hv]
  rw [(chosenAgg_full D).1 _ _ x same] at e
  cases b
  · rfl
  · unfold chosenAgg at e
    split at e <;> simp at e

end NRed
