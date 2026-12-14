import GadgetDefs

/-! Wire/switch lemmas for both directions of the reduction. -/
namespace NRed

namespace WirePack
variable (w : WirePack)

theorem zero : w.Hit false false false false false false :=
  ⟨Wire.ok0 w.X, Wire.ok0 w.Y, Wire.ok0 w.Y', Wire.ok0 w.Z, Wire.ok0 w.Z'⟩

/-- Once global injectivity has ruled out purely private differences,
an arbitrary full wire can either cut or transmit an incoming change. -/
theorem transmission (hf : w.Full) (hs : w.Safe) (q : Bool) :
    ∃ a b c d, w.Hit q true a b c d :=
  Wire.transmission _ _ _ _ _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 hs q

end WirePack

theorem wireParity_full : Wire.Full wireParity :=
  ⟨⟨Wire.O, by decide⟩, ⟨Wire.O, by decide⟩, ⟨Wire.O, by decide⟩⟩

theorem wireMux_full : Wire.Full wireMux :=
  ⟨⟨Wire.T, by decide⟩, ⟨Wire.O, by decide⟩, ⟨Wire.E, by decide⟩⟩

theorem goodWire_full : goodWire.Full :=
  ⟨wireParity_full, wireParity_full, wireMux_full, wireParity_full, wireMux_full⟩

theorem wireParity_ok {x y z : Bool} (h : Wire.Ok wireParity (x,y,z)) :
    x = (y ^^ z) := by
  obtain ⟨r, hr⟩ := h
  exact (show ∀ (x y z : Bool) (r : Wire.P),
      wireParity (Wire.plus r (x,y,z)) = wireParity r → x = (y ^^ z) by decide)
    x y z r hr

/-- With the controlling state unchanged, the two bits must change
by equal amounts (parity) and one must be unchanged (mux). -/
private theorem pair_clear {a c : Bool}
    (h₁ : Wire.Ok wireParity (false,a,c)) (h₂ : Wire.Ok wireMux (false,a,c)) :
    a = false ∧ c = false := by
  obtain ⟨r, hr⟩ := h₂
  exact (show ∀ (a c : Bool) (r : Wire.P), false = (a ^^ c) →
      wireMux (Wire.plus r (false,a,c)) = wireMux r → a = false ∧ c = false by decide)
    a c r (wireParity_ok h₁) hr

theorem goodWire_clear {q a b c d : Bool}
    (h : goodWire.Hit q false a b c d) :
    q = false ∧ a = false ∧ b = false ∧ c = false ∧ d = false := by
  have ac := pair_clear h.2.1 h.2.2.1
  have bd := pair_clear h.2.2.2.1 h.2.2.2.2
  have qv : q = (a ^^ b) := wireParity_ok h.1
  rw [ac.1, bd.1] at qv
  exact ⟨qv, ac.1, bd.1, ac.2, bd.2⟩

variable {U : Type}

namespace SwitchPack
variable (w : SwitchPack U)

theorem zero (u : U → Bool) (s : Bool) :
    w.Hit u s false false false false false :=
  ⟨Wire.ok0 w.A, Wire.ok0 w.B, Wire.equal_zero _⟩

theorem pick_congr {D : U → Prop} (hf : w.Full D)
    {u v : U → Bool} (h : ∀ i, D i → u i = v i) (s : Bool) :
    w.pick u s = w.pick v s := by
  have e : w.H u = w.H v := hf.2.2.1 u v h
  unfold pick Hit
  rw [e]

/-- No functional form is imposed on the controlled row. The preferred
branch is defined from its slice alone and always transmits. -/
theorem transmission {D : U → Prop} (hf : w.Full D)
    (u : U → Bool) (s : Bool) (hs : w.Rigid u s) :
    ∃ z t, w.Hit u s true (w.pick u s) (!(w.pick u s)) z t := by
  classical
  have h : (∃ z t, w.Hit u s true true false z t) ∨
      (∃ z t, w.Hit u s true false true z t) :=
    Wire.controlled w.A w.B (w.H u s) hf.1.2.1 hf.1.2.2 hf.2.1.2.1 hf.2.1.2.2 hs
  unfold pick
  split
  · assumption
  · exact h.resolve_left (by assumption)

end SwitchPack

variable [Fintype U]

theorem controlParity_congr (D : U → Prop) {u v : U → Bool}
    (h : ∀ i, D i → u i = v i) : controlParity D u = controlParity D v := by
  classical
  have e : (Finset.univ.filter (fun i => D i ∧ u i = true)) =
      (Finset.univ.filter (fun i => D i ∧ v i = true)) := by
    ext i
    by_cases hi : D i
    · simp [hi, h i hi]
    · simp [hi]
  unfold controlParity
  rw [e]

theorem controlParity_uses (D : U → Prop) (i : U) (hi : D i) :
    Uses (controlParity D) i := by
  classical
  let v : U → Bool := fun j => decide (j = i)
  have e : Finset.univ.filter (fun j => D j ∧ v j = true) = ({i} : Finset U) := by
    ext j
    by_cases h : j = i
    · subst j; simp [v,hi]
    · simp [v,h]
  refine ⟨fun _ => false, v, ?_, ?_⟩
  · intro j h; simp [v,h]
  · unfold controlParity
    rw [e]
    simp

theorem goodSwitch_full (D : U → Prop) (f : (U → Bool) → Bool)
    (hf : ∀ u v : U → Bool, (∀ i, D i → u i = v i) → f u = f v) :
    (goodSwitch D f).Full D := by
  let u₀ : U → Bool := fun _ => false
  refine ⟨wireParity_full, wireParity_full, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    simp only [goodSwitch, controlParity_congr D h, hf u v h]
  · intro i hi
    obtain ⟨u,v,h,e⟩ := controlParity_uses D i hi
    refine ⟨u,v,false,false,false,h,?_⟩
    simpa [goodSwitch] using e
  · refine ⟨u₀,true,false,?_⟩
    exact (show ∀ c d : Bool,
        (c ^^ (if d ^^ false then true else false)) ≠
        (c ^^ (if d ^^ true then true else false)) by decide)
      (controlParity D u₀) (f u₀)
  · refine ⟨u₀, !(f u₀), false, ?_⟩
    exact (show ∀ c d : Bool,
        (c ^^ (if d ^^ !d then false else false)) ≠
        (c ^^ (if d ^^ !d then true else false)) by decide)
      (controlParity D u₀) (f u₀)
  · refine ⟨u₀, f u₀, false, ?_⟩
    exact (show ∀ c d : Bool,
        (c ^^ (if d ^^ d then false else false)) ≠
        (c ^^ (if d ^^ d then false else true)) by decide)
      (controlParity D u₀) (f u₀)

variable {D : U → Prop} {f : (U → Bool) → Bool} {u : U → Bool}
  {s x p m z t : Bool}

/-- A collision propagates the selected branch difference to the state. -/
theorem goodSwitch_state (h : (goodSwitch D f).Hit u s x p m z t) :
    x = (if f u ^^ s then p else m) := by
  obtain ⟨a,b,e⟩ := h.2.2
  have hp : x = (z ^^ p) := wireParity_ok h.1
  have hm : x = (t ^^ m) := wireParity_ok h.2.1
  have hz : (if f u ^^ s then z else t) = false :=
    (show ∀ k c a b z t : Bool,
        (c ^^ (if k then a ^^ z else b ^^ t)) = (c ^^ (if k then a else b)) →
        (if k then z else t) = false by decide)
      (f u ^^ s) (controlParity D u) a b z t e
  exact (show ∀ k x p m z t : Bool, x = (z ^^ p) → x = (t ^^ m) →
      (if k then z else t) = false → x = (if k then p else m) by decide)
    (f u ^^ s) x p m z t hp hm hz

theorem goodSwitch_clear (h : (goodSwitch D f).Hit u s false false false z t) :
    z = false ∧ t = false := by
  have hz : false = (z ^^ false) := wireParity_ok h.1
  have ht : false = (t ^^ false) := wireParity_ok h.2.1
  exact ⟨by simpa using hz.symm, by simpa using ht.symm⟩

#print axioms WirePack.transmission
#print axioms goodWire_full
#print axioms goodWire_clear
#print axioms SwitchPack.pick_congr
#print axioms SwitchPack.transmission
#print axioms goodSwitch_full
#print axioms goodSwitch_state
#print axioms goodSwitch_clear

end NRed
