import Base
import Wire
import Mathlib.Data.Finset.Card

/-! Local truth tables and equal-output difference patterns.
Different rows may use different base points, but each logical signal
has the same difference at all physical copies. -/
namespace NRed

structure WirePack where
  X : Wire.F
  Y : Wire.F
  Y' : Wire.F
  Z : Wire.F
  Z' : Wire.F

namespace WirePack
variable (w : WirePack)

def Full : Prop :=
  Wire.Full w.X ∧ Wire.Full w.Y ∧ Wire.Full w.Y' ∧ Wire.Full w.Z ∧ Wire.Full w.Z'

def Hit (q j a b c d : Bool) : Prop :=
  Wire.Diff w.X w.Y w.Y' w.Z w.Z' q j a b c d

def Safe : Prop :=
  ∀ a b c d, w.Hit false false a b c d →
    a = false ∧ b = false ∧ c = false ∧ d = false
end WirePack

def wireParity (r : Wire.P) : Bool := r.1 ^^ r.2.1 ^^ r.2.2

def wireMux (r : Wire.P) : Bool := if r.1 then r.2.2 else r.2.1

def goodWire : WirePack := ⟨wireParity, wireParity, wireMux, wireParity, wireMux⟩

structure SwitchPack (U : Type) where
  A : Wire.F
  B : Wire.F
  H : (U → Bool) → Bool → Wire.BitRow

variable {U : Type}

namespace SwitchPack
variable (w : SwitchPack U)

def Full (D : U → Prop) : Prop :=
  Wire.Full w.A ∧ Wire.Full w.B ∧
  (∀ u v : U → Bool, (∀ i, D i → u i = v i) → w.H u = w.H v) ∧
  (∀ i, D i → ∃ (u v : U → Bool) (s z t : Bool), (∀ j, j ≠ i → u j = v j) ∧ w.H u s z t ≠ w.H v s z t) ∧
  (∃ u z t, w.H u false z t ≠ w.H u true z t) ∧
  (∃ u s t, w.H u s false t ≠ w.H u s true t) ∧
  (∃ u s z, w.H u s z false ≠ w.H u s z true)

def Hit (u : U → Bool) (s x p m z t : Bool) : Prop :=
  Wire.Gate w.A w.B (w.H u s) x p m z t

def Rigid (u : U → Bool) (s : Bool) : Prop :=
  ∀ z t, ¬ w.Hit u s true false false z t

/-- Prefer the positive branch when both can transmit. -/
noncomputable def pick (u : U → Bool) (s : Bool) : Bool := by
  classical
  exact if ∃ z t, w.Hit u s true true false z t then true else false
end SwitchPack

variable [Fintype U]

noncomputable def controlParity (D : U → Prop) (u : U → Bool) : Bool := by
  classical
  exact decide ((Finset.univ.filter (fun i => D i ∧ u i = true)).card % 2 = 1)

/-- The guard interchanges the branches. Control parity enforces dependence
even on permitted coordinates ignored by the chosen strategy. -/
noncomputable def goodSwitch (D : U → Prop) (f : (U → Bool) → Bool) :
    SwitchPack U :=
  ⟨wireParity, wireParity, fun u s z t =>
    controlParity D u ^^ (if f u ^^ s then z else t)⟩

end NRed
