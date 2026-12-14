import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Push

namespace NRed

abbrev Ix := Fin 3
abbrev G (U : Type) := U ⊕ (Ix × Option Bool)
abbrev V (O : Type) := O ⊕ Ix
abbrev E (O : Type) := (O × V O) ⊕ (Ix × Bool)

def Agree {A : Type} (D : A → Prop) (x y : A → Bool) := ∀ i, D i → x i = y i

structure Form (U K : Type) where
  dep : Ix → U → Prop
  lit : K → (U ⊕ Ix) → Bool → Prop

def Form.Sat {U K : Type} (F : Form U K) : Prop :=
  ∃ f : Ix → (U → Bool) → Bool,
    (∀ i x y, (∀ u, F.dep i u → x u = y u) → f i x = f i y) ∧
    ∀ x : U → Bool, ¬ ∀ k, ∃ v b, F.lit k v b ∧ Sum.elim x (fun i => f i x) v = b

structure Net (U O : Type) where
  dep : Ix → U → Prop
  grp : O → G U
  edge : O → V O → Prop
  target : Ix → Bool → O

namespace Net
variable {U O : Type} (n : Net U O)
def NoTrap (color : O → Bool) (p : G U → Bool) (sel : Ix → Bool) : Prop :=
  ∀ W : V O → Prop,
    (∀ o, W (.inl o) → p (n.grp o) = color o ∧ ∃ v, n.edge o v ∧ W v) →
    (∀ i, W (.inr i) → W (.inl (n.target i (sel i)))) → ∀ v, ¬ W v

def Solves : Prop :=
  ∃ (color : O → Bool) (branch : Ix → (U → Bool) → Bool → Bool),
    (∀ i x y, (∀ u, n.dep i u → x u = y u) → ∀ s, branch i x s = branch i y s) ∧
    ∀ p : G U → Bool, n.NoTrap color p
      (fun i => branch i (fun u => p (.inl u)) (p (.inr (i, none))))
end Net

def Uses {A : Type} (f : (A → Bool) → Bool) (i : A) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def MatrixReal {P : Type} (M : P → P → Prop) : Prop :=
  ∃ F : (P → Bool) → P → Bool, Function.Bijective F ∧
    ∀ i j, Uses (fun x => F x i) j ↔ M i j

structure Body (A S : Type) where
  ctl : S → A → Prop
  sig : S → S → Prop

abbrev Tables (A S : Type) := S → (A → Bool) → (S → Bool) → Bool

namespace Body
variable {A S : Type} (b : Body A S)
def Exact (t : Tables A S) : Prop :=
  (∀ i a, (∃ x, Uses (fun p => t i p x) a) ↔ b.ctl i a) ∧
  (∀ i j, (∃ p, Uses (t i p) j) ↔ b.sig i j)

def Hit (t : Tables A S) (p : A → Bool) (d : S → Bool) (i : S) : Prop :=
  ∃ x : S → Bool, t i p (fun j => x j ^^ d j) = t i p x

def Safe (t : Tables A S) : Prop :=
  ∀ p d, (∀ i, Hit t p d i) → ∀ j, d j = false

def Possible : Prop := ∃ t, b.Exact t ∧ Safe t
end Body
end NRed


namespace NRed
def Net.Strong {U O : Type} (n : Net U O) : Prop :=
  ∃ (color : O → Bool) (f : Ix → (U → Bool) → Bool),
    (∀ i x y, (∀ u, n.dep i u → x u = y u) → f i x = f i y) ∧
    ∀ p : G U → Bool, n.NoTrap color p
      (fun i => f i (fun u => p (.inl u)) ^^ p (.inr (i, none)))
end NRed
