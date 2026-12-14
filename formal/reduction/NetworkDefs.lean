import GadgetDefs

/-! Interfaces for an unrestricted-degree reduction. A signal has one
difference throughout the network, but each output can use its own local
base point. The control word is common to all outputs. -/
namespace NRed
variable {U O : Type}

abbrev Agg (T : Type) := Bool → (T → Bool) → Bool

namespace Agg
variable {T : Type} (f : Agg T)

def Full (D : T → Prop) : Prop :=
  (∀ b x y, (∀ i, D i → x i = y i) → f b x = f b y) ∧
  (∃ x, f false x ≠ f true x) ∧
  (∀ i, D i → ∃ b, Uses (f b) i)

def Hit (b : Bool) (q : T → Bool) : Prop :=
  ∃ a x, f (a ^^ b) (fun v => x v ^^ q v) = f a x
end Agg

def MainHit (f : Wire.F) (p x b : Bool) : Prop :=
  ∃ a c, f (a ^^ x, p, c ^^ b) = f (a, p, c)

def Net.dst (n : Net U O) : E O → V O
  | .inl (_, v) => v
  | .inr (i, r) => .inl (n.target i r)

structure Pack (U O : Type) where
  main : O → Wire.F
  agg : O → Agg (V O)
  wire : E O → WirePack
  sw : Ix → SwitchPack U

structure Delta (O : Type) where
  x : V O → Bool
  b : O → Bool
  q : E O → Bool
  a : E O → Bool
  w : E O → Bool
  c : E O → Bool
  d : E O → Bool
  z : Ix → Bool
  t : Ix → Bool

def Delta.Zero (δ : Delta O) : Prop :=
  (∀ v, δ.x v = false) ∧ (∀ o, δ.b o = false) ∧
  (∀ e, δ.q e = false) ∧ (∀ e, δ.a e = false) ∧
  (∀ e, δ.w e = false) ∧ (∀ e, δ.c e = false) ∧
  (∀ e, δ.d e = false) ∧ (∀ i, δ.z i = false) ∧ (∀ i, δ.t i = false)

namespace Pack
variable (r : Pack U O) (n : Net U O)

def Full : Prop :=
  (∀ o, Wire.Full (r.main o)) ∧
  (∀ o, Agg.Full (r.agg o) (n.edge o)) ∧
  (∀ e, (r.wire e).Full) ∧
  (∀ i, (r.sw i).Full (n.dep i))

def Cons (p : G U → Bool) (δ : Delta O) : Prop :=
  (∀ o, MainHit (r.main o) (p (n.grp o)) (δ.x (.inl o)) (δ.b o)) ∧
  (∀ o, Agg.Hit (r.agg o) (δ.b o) (fun v => δ.q (.inl (o,v)))) ∧
  (∀ e, (r.wire e).Hit (δ.q e) (δ.x (n.dst e)) (δ.a e) (δ.w e) (δ.c e) (δ.d e)) ∧
  (∀ i, (r.sw i).Hit (fun u => p (.inl u)) (p (.inr (i, none))) (δ.x (.inr i))
    (δ.q (.inr (i,true))) (δ.q (.inr (i,false))) (δ.z i) (δ.t i))

def Good : Prop :=
  r.Full n ∧ ∀ p δ, r.Cons n p δ → δ.Zero
end Pack
end NRed
