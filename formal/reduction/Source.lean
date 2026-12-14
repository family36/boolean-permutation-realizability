import Base
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# A circuit matrix for three dependency-quantified choices

A gate has two ports and an arbitrary two-bit truth table. A unary gate may
ignore its second port; either port can repeat the other. Gate indices enforce
a topological order. The CNF describes a counterexample, not a successful
run. Its gate variables belong to the universal block and are not visible to
any of the three choices.
-/

namespace NRed

/-- Primary inputs on the left, gate references on the right. -/
abbrev WireRef (U : Type) (n : ℕ) := (U ⊕ Ix) ⊕ Fin n

structure Circuit (U : Type) (m : ℕ) where
  dep : Ix → U → Prop
  left : (g : Fin m) → WireRef U g.val
  right : (g : Fin m) → WireRef U g.val
  gate : Fin m → Bool → Bool → Bool
  out : WireRef U m

namespace Circuit

variable {U : Type} {m : ℕ}

def readWire {n : ℕ} (x : U → Bool) (z : Ix → Bool) (s : Fin n → Bool) :
    WireRef U n → Bool :=
  Sum.elim (Sum.elim x z) s

/-- The embedding of a preceding gate reference into the list of all gates. -/
def earlier (g : Fin m) (j : Fin g.val) : Fin m :=
  ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩

def step (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) (s : Fin m → Bool)
    (g : Fin m) : Bool :=
  let read := readWire x z (fun j => s (earlier g j))
  C.gate g (read (C.left g)) (read (C.right g))

theorem step_congr (C : Circuit U m) (x : U → Bool) (z : Ix → Bool)
    (s t : Fin m → Bool) (g : Fin m)
    (h : ∀ j : Fin m, j.val < g.val → s j = t j) :
    C.step x z s g = C.step x z t g := by
  have hp : (fun j : Fin g.val => s (earlier g j)) =
      (fun j : Fin g.val => t (earlier g j)) := by
    funext j
    exact h (earlier g j) j.isLt
  unfold step
  rw [hp]

/-- Synchronous circuit evaluation, initially all gates are zero. -/
def iterate (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) : ℕ → Fin m → Bool
  | 0 => fun _ => false
  | k + 1 => C.step x z (iterate C x z k)

/-- After k rounds the first k gate values no longer change. -/
theorem stable (C : Circuit U m) (x : U → Bool) (z : Ix → Bool)
    (k : ℕ) (g : Fin m) (hg : g.val < k) :
    C.iterate x z k g = C.iterate x z (k+1) g := by
  induction k generalizing g with
  | zero => exact False.elim (Nat.not_lt_zero _ hg)
  | succ k ih =>
    change C.step x z (C.iterate x z k) g = C.step x z (C.iterate x z (k+1)) g
    apply step_congr
    intro j hj
    exact ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hg))

def run (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) : Fin m → Bool :=
  C.iterate x z m

def eval (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) : Bool :=
  readWire x z (C.run x z) C.out

def Correct (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) (s : Fin m → Bool) : Prop :=
  ∀ g, s g = C.step x z s g

theorem run_correct (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) :
    C.Correct x z (C.run x z) := by
  intro g
  exact C.stable x z m g g.isLt

theorem run_unique (C : Circuit U m) (x : U → Bool) (z : Ix → Bool)
    (s : Fin m → Bool) (h : C.Correct x z s) : s = C.run x z := by
  have agree (k : ℕ) : ∀ g : Fin m, g.val < k → s g = C.run x z g := by
    induction k with
    | zero => exact fun g hg => False.elim (Nat.not_lt_zero _ hg)
    | succ k ih =>
      intro g hg
      calc
        s g = C.step x z s g := h g
        _ = C.step x z (C.run x z) g := C.step_congr x z s (C.run x z) g
            (fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hg)))
        _ = C.run x z g := (C.run_correct x z g).symm
  funext g
  exact agree m g g.isLt

def Sat (C : Circuit U m) : Prop :=
  ∃ f : Ix → (U → Bool) → Bool,
    (∀ i x y, (∀ u, C.dep i u → x u = y u) → f i x = f i y) ∧
    ∀ x : U → Bool, C.eval x (fun i => f i x) = true

abbrev Extended (U : Type) (m : ℕ) := U ⊕ Fin m
abbrev Clauses (m : ℕ) := (Fin m × Bool × Bool) ⊕ Unit
abbrev Var (U : Type) (m : ℕ) := Extended U m ⊕ Ix

/-- Recode a wire as a variable in the new quantifier blocks. -/
def encode {n : ℕ} (e : Fin n → Fin m) : WireRef U n → Var U m
  | .inl (.inl u) => .inl (.inl u)
  | .inl (.inr i) => .inr i
  | .inr g => .inl (.inr (e g))

def valuation (x : U → Bool) (s : Fin m → Bool) (z : Ix → Bool) : Var U m → Bool :=
  Sum.elim (Sum.elim x s) z

theorem valuation_encode {n : ℕ} (e : Fin n → Fin m) (x : U → Bool)
    (s : Fin m → Bool) (z : Ix → Bool) (w : WireRef U n) :
    valuation x s z (encode e w) = readWire x z (fun g => s (e g)) w := by
  cases w with
  | inl v => cases v <;> rfl
  | inr _ => rfl

/-- A relation on signed literals for the clause
    (left ≠ a) ∨ (right ≠ b) ∨ (result = r). -/
def gateLits {A : Type} (l t o : A) (a b r : Bool) (v : A) (e : Bool) : Prop :=
  (v = l ∧ e = (!a)) ∨ (v = t ∧ e = (!b)) ∨ (v = o ∧ e = r)

private theorem ne_iff_flip (a b : Bool) : a ≠ b ↔ a = (!b) := by
  cases a <;> cases b <;> decide

theorem gateLits_iff {A : Type} (p : A → Bool) (l t o : A) (a b r : Bool) :
    (∃ v e, gateLits l t o a b r v e ∧ p v = e) ↔
      (p l = a → p t = b → p o = r) := by
  constructor
  · rintro ⟨v, e, h, hp⟩ hl ht
    rcases h with ⟨hv,he⟩ | ⟨hv,he⟩ | ⟨hv,he⟩
    · rw [hv, he] at hp
      exact False.elim ((ne_iff_flip _ _).mpr hp hl)
    · rw [hv, he] at hp
      exact False.elim ((ne_iff_flip _ _).mpr hp ht)
    · rw [hv, he] at hp
      exact hp
  · intro h
    by_cases hl : p l = a
    · by_cases ht : p t = b
      · exact ⟨o, r, Or.inr (Or.inr ⟨rfl, rfl⟩), h hl ht⟩
      · exact ⟨t, !b, Or.inr (Or.inl ⟨rfl, rfl⟩), (ne_iff_flip _ _).mp ht⟩
    · exact ⟨l, !a, Or.inl ⟨rfl, rfl⟩, (ne_iff_flip _ _).mp hl⟩

/-- Four consistency clauses per gate and one output-zero clause.
    No membership predicate for a gate is added to a dependency set. -/
def cnf (C : Circuit U m) : Form (Extended U m) (Clauses m) where
  dep i := Sum.elim (C.dep i) (fun _ => False)
  lit k := match k with
    | .inl (g,a,b) =>
      gateLits (encode (earlier g) (C.left g)) (encode (earlier g) (C.right g))
        (.inl (.inr g)) a b (C.gate g a b)
    | .inr _ => fun v e => v = encode id C.out ∧ e = false

def Bad (C : Circuit U m) (w : Extended U m → Bool) (z : Ix → Bool) : Prop :=
  ∀ k, ∃ v b, C.cnf.lit k v b ∧ Sum.elim w z v = b

theorem gate_iff (C : Circuit U m) (x : U → Bool) (s : Fin m → Bool)
    (z : Ix → Bool) (g : Fin m) (a b : Bool) :
    (∃ v e, C.cnf.lit (.inl (g,a,b)) v e ∧ valuation x s z v = e) ↔
    (readWire x z (fun j => s (earlier g j)) (C.left g) = a →
      readWire x z (fun j => s (earlier g j)) (C.right g) = b →
      s g = C.gate g a b) := by
  exact (gateLits_iff (valuation x s z)
    (encode (earlier g) (C.left g)) (encode (earlier g) (C.right g))
    (.inl (.inr g)) a b (C.gate g a b)).trans (by
      rw [valuation_encode, valuation_encode]
      rfl)

/-- A satisfying assignment to the clauses is precisely a correct gate
    assignment with a false output. In particular the gate values are unique. -/
theorem bad_iff (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) (s : Fin m → Bool) :
    C.Bad (Sum.elim x s) z ↔ s = C.run x z ∧ C.eval x z = false := by
  constructor
  · intro h
    have hc : C.Correct x z s := by
      intro g
      let p := readWire x z (fun j => s (earlier g j))
      exact (C.gate_iff x s z g (p (C.left g)) (p (C.right g))).mp
        (h (.inl (g, p (C.left g), p (C.right g)))) rfl rfl
    have hs := C.run_unique x z s hc
    obtain ⟨v, b, hl, hv⟩ := h (.inr ())
    change v = encode id C.out ∧ b = false at hl
    change valuation x s z v = b at hv
    rw [hl.1, hl.2, valuation_encode, hs] at hv
    exact ⟨hs, hv⟩
  · rintro ⟨hs, hout⟩ k
    subst s
    rcases k with ⟨g, a, b⟩ | q
    · apply (C.gate_iff x (C.run x z) z g a b).mpr
      intro h₁ h₂
      rw [C.run_correct x z g]
      unfold step
      simp only [h₁, h₂]
    · refine ⟨encode id C.out, false, ?_, ?_⟩
      · exact ⟨rfl, rfl⟩
      · change valuation x (C.run x z) z (encode id C.out) = false
        rw [valuation_encode]
        exact hout

theorem counterexample_iff (C : Circuit U m) (x : U → Bool) (z : Ix → Bool) :
    (∃ s : Fin m → Bool, C.Bad (Sum.elim x s) z) ↔ C.eval x z = false := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((C.bad_iff x z s).mp hs).2
  · intro h
    exact ⟨C.run x z, (C.bad_iff x z _).mpr ⟨rfl, h⟩⟩

@[simp] theorem dep_input (C : Circuit U m) (i : Ix) (u : U) :
    C.cnf.dep i (.inl u) ↔ C.dep i u := Iff.rfl

@[simp] theorem not_dep_gate (C : Circuit U m) (i : Ix) (g : Fin m) :
    ¬ C.cnf.dep i (.inr g) := fun h => h

theorem dep_disjoint (C : Circuit U m) (h : ∀ i j u, C.dep i u → C.dep j u → i = j) :
    ∀ i j u, C.cnf.dep i u → C.cnf.dep j u → i = j := by
  intro i j u hi hj
  cases u with
  | inl u => exact h i j u hi hj
  | inr g => exact False.elim (C.not_dep_gate i g hi)

theorem dep_nonempty (C : Circuit U m) (h : ∀ i, ∃ u, C.dep i u) :
    ∀ i, ∃ u, C.cnf.dep i u := by
  intro i
  obtain ⟨u, hu⟩ := h i
  exact ⟨.inl u, hu⟩

/-- The forward strategies drop the gate coordinates. Conversely, read the
    new strategies with gate coordinates zero; their permitted arguments imply
    that they give the same values even at the genuine circuit trace. -/
theorem sat_iff (C : Circuit U m) : C.Sat ↔ C.cnf.Sat := by
  constructor
  · rintro ⟨f, hdep, hok⟩
    refine ⟨fun i w => f i (fun u => w (.inl u)), ?_, ?_⟩
    · intro i w w' hw
      exact hdep i _ _ (fun u hu => hw (.inl u) hu)
    · intro w hbad
      let x : U → Bool := fun u => w (.inl u)
      let s : Fin m → Bool := fun g => w (.inr g)
      have hw : Sum.elim x s = w := by
        funext t
        cases t <;> rfl
      have hb : C.Bad (Sum.elim x s) (fun i => f i x) := by
        rw [hw]
        exact hbad
      have hf := (C.counterexample_iff x (fun i => f i x)).mp ⟨s,hb⟩
      have hft : false = true := hf.symm.trans (hok x)
      cases hft
  · rintro ⟨f, hdep, hok⟩
    let pad (x : U → Bool) : Extended U m → Bool := Sum.elim x (fun _ => false)
    refine ⟨fun i x => f i (pad x), ?_, ?_⟩
    · intro i x y h
      apply hdep
      intro u hu
      cases u with
      | inl a => exact h a hu
      | inr _ => rfl
    · intro x
      let z : Ix → Bool := fun i => f i (pad x)
      change C.eval x z = true
      cases hv : C.eval x z with
      | true => rfl
      | false =>
        obtain ⟨s, hs⟩ := (C.counterexample_iff x z).mpr hv
        have heq : (fun i => f i (Sum.elim x s)) = z := by
          funext i
          apply hdep
          intro u hu
          cases u with
          | inl _ => rfl
          | inr g => exact False.elim (C.not_dep_gate i g hu)
        exfalso
        apply hok (Sum.elim x s)
        change C.Bad (Sum.elim x s) (fun i => f i (Sum.elim x s))
        rw [heq]
        exact hs

theorem card_extended (U : Type) [Fintype U] (m : ℕ) :
    Fintype.card (Extended U m) = Fintype.card U + m := by
  simp [Extended]

theorem card_clauses (m : ℕ) :
    Fintype.card (Clauses m) = m * 4 + 1 := by
  simp [Clauses]

/-- The number of input and clause indices, including all auxiliary inputs.
    The output order bound is linear even without assuming disjointness. -/
theorem size_bound (U : Type) [Fintype U] (m : ℕ) :
    Fintype.card (Extended U m) + Fintype.card (Clauses m) ≤
      5 * (Fintype.card U + m + 1) := by
  rw [card_extended, card_clauses]
  omega

#print axioms run_correct
#print axioms run_unique
#print axioms bad_iff
#print axioms counterexample_iff
#print axioms sat_iff
#print axioms dep_disjoint
#print axioms dep_nonempty
#print axioms size_bound

end Circuit
end NRed
