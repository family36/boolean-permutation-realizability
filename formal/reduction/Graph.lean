import Base

/-!
# From a finite CNF counterexample relation to a controlled graph

The order of the stages is an explicit input to buildWith; it is the only
choice made by the finite-type wrapper build.  A stage is either a clause
or a guard, switch and pair of anchors, viewed together.  Unused literal
slots are dummy vertices: they have no incoming advancing edge.  Every
group has both polarities, joined across polarities by all possible digons.
No bound on clause width or multiplicity, and no nonemptiness of clauses,
is needed.
-/

namespace NRed.Layer

abbrev O (U K : Type) := G U × Bool × Option K
abbrev Stage (K : Type) := Ix ⊕ K

theorem card_O (U K : Type) [Fintype U] [Fintype K] :
    Fintype.card (O U K) = (Fintype.card U + 9) * (2 * (Fintype.card K + 1)) := by
  simp [O, G, Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]

variable {U K : Type} {n : ℕ}

private def turn (a : Fin n) : Fin n :=
  if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else ⟨0, by omega⟩

private theorem turn_all (P : Fin n → Prop) (one : ∃ a, P a)
    (step : ∀ a, P a → P (turn a)) : ∀ a, P a := by
  obtain ⟨a, ha⟩ := one
  have np : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have zero : P ⟨0, np⟩ := by
    have reach : ∀ m : ℕ, ∀ t : Fin n, n - t.val ≤ m → P t → P ⟨0, np⟩ := by
      intro m
      induction m with
      | zero => intro t hm; omega
      | succ m ih =>
        intro t hm ht
        have hs := step t ht
        by_cases h : t.val + 1 < n
        · rw [turn, dite_eq_left h] at hs
          exact ih ⟨t.val + 1, h⟩ (by dsimp; omega) hs
        · rw [turn, dite_eq_right h] at hs
          exact hs
    exact reach n a (by omega) ha
  have fromZero : ∀ i, ∀ hi : i < n, P ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact zero
    | succ i ih =>
      intro hi
      have hs := step _ (ih (by omega))
      rw [turn, dite_eq_left hi] at hs
      exact hs
  exact fun t => fromZero t.val t.isLt

def advance (e : Stage K ≃ Fin n) (q : Stage K) : Stage K :=
  e.symm (turn (e q))

private theorem advance_all (e : Stage K ≃ Fin n) (P : Stage K → Prop)
    (one : ∃ q, P q) (step : ∀ q, P q → P (advance e q)) : ∀ q, P q := by
  obtain ⟨q, hq⟩ := one
  have hs : ∀ a, P (e.symm a) → P (e.symm (turn a)) := by
    intro a ha
    simpa only [advance, e.apply_symm_apply] using step (e.symm a) ha
  have first : ∃ a, P (e.symm a) := ⟨e q, by simpa using hq⟩
  intro r
  simpa using turn_all (fun a => P (e.symm a)) first hs (e r)

def gate (i : Ix) : O U K := (.inr (i, none), false, none)
def anchor (i : Ix) (b : Bool) : O U K := (.inr (i, some b), true, none)

def occurrence (k : K) (v : U ⊕ Ix) (b : Bool) : O U K :=
  match v with
  | .inl u => (.inl u, b, some k)
  | .inr i => (.inr (i, some (!b)), false, some k)

def entry (F : Form U K) (q : Stage K) (o : O U K) : Prop :=
  match q with
  | .inl i => o = gate i
  | .inr k => ∃ v b, F.lit k v b ∧ o = occurrence k v b

def route (o : O U K) : Option (Stage K) :=
  match o with
  | (_, _, some k) => some (.inr k)
  | (.inr (i, some _), _, none) => some (.inl i)
  | _ => none

private theorem route_occurrence (k : K) (v : U ⊕ Ix) (b : Bool) :
    route (occurrence k v b) = some (.inr k) := by cases v <;> rfl

def opposite (o r : O U K) : Prop := o.1 = r.1 ∧ o.2.1 ≠ r.2.1

def arc (e : Stage K ≃ Fin n) (F : Form U K) (o : O U K) (t : V (O U K)) : Prop :=
  (∃ r, opposite o r ∧ t = .inl r) ∨
  (∃ i, o = gate i ∧ t = .inr i) ∨
  ∃ q r, route o = some q ∧ entry F (advance e q) r ∧ t = .inl r

def buildWith (e : Stage K ≃ Fin n) (F : Form U K) : Net U (O U K) where
  dep := F.dep
  grp := Prod.fst
  edge := arc e F
  target := anchor

noncomputable def build [Fintype K] (F : Form U K) : Net U (O U K) :=
  buildWith (Fintype.equivFin (Stage K)) F

theorem outgoingWith (e : Stage K ≃ Fin n) (F : Form U K) (o : O U K) :
    ∃ t, (buildWith e F).edge o t := by
  let r : O U K := (o.1, !o.2.1, none)
  exact ⟨.inl r, Or.inl ⟨r, ⟨rfl, by change o.2.1 ≠ !o.2.1; cases o.2.1 <;> decide⟩, rfl⟩⟩

theorem outgoing [Fintype K] (F : Form U K) (o : O U K) :
    ∃ t, (build F).edge o t := outgoingWith _ F o

theorem onto_groups [Fintype K] (F : Form U K) :
    Function.Surjective (build F).grp :=
  fun g => ⟨(g, false, none), rfl⟩

def proper (color : O U K → Bool) : Prop :=
  ∀ o r, opposite o r → color o ≠ color r

private def active (c : O U K → Bool) (p : G U → Bool) (o : O U K) : Prop :=
  p o.1 = c o

private def covered (F : Form U K) (c : O U K → Bool) (p : G U → Bool)
    (b : Ix → Bool) : Prop :=
  (∀ i, active c p (gate i)) ∧ (∀ i, active c p (anchor i (b i))) ∧
  ∀ k, ∃ v d, F.lit k v d ∧ active c p (occurrence k v d)

/-- An assignment covering all stages yields a trap; no colouring assumption. -/
private theorem trap_of_covered (e : Stage K ≃ Fin n) (F : Form U K)
    (c : O U K → Bool) (p : G U → Bool) (b : Ix → Bool)
    (h : covered F c p b) : ¬ (buildWith e F).NoTrap c p b := by
  intro safe
  obtain ⟨hg, ha, hk⟩ := h
  have pick : ∀ q, ∃ o, entry F q o ∧ active c p o := by
    intro q
    cases q with
    | inl i => exact ⟨gate i, rfl, hg i⟩
    | inr k =>
      obtain ⟨v, d, lit, act⟩ := hk k
      exact ⟨occurrence k v d, ⟨v, d, lit, rfl⟩, act⟩
  let W : V (O U K) → Prop :=
    Sum.elim (fun o => active c p o ∧
      ((∃ q, entry F q o) ∨ ∃ i, o = anchor i (b i))) (fun _ => True)
  have next : ∀ o q, route o = some q → ∃ t, arc e F o t ∧ W t := by
    intro o q hr
    obtain ⟨r, he, hp⟩ := pick (advance e q)
    exact ⟨.inl r, Or.inr (Or.inr ⟨q, r, hr, he, rfl⟩), hp, Or.inl ⟨_, he⟩⟩
  have step : ∀ o, W (.inl o) →
      active c p o ∧ ∃ t, arc e F o t ∧ W t := by
    intro o ho
    change active c p o ∧ ((∃ q, entry F q o) ∨ ∃ i, o = anchor i (b i)) at ho
    refine ⟨ho.1, ?_⟩
    rcases ho.2 with ⟨q, he⟩ | ⟨i, rfl⟩
    · cases q with
      | inl i =>
        change o = gate i at he
        subst o
        exact ⟨.inr i, Or.inr (Or.inl ⟨i, rfl, rfl⟩), trivial⟩
      | inr k =>
        change ∃ v d, F.lit k v d ∧ o = occurrence k v d at he
        obtain ⟨v, d, _, rfl⟩ := he
        exact next _ _ (route_occurrence k v d)
    · exact next _ (.inl i) rfl
  have sw : ∀ i, W (.inr i) → W (.inl (anchor i (b i))) :=
    fun i _ => ⟨ha i, Or.inr ⟨i, rfl⟩⟩
  exact safe W step sw (.inr 0) trivial

/-- If both ends of a digon have the same colour, activate their common group. -/
private theorem proper_of_safe (e : Stage K ≃ Fin n) (F : Form U K)
    (c : O U K → Bool) (safe : ∀ p, ∃ b, (buildWith e F).NoTrap c p b) :
    proper c := by
  intro o r h eq
  obtain ⟨b, good⟩ := safe (fun _ => c o)
  let W : V (O U K) → Prop := fun t => t = .inl o ∨ t = .inl r
  have step : ∀ s, W (.inl s) → c o = c s ∧ ∃ t, arc e F s t ∧ W t := by
    intro s hs
    rcases hs with hs | hs
    · have hso : s = o := Sum.inl.inj hs
      subst s
      exact ⟨rfl, .inl r, Or.inl ⟨r, h, rfl⟩, Or.inr rfl⟩
    · have hsr : s = r := Sum.inl.inj hs
      subst s
      exact ⟨eq, .inl o, Or.inl ⟨o, ⟨h.1.symm, Ne.symm h.2⟩, rfl⟩, Or.inl rfl⟩
  have sw : ∀ i, W (.inr i) → W (.inl (anchor i (b i))) := by
    intro i hi
    rcases hi with hi | hi <;> cases hi
  exact good W step sw (.inl o) (Or.inl rfl)

/-- With a proper colouring, every nonempty closed set reaches every stage.
    The set need not itself be a cycle, and may include dummy vertices. -/
private theorem safe_of_uncovered (e : Stage K ≃ Fin n) (F : Form U K)
    (c : O U K → Bool) (p : G U → Bool) (b : Ix → Bool)
    (hc : proper c) (miss : ¬ covered F c p b) :
    (buildWith e F).NoTrap c p b := by
  intro W step sw t ht
  change ∀ o, W (.inl o) → active c p o ∧ ∃ r, arc e F o r ∧ W r at step
  change ∀ i, W (.inr i) → W (.inl (anchor i (b i))) at sw
  let P : Stage K → Prop := fun q => ∃ o, entry F q o ∧ W (.inl o)
  have path : ∀ o, W (.inl o) →
      (∃ i, o = gate i ∧ W (.inr i)) ∨ (∃ q, route o = some q ∧ P (advance e q)) := by
    intro o ho
    obtain ⟨ac, t', edge, wt⟩ := step o ho
    rcases edge with ⟨r, h, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨q, r, hr, en, rfl⟩
    · have ac' := (step r wt).1
      exact False.elim (hc o r h (ac.symm.trans ((congrArg p h.1).trans ac')))
    · exact Or.inl ⟨i, hi, wt⟩
    · exact Or.inr ⟨q, hr, r, en, wt⟩
  have walk : ∀ q o, route o = some q → W (.inl o) → P (advance e q) := by
    intro q o hr ho
    rcases path o ho with ⟨i, rfl, _⟩ | ⟨s, hs, ps⟩
    · simp [gate, route] at hr
    · exact (Option.some.inj (hs.symm.trans hr)) ▸ ps
  have press : ∀ i, W (.inl (gate i)) → W (.inr i) := by
    intro i hi
    rcases path _ hi with ⟨j, he, hj⟩ | ⟨q, hq, _⟩
    · have h : i = j := by simpa [gate] using he
      exact h.symm ▸ hj
    · simp [gate, route] at hq
  have reach : ∀ i, W (.inr i) → P (advance e (.inl i)) :=
    fun i hi => walk _ _ rfl (sw i hi)
  have one : ∃ q, P q := by
    cases t with
    | inr i => exact ⟨_, reach i ht⟩
    | inl o =>
      rcases path o ht with ⟨i, _, hi⟩ | ⟨q, _, hq⟩
      · exact ⟨_, reach i hi⟩
      · exact ⟨_, hq⟩
  have all : ∀ q, P q := by
    apply advance_all e P one
    intro q hq
    obtain ⟨o, he, ho⟩ := hq
    cases q with
    | inl i =>
      change o = gate i at he
      subst o
      exact reach i (press i ho)
    | inr k =>
      change ∃ v d, F.lit k v d ∧ o = occurrence k v d at he
      obtain ⟨v, d, _, rfl⟩ := he
      exact walk _ _ (route_occurrence k v d) ho
  have gates : ∀ i, W (.inl (gate i)) := by
    intro i
    obtain ⟨o, he, ho⟩ := all (.inl i)
    change o = gate i at he
    exact he ▸ ho
  apply miss
  refine ⟨fun i => (step _ (gates i)).1, fun i => (step _ (sw i (press i (gates i)))).1, ?_⟩
  intro k
  obtain ⟨o, he, ho⟩ := all (.inr k)
  change ∃ v d, F.lit k v d ∧ o = occurrence k v d at he
  obtain ⟨v, d, hl, rfl⟩ := he
  exact ⟨v, d, hl, (step _ ho).1⟩


private def signs (o : O U K) : Bool := o.2.1

/-- The forward strategies use exactly the permitted control set as an
    upper bound on dependencies and XOR the guard into the selected bit. -/
theorem strongWith (e : Stage K ≃ Fin n) (F : Form U K) :
    F.Sat → (buildWith e F).Strong := by
  rintro ⟨f, dep, h⟩
  refine ⟨signs, f, dep, ?_⟩
  intro p
  let x : U → Bool := fun u => p (.inl u)
  let sel : Ix → Bool := fun i => f i x ^^ p (.inr (i, none))
  have hc : proper (U := U) (K := K) signs := fun _ _ h => h.2
  apply safe_of_uncovered e F signs p sel hc
  rintro ⟨gates, anchors, clauses⟩
  have choose : ∀ i, sel i = f i x := by
    intro i
    have hg : p (.inr (i, none)) = false := gates i
    simp only [sel, hg, Bool.xor_false]
  apply h x
  intro k
  obtain ⟨v, d, hl, ha⟩ := clauses k
  refine ⟨v, d, hl, ?_⟩
  cases v with
  | inl u => exact ha
  | inr i =>
    change f i x = d
    rw [← choose i]
    have hn : p (.inr (i, some (!d))) = false := ha
    have hy : p (.inr (i, some (sel i))) = true := anchors i
    by_contra ne
    have he : sel i = !d := (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ ne
    rw [he, hn] at hy
    cases hy

private theorem same_sign {c : O U K → Bool} (hc : proper c)
    (g : G U) (d : Bool) (k : K) :
    c (g, d, none) = c (g, d, some k) := by
  have flip : d ≠ !d := by cases d <;> decide
  have one := hc (g, d, none) (g, !d, none) ⟨rfl, flip⟩
  have two := hc (g, d, some k) (g, !d, none) ⟨rfl, flip⟩
  exact (show ∀ a b z : Bool, a ≠ z → b ≠ z → a = b by decide) _ _ _ one two

private def inputs (c : O U K → Bool) (x : U → Bool) : U → Bool :=
  fun u => c (.inl u, x u, none)

/-- Set all guards and selected anchors active.  The other anchor-group
    controls are set independently to activate their literal slots. -/
private def controls (c : O U K → Bool) (x : U → Bool) (y : Ix → Bool) :
    G U → Bool
  | .inl u => inputs c x u
  | .inr (i, none) => c (gate i)
  | .inr (i, some d) => if d = y i then c (anchor i d)
    else c (.inr (i, some d), false, none)

private theorem covers_of_true (F : Form U K) (c : O U K → Bool) (hc : proper c)
    (x : U → Bool) (y : Ix → Bool)
    (h : ∀ k, ∃ v d, F.lit k v d ∧ Sum.elim x y v = d) :
    covered F c (controls c x y) y := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro i
    simp [active, controls, anchor]
  · intro k
    obtain ⟨v, d, hl, he⟩ := h k
    refine ⟨v, d, hl, ?_⟩
    cases v with
    | inl u =>
      change x u = d at he
      subst d
      exact same_sign hc (.inl u) (x u) k
    | inr i =>
      change y i = d at he
      subst d
      have hne : (!y i) ≠ y i := by cases y i <;> decide
      simp only [active, occurrence, controls, ite_eq_right hne]
      exact same_sign hc (.inr (i, some (!y i))) false k

/-- Soundness holds for completely arbitrary guard-dependent choices,
    not merely for strategies obtained from a Skolem function by XOR. -/
theorem soundWith (e : Stage K ≃ Fin n) (F : Form U K) :
    (buildWith e F).Solves → F.Sat := by
  rintro ⟨c, branch, dep, safe⟩
  have hc : proper c := proper_of_safe e F c (fun p => ⟨_, safe p⟩)
  let f : Ix → (U → Bool) → Bool := fun i x => branch i (inputs c x) (c (gate i))
  refine ⟨f, ?_, ?_⟩
  · intro i x z h
    apply dep i (inputs c x) (inputs c z) _ (c (gate i))
    intro u hu
    simp only [inputs, h u hu]
  · intro x bad
    let y : Ix → Bool := fun i => f i x
    have all := covers_of_true F c hc x y bad
    exact trap_of_covered e F c (controls c x y) y all (safe (controls c x y))

private theorem solves_of_strong {A B : Type} (m : Net A B) :
    m.Strong → m.Solves := by
  rintro ⟨c, f, dep, safe⟩
  exact ⟨c, (fun i x s => f i x ^^ s),
    (fun i x y h s => congrArg (fun d => d ^^ s) (dep i x y h)), safe⟩

theorem correctWith (e : Stage K ≃ Fin n) (F : Form U K) :
    F.Sat ↔ (buildWith e F).Solves :=
  ⟨fun h => solves_of_strong _ (strongWith e F h), soundWith e F⟩

theorem strong [Fintype K] (F : Form U K) :
    F.Sat → (build F).Strong := strongWith _ F

theorem sound [Fintype K] (F : Form U K) :
    (build F).Solves → F.Sat := soundWith _ F

theorem correct [Fintype K] (F : Form U K) :
    F.Sat ↔ (build F).Solves := correctWith _ F

end NRed.Layer
