import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Push

namespace Wire
abbrev P := Bool × Bool × Bool
abbrev F := P → Bool
def plus (x y : P) : P := (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)
def O : P := (false,false,false)
def E : P := (true,false,false)
def T : P := (false,true,false)
def C : P := (false,false,true)
def Essential (f : F) (d : P) := ∃ x, f (plus x d) ≠ f x
def Full (f : F) := Essential f E ∧ Essential f T ∧ Essential f C
def Ok (f : F) (d : P) : Prop := ∃ x, f (plus x d) = f x
def Even (u : P) := (u.1 ^^ u.2.1 ^^ u.2.2) = false
def Pair (f g : F) (j a : Bool) := ∃ c, Ok f (j,a,c) ∧ Ok g (j,a,c)
def Span (r s x : P) := x = O ∨ x = r ∨ x = s ∨ x = plus r s
instance (r s x : P) : Decidable (Span r s x) := by unfold Span; infer_instance

set_option maxHeartbeats 900000 in
theorem plane : ∀ r s u v : P, r ≠ O → s ≠ O → r ≠ s →
    Span r s u ∨ Span r s v ∨ Span r s (plus u v) := by decide +kernel

theorem p0 (x : P) : plus x O = x :=
  (show ∀ t : P, plus t O = t by decide) x

theorem comm (x y : P) : plus x y = plus y x :=
  (show ∀ x y : P, plus x y = plus y x by decide) x y

theorem assoc (x y z : P) : plus x (plus y z) = plus (plus x y) z :=
  (show ∀ x y z : P, plus x (plus y z) = plus (plus x y) z by decide +kernel) x y z

theorem self (x : P) : plus x x = O :=
  (show ∀ x : P, plus x x = O by decide) x

theorem ok0 (f : F) : Ok f O := ⟨O,by rw [p0]⟩

def Stable (f : F) (u : P) := ∀ x, f (plus x u) = (f x ^^ (f u ^^ f O))

theorem deny (f : F) (u : P) (h : ¬ Ok f u) : Stable f u := by
  have ne (x : P) : f (plus x u) ≠ f x := fun e => h ⟨x,e⟩
  have h0 := ne O
  rw [comm,p0] at h0
  intro x
  exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → a = (b ^^ (c ^^ d)) by decide)
    _ _ _ _ (ne x) h0

theorem stable_add (f : F) (r s : P) (hr : Stable f r) (hs : Stable f s) :
    Stable f (plus r s) := by
  intro x
  rw [assoc,hs,hr,hs r]
  exact (show ∀ a b c d : Bool, ((a ^^ (b ^^ d)) ^^ (c ^^ d)) =
    (a ^^ ((b ^^ (c ^^ d)) ^^ d)) by decide) _ _ _ _

theorem linear (f : F) (r s : P) (nr : ¬ Ok f r) (ns : ¬ Ok f s) (ne : r ≠ s) :
    ∀ v, Stable f v := by
  have localS (x : P) (h : Span r s x) : Stable f x := by
    rcases h with h|h|h|h <;> rw [h]
    · intro y; simp [p0]
    · exact deny _ _ nr
    · exact deny _ _ ns
    · exact stable_add _ _ _ (deny _ _ nr) (deny _ _ ns)
  have r0 : r ≠ O := by rintro rfl; exact nr (ok0 f)
  have s0 : s ≠ O := by rintro rfl; exact ns (ok0 f)
  intro v x
  rcases plane r s x v r0 s0 ne with hx|hv|h
  · rw [comm,localS x hx]
    exact (show ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) by decide) _ _ _
  · exact localS v hv x
  · have k := localS _ h x
    rw [assoc, self, comm O, p0] at k
    exact (show ∀ a b c d : Bool, a = (b ^^ (c ^^ d)) → c = (b ^^ (a ^^ d)) by decide)
      _ _ _ _ k



theorem allows (f : F) (d : P) (h : Essential f d) (z : P) :
    Ok f z ∨ Ok f (plus z d) := by
  classical
  obtain ⟨x,e⟩ := h
  by_contra k
  push Not at k
  have b₁ : f (plus (plus x z) z) ≠ f (plus x z) := fun a => k.1 ⟨_,a⟩
  have b₂ : f (plus (plus x z) (plus z d)) ≠ f (plus x z) := fun a => k.2 ⟨_,a⟩
  rw [← assoc,self,p0] at b₁
  rw [assoc,← assoc x z z,self,p0] at b₂
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → b ≠ a → False by decide)
    _ _ _ b₁ b₂ e

theorem par (f : F) (hf : Full f) (lin : ∀ d, Stable f d) (j a : Bool) :
    Ok f (j,a,j ^^ a) := by
  have fixed (d : P) (h : Essential f d) (x : P) : f (plus x d) ≠ f x := by
    obtain ⟨y,hy⟩ := h
    rw [lin d y] at hy
    rw [lin d x]
    exact (show ∀ a b c : Bool, (a ^^ c) ≠ a → (b ^^ c) ≠ b by decide)
      _ _ _ hy
  have two (d t : P) (hd : Essential f d) (ht : Essential f t) :
      Ok f (plus d t) := by
    refine ⟨O, ?_⟩
    rw [assoc]
    exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide)
      _ _ _ (fixed t ht _) (fixed d hd _)
  cases j <;> cases a
  · exact ok0 f
  · exact two T C hf.2.1 hf.2.2
  · exact two E C hf.1 hf.2.2
  · exact two E T hf.1 hf.2.1

theorem hole (f g : F) (_hf : Full f) (hg : Full g) (j a : Bool)
    (no : ¬ Pair f g j a) : ∃ c, ¬ Ok f (j,a,c) := by
  classical
  have pick : Ok g (j,a,false) ∨ Ok g (j,a,true) := by
    simpa [plus,C] using allows g C hg.2.2 (j,a,false)
  rcases pick with h|h
  · exact ⟨false,fun y => no ⟨_,y,h⟩⟩
  · exact ⟨true,fun y => no ⟨_,y,h⟩⟩

theorem two_holes (f g : F) (hf : Full f) (hg : Full g) (j a k b : Bool)
    (ne : j ≠ k ∨ a ≠ b) : Pair f g j a ∨ Pair f g k b := by
  classical
  by_contra h
  push Not at h
  have flip (j a : Bool) (k : ¬ Pair f g j a) : ¬ Pair g f j a := by
    rintro ⟨c,w,z⟩; exact k ⟨c,z,w⟩
  obtain ⟨c,hc⟩ := hole _ _ hf hg _ _ h.1
  obtain ⟨d,hd⟩ := hole _ _ hf hg _ _ h.2
  obtain ⟨r,hr⟩ := hole _ _ hg hf _ _ (flip _ _ h.1)
  obtain ⟨s,hs⟩ := hole _ _ hg hf _ _ (flip _ _ h.2)
  have mismatch (u v : Bool) : (j,a,u) ≠ (k,b,v) := by
    intro eq; simp at eq; exact ne.elim (fun m => m eq.1) (fun m => m eq.2.1)
  exact h.1 ⟨j ^^ a, par f hf (linear f _ _ hc hd (mismatch _ _)) j a,
    par g hg (linear g _ _ hr hs (mismatch _ _)) j a⟩

/-- Five rows, written on their independent physical copies, with shared
differences in the order q,j,a,b,c,d. -/
def Diff (X Y Y' Z Z' : F) (q j a b c d : Bool) : Prop :=
  Ok X (q,a,b) ∧ Ok Y (j,a,c) ∧ Ok Y' (j,a,c) ∧ Ok Z (j,b,d) ∧ Ok Z' (j,b,d)

def Safe (X Y Y' Z Z' : F) : Prop :=
  ∀ a b c d, Diff X Y Y' Z Z' false false a b c d →
    a = false ∧ b = false ∧ c = false ∧ d = false

theorem source (X : F) :
    Ok X (false,false,true) ∨ Ok X (false,true,false) ∨ Ok X (false,true,true) := by
  have mix (u v : P) (e : X u = X v) : Ok X (plus u v) := by
    refine ⟨u, ?_⟩
    rw [assoc,self,comm O,p0,e]
  have either : X O = X C ∨ X O = X T ∨ X T = X C :=
    (show ∀ a b c : Bool, a = b ∨ a = c ∨ c = b by decide) _ _ _
  rcases either with h|h|h
  · exact Or.inl (mix O C h)
  · exact Or.inr (Or.inl (mix O T h))
  · exact Or.inr (Or.inr (mix T C h))

theorem transmission (X Y Y' Z Z' : F) (hx : Full X) (hy : Full Y)
    (hy' : Full Y') (hz : Full Z) (hz' : Full Z') (safe : Safe X Y Y' Z Z')
    (q : Bool) : ∃ a b c d, Diff X Y Y' Z Z' q true a b c d := by
  classical
  have one : ¬ Pair Y Y' false true ∨ ¬ Pair Z Z' false true := by
    by_contra h
    push Not at h
    obtain ⟨c,y,y'⟩ := h.1
    obtain ⟨d,z,z'⟩ := h.2
    rcases source X with u|u|u
    · exact (show true ≠ false by decide) (safe _ _ _ _
        ⟨u,ok0 Y,ok0 Y',z,z'⟩).2.1
    · exact (show true ≠ false by decide) (safe _ _ _ _
        ⟨u,y,y',ok0 Z,ok0 Z'⟩).1
    · exact (show true ≠ false by decide) (safe _ _ _ _ ⟨u,y,y',z,z'⟩).1
  have exists_bit (f g : F) (hf : Full f) (hg : Full g) : ∃ a, Pair f g true a := by
    rcases two_holes f g hf hg true false true true (by decide) with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  rcases one with hy0|hz0
  · obtain ⟨b,d,z,z'⟩ := exists_bit _ _ hz hz'
    have pick : ∃ a, Ok X (q,a,b) := by
      rcases allows X T hx.2.1 (q,false,b) with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,by simpa [plus,T] using h⟩
    obtain ⟨a,x⟩ := pick
    obtain ⟨c,y,y'⟩ := (two_holes Y Y' hy hy' false true true a (Or.inl (by decide))).resolve_left hy0
    exact ⟨a,b,c,d,x,y,y',z,z'⟩
  · obtain ⟨a,c,y,y'⟩ := exists_bit _ _ hy hy'
    have pick : ∃ b, Ok X (q,a,b) := by
      rcases allows X C hx.2.2 (q,a,false) with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,by simpa [plus,C] using h⟩
    obtain ⟨b,x⟩ := pick
    obtain ⟨d,z,z'⟩ := (two_holes Z Z' hz hz' false true true b (Or.inl (by decide))).resolve_left hz0
    exact ⟨a,b,c,d,x,y,y',z,z'⟩

#print axioms transmission
end Wire

namespace Wire

/-- Physical copies in a switch are independent except for their differences.
The letters are P,N,U,V,a,b, in this order. -/
def Switch (A B C' D : F) (p n u v a b : Bool) : Prop :=
  Ok A (p,p,n) ∧ Ok B (p,u,a) ∧ Ok C' (n,v,b) ∧ Ok D (a,a,b)

def NoLeak (A B C' D : F) : Prop :=
  ∀ p n a b, Switch A B C' D p n false false a b →
    p = false ∧ n = false ∧ a = false ∧ b = false

/-- Feed-through is forced on at least one of the two channels.
Only essentiality of U,V in the middle two rows is needed. -/
theorem selector (A B C' D : F) (ha : Full A)
    (hb : Essential B T) (hc : Essential C' T) (safe : NoLeak A B C' D) :
    Switch A B C' D true false true false false false ∨
    Switch A B C' D false true false true false false := by
  classical
  have pick : Ok A (true,true,false) ∨ Ok A (false,false,true) := by
    by_contra h
    push Not at h
    exact h.1 (par A ha (linear A _ _ h.1 h.2 (by decide)) true true)
  rcases pick with a|a
  · left
    have cut : ¬ Ok B E := fun k => (show true ≠ false by decide)
      (safe _ _ _ _ ⟨a,k,ok0 C',ok0 D⟩).1
    exact ⟨a,(allows B T hb E).resolve_left cut,ok0 C',ok0 D⟩
  · right
    have cut : ¬ Ok C' E := fun k => (show true ≠ false by decide)
      (safe _ _ _ _ ⟨a,ok0 B,k,ok0 D⟩).2.1
    exact ⟨a,ok0 B,(allows C' T hc E).resolve_left cut,ok0 D⟩

#print axioms selector
end Wire

namespace Wire

/-- H is a two-input slice, after fixing the guard and all designated controls.
These controls may repeat elsewhere. Only the physical z copies are free. -/
abbrev BitRow := Bool → Bool → Bool

def Equal (H : BitRow) (u v : Bool) : Prop :=
  ∃ x y, H (x ^^ u) (y ^^ v) = H x y

theorem equal_zero (H : BitRow) : Equal H false false :=
  ⟨false,false,rfl⟩

theorem equal_some (H : BitRow) :
    Equal H true false ∨ Equal H false true ∨ Equal H true true := by
  have h : H false false = H true false ∨ H false false = H false true ∨
      H true false = H false true :=
    (show ∀ a b c : Bool, a = b ∨ a = c ∨ b = c by decide) _ _ _
  rcases h with h|h|h
  · exact Or.inl ⟨false,false,h.symm⟩
  · exact Or.inr (Or.inl ⟨false,false,h.symm⟩)
  · exact Or.inr (Or.inr ⟨true,false,h.symm⟩)

/-- Three rows on (x,z₊,b₊), (x,z₋,b₋), (z₊,z₋,controls). -/
def Gate (A B : F) (H : BitRow) (x p m u v : Bool) : Prop :=
  Ok A (x,u,p) ∧ Ok B (x,v,m) ∧ Equal H u v

/-- A nonzero difference in x cannot be hidden with both branch inputs unchanged. -/
def Rigid (A B : F) (H : BitRow) : Prop :=
  ∀ u v, ¬ Gate A B H true false false u v

theorem controlled (A B : F) (H : BitRow)
    (az : Essential A T) (ab : Essential A C)
    (bz : Essential B T) (bb : Essential B C) (safe : Rigid A B H) :
    (∃ u v, Gate A B H true true false u v) ∨
    (∃ u v, Gate A B H true false true u v) := by
  classical
  by_cases h : Ok A E
  · have k : ¬ Ok B E := fun k => safe false false ⟨h,k,equal_zero H⟩
    exact Or.inr ⟨false,false,h,(allows B C bb E).resolve_left k,equal_zero H⟩
  by_cases k : Ok B E
  · exact Or.inl ⟨false,false,(allows A C ab E).resolve_left h,k,equal_zero H⟩
  have a := (allows A T az E).resolve_left h
  have b := (allows B T bz E).resolve_left k
  rcases equal_some H with d|d|d
  · exact Or.inr ⟨true,false,a,(allows B C bb E).resolve_left k,d⟩
  · exact Or.inl ⟨false,true,(allows A C ab E).resolve_left h,b,d⟩
  · exact (safe true true ⟨a,b,d⟩).elim

#print axioms controlled
end Wire

namespace Wire

/-- If the forced branch varies over a family of control slices, the derivative
in the first local variable equals the forced bit. -/
theorem forced {I : Type*} (A B : F) (H : I → BitRow) (f : I → Bool)
    (az : Essential A T) (ab : Essential A C)
    (bz : Essential B T) (bb : Essential B C)
    (safe : ∀ i, Rigid A B (H i)) (surj : Function.Surjective f)
    (unique : ∀ i d u v, Gate A B (H i) true d (!d) u v → d = f i)
    (i : I) (x y : Bool) : H i (!x) y = (H i x y ^^ f i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := surj false
  obtain ⟨i₁, hi₁⟩ := surj true
  have h : ¬ Ok A E := by
    intro a
    have k : ¬ Ok B E := fun b => safe i₁ false false ⟨a,b,equal_zero _⟩
    have t := unique i₁ false false false ⟨a,(allows B C bb E).resolve_left k,equal_zero _⟩
    exact (show false ≠ true by decide) (t.trans hi₁)
  have k : ¬ Ok B E := by
    intro b
    have t := unique i₀ true false false ⟨(allows A C ab E).resolve_left h,b,equal_zero _⟩
    exact (show true ≠ false by decide) (t.trans hi₀)
  have a := (allows A T az E).resolve_left h
  have b := (allows B T bz E).resolve_left k
  have sep (r s : Bool) : H i (!r) (!s) ≠ H i r s := by
    intro eq
    exact safe i true true ⟨a,b,r,s,by simpa using eq⟩
  cases hi : f i
  · have diff : H i x (!y) ≠ H i x y := by
      intro eq
      have t := unique i true false true
        ⟨(allows A C ab E).resolve_left h,b,x,y,by simpa using eq⟩
      exact (show true ≠ false by decide) (t.trans hi)
    have w : H i (!x) y ≠ H i x (!y) := by simpa using sep x (!y)
    exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = (c ^^ false) by decide) _ _ _ w diff
  · have diff : H i (!x) y ≠ H i x y := by
      intro eq
      have t := unique i false true false
        ⟨a,(allows B C bb E).resolve_left k,x,y,by simpa using eq⟩
      exact (show false ≠ true by decide) (t.trans hi)
    exact (show ∀ a b : Bool, a ≠ b → a = (b ^^ true) by decide) _ _ diff

#print axioms forced
end Wire
