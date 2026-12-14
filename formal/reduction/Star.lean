import StarBalance

/-!
# Star copies for exact Boolean dependencies

One control row per shared bit, one primary row per signal, and one two-bit
row per ordered pair (primary row, signal). Even unused ports are allocated.
The central signals are never read directly by primary rows. In particular,
origins on different rows are independent; the binary rows constrain only
differences of two full inputs. The star is for the unrestricted problem.
-/
namespace NRed

abbrev StarIx (A S : Type) := A ⊕ S ⊕ (S × S)

namespace Body
variable {A S : Type}

/-- A square matrix of order |A| + |S| + |S|², specified without any truth tables. -/
def star (b : Body A S) : StarIx A S → StarIx A S → Prop
  | .inl a, k => k = .inl a
  | .inr (.inl i), .inl a => b.ctl i a
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl i), .inr (.inr (l,j)) => l = i ∧ b.sig i j
  | .inr (.inr (i,j)), k => k = .inr (.inl j) ∨ k = .inr (.inr (i,j))

private def pack (p : A → Bool) (c : S → Bool) (X : S → S → Bool) :
    StarIx A S → Bool :=
  Sum.elim p (Sum.elim c (fun u => X u.1 u.2))

private def control (x : StarIx A S → Bool) (a : A) := x (.inl a)

private def port (x : StarIx A S → Bool) (i j : S) := x (.inr (.inr (i,j)))

variable {F : (StarIx A S → Bool) → StarIx A S → Bool} {t : Tables A S}

private def Reads (F : (StarIx A S → Bool) → StarIx A S → Bool) (t : Tables A S) :=
  ∀ x i, F x (.inr (.inl i)) = t i (control x) (port x i)

private theorem primary_control (h : Reads F t) (i : S) (a : A) :
    Uses (fun x => F x (.inr (.inl i))) (.inl a) ↔ ∃ z, Uses (fun p => t i p z) a := by
  constructor
  · rintro ⟨x,y,he,hn⟩
    have hp : port x i = port y i := by
      funext j
      exact he (.inr (.inr (i,j))) (by simp)
    refine ⟨port x i, control x, control y, ?_, ?_⟩
    · intro k hk
      exact he (.inl k) (by simp [hk])
    · intro eq
      apply hn
      change F x (.inr (.inl i)) = F y (.inr (.inl i))
      rw [h x i,h y i,← hp]
      exact eq
  · rintro ⟨z,p,q,he,hn⟩
    let v := fun d : A → Bool => pack d (fun _ => false) (fun _ => z)
    refine ⟨v p,v q,?_,?_⟩
    · intro k hk
      cases k with
      | inl u => exact he u (fun e => hk (congrArg Sum.inl e))
      | inr _ => rfl
    · intro eq
      exact hn ((h (v p) i).symm.trans (eq.trans (h (v q) i)))

private theorem primary_port (h : Reads F t) (i l j : S) :
    Uses (fun x => F x (.inr (.inl i))) (.inr (.inr (l,j))) ↔
      l = i ∧ ∃ p, Uses (t i p) j := by
  classical
  constructor
  · rintro ⟨x,y,he,hn⟩
    have hp : control x = control y := by
      funext a
      exact he (.inl a) (by simp)
    have hn' : t i (control x) (port x i) ≠ t i (control x) (port y i) := by
      intro eq
      apply hn
      change F x (.inr (.inl i)) = F y (.inr (.inl i))
      rw [h x i,h y i,← hp,eq]
    have hl : l = i := by
      by_contra hli
      apply hn'
      apply congrArg (t i (control x))
      funext k
      exact he (.inr (.inr (i,k))) (by simp [Ne.symm hli])
    subst l
    refine ⟨rfl,control x,port x i,port y i,?_,hn'⟩
    intro k hk
    exact he (.inr (.inr (i,k))) (by simp [hk])
  · rintro ⟨rfl,p,x,y,he,hn⟩
    let X := fun _ : S => x
    let Y := Function.update X l y
    let v := fun z : S → S → Bool => pack p (fun _ => false) z
    refine ⟨v X,v Y,?_,?_⟩
    · intro k hk
      rcases k with a|u|⟨r,w⟩
      · rfl
      · rfl
      · change X r w = Y r w
        by_cases hr : r = l
        · subst r
          rw [show Y l = y from Function.update_self _ _ _]
          exact he w (fun hw => hk (by rw [hw]))
        · rw [show Y r = X r from Function.update_of_ne hr _ _]
    · intro eq
      have hh : t l p x = t l p (Y l) :=
        (h (v X) l).symm.trans (eq.trans (h (v Y) l))
      rw [show Y l = y from Function.update_self _ _ _] at hh
      exact hn hh

private theorem primary_rows (b : Body A S) (h : Reads F t) :
    (∀ i k, Uses (fun x => F x (.inr (.inl i))) k ↔
      b.star (.inr (.inl i)) k) ↔ b.Exact t := by
  constructor
  · intro hh
    constructor
    · intro i a
      exact (primary_control h i a).symm.trans (hh i (.inl a))
    · intro i j
      have e := (primary_port h i i j).symm.trans (hh i (.inr (.inr (i,j))))
      simpa only [star, true_and, eq_self] using e
  · rintro ⟨hc,hs⟩ i k
    rcases k with a|j|⟨l,j⟩
    · exact (primary_control h i a).trans (hc i a)
    · rw [star, iff_false]
      rintro ⟨x,y,he,hn⟩
      apply hn
      have hp : control x = control y := funext fun a => he (.inl a) (by simp)
      have hx : port x i = port y i := funext fun k => he (.inr (.inr (i,k))) (by simp)
      exact (h x i).trans (by rw [hp,hx]; exact (h y i).symm)
    · exact (primary_port h i l j).trans (and_congr_right fun _ => hs i j)


private theorem unary_row {P : Type} (c k : P) :
    Uses (fun x : P → Bool => x c) k ↔ k = c := by
  classical
  constructor
  · rintro ⟨x,y,he,hn⟩
    by_contra ne
    exact hn (he c (Ne.symm ne))
  · intro eq
    subst k
    refine ⟨fun _ => false,fun u => decide (u = c),?_,?_⟩
    · intro u hu; simp [hu]
    · simp

private theorem binary_row {P : Type} (c e k : P) (hc : c ≠ e) :
    Uses (fun x : P → Bool => x c ^^ x e) k ↔ k = c ∨ k = e := by
  classical
  constructor
  · rintro ⟨x,y,he,hn⟩
    by_contra ne
    have h₁ := he c (fun h => ne (.inl h.symm))
    have h₂ := he e (fun h => ne (.inr h.symm))
    exact hn (congrArg₂ Bool.xor h₁ h₂)
  · intro eq
    refine ⟨fun _ => false,fun u => decide (u = k),?_,?_⟩
    · intro u hu; simp [hu]
    · rcases eq with h|h
      · subst k; simp [Ne.symm hc]
      · subst k; simp [hc]

/-- Encode the controls directly, the primary outputs by the local tables,
and all other rows by the differences between the centre and each port. -/
private def liftTables (t : Tables A S) (x : StarIx A S → Bool) : StarIx A S → Bool :=
  pack (control x) (fun i => t i (control x) (port x i))
    (fun i j => x (.inr (.inl j)) ^^ port x i j)

private theorem lift_injective (hs : Safe t) : Function.Injective (liftTables t) := by
  intro x y he
  have hp : control x = control y := funext fun a => congrFun he (.inl a)
  let d : S → Bool := fun j => x (.inr (.inl j)) ^^ y (.inr (.inl j))
  have delta (i j : S) : (port x i j ^^ d j) = port y i j :=
    (show ∀ a b c e : Bool, (a ^^ c) = (b ^^ e) → (c ^^ (a ^^ b)) = e by decide)
      (x (.inr (.inl j))) (y (.inr (.inl j))) (port x i j) (port y i j)
      (congrFun he (.inr (.inr (i,j))))
  have dz : ∀ j, d j = false := by
    apply hs (control y) d
    intro i
    have he' : t i (control x) (port x i) = t i (control y) (port y i) :=
      congrFun he (.inr (.inl i))
    rw [hp] at he'
    refine ⟨port x i, ?_⟩
    rw [show (fun j => port x i j ^^ d j) = port y i from funext (delta i)]
    exact he'.symm
  funext k
  rcases k with a|j|⟨i,j⟩
  · exact congrFun hp a
  · exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ (dz j)
  · have h := delta i j
    rw [dz j, Bool.xor_false] at h
    exact h

private theorem realize [Fintype A] [Fintype S] (b : Body A S)
    (h : b.Possible) : MatrixReal b.star := by
  classical
  obtain ⟨t,hex,hs⟩ := h
  have hi := lift_injective hs
  refine ⟨liftTables t, ⟨hi,Finite.surjective_of_injective hi⟩,?_⟩
  intro r k
  rcases r with a|i|⟨i,j⟩
  · exact unary_row (.inl a) k
  · have ht : Reads (liftTables t) t := fun _ _ => rfl
    exact (primary_rows b ht).mpr hex i k
  · exact binary_row (.inr (.inl j)) (.inr (.inr (i,j))) k (by simp)

/-- Extract tables from an arbitrary realization. Exactness gives locality.
For a supposed local collision, pack all its independently chosen origins
in one input, shifting the ports and their centres by the same differences. -/
private theorem extract [Fintype A] [Fintype S] (b : Body A S)
    (h : MatrixReal b.star) : b.Possible := by
  classical
  obtain ⟨F,hf,hdep⟩ := h
  let t : Tables A S := fun i p z =>
    F (pack p (fun _ => false) (fun _ => z)) (.inr (.inl i))
  have reads : Reads F t := by
    intro x i
    apply uses_congr (fun z => F z (.inr (.inl i)))
    intro k hk
    have he := (hdep (.inr (.inl i)) k).mp hk
    rcases k with a|j|⟨l,j⟩
    · rfl
    · exact False.elim he
    · have hl : l = i := he.1
      subst l; rfl
  refine ⟨t,(primary_rows b reads).mp (fun i => hdep (.inr (.inl i))),?_⟩
  intro p d hall j
  have hits : ∀ i, ∃ z, t i p (fun k => z k ^^ d k) = t i p z := hall
  choose X hX using hits
  let x := pack p (fun _ => false) X
  let y := pack p d (fun i k => X i k ^^ d k)
  have he : F x = F y := by
    funext r
    rcases r with a|i|⟨i,k⟩
    · apply uses_congr (fun z => F z (.inl a))
      intro u hu
      have ha : u = .inl a := (hdep (.inl a) u).mp hu
      subst u; rfl
    · exact (reads x i).trans ((hX i).symm.trans (reads y i).symm)
    · apply short_diagonal hf.1 (c := .inr (.inl k)) (e := .inr (.inr (i,k)))
        (by simp) (hdep (.inr (.inr (i,k)))) x y
      change (false ^^ d k) = (X i k ^^ (X i k ^^ d k))
      exact (show ∀ a b : Bool, (false ^^ b) = (a ^^ (a ^^ b)) by decide) _ _
  exact congrFun (hf.1 he).symm (.inr (.inl j))

/-- No table is prescribed in the matrix instance. No extra condition
on the row supports or on the allocated but unused ports is required. -/
theorem star_iff (b : Body A S) [Fintype A] [Fintype S] :
    MatrixReal b.star ↔ b.Possible :=
  ⟨extract b, realize b⟩

end Body
end NRed

#print axioms NRed.Body.star_iff
