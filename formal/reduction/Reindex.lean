import Base

/-! Reindex the physical coordinates and use the usual flip-one-bit
    definition of exact dependence.  Both directions preserve bijectivity. -/

namespace NRed

variable {P Q : Type} {k : Nat}

/-- The ordinary square Boolean matrix problem, including order zero. -/
def BinaryReal {k : Nat} (a : Fin k → Fin k → Bool) : Prop :=
  ∃ F : (Fin k → Bool) → Fin k → Bool, Function.Bijective F ∧
    ∀ i j, (∃ x : Fin k → Bool, F x i ≠ F (Function.update x j (!x j)) i) ↔
      a i j = true

/-- Read a physical relation as entries in a square Boolean table. -/
noncomputable def toBinary (e : P ≃ Fin k) (M : P → P → Prop) :
    Fin k → Fin k → Bool := by
  classical
  exact fun i j => decide (M (e.symm i) (e.symm j))

theorem toBinary_spec (e : P ≃ Fin k) (M : P → P → Prop) (i j : Fin k) :
    toBinary e M i j = true ↔ M (e.symm i) (e.symm j) := by
  simp [toBinary]

/-- Use the supplied decision procedure instead of classical decidability. -/
def toBinaryDec (e : P ≃ Fin k) (M : P → P → Prop) [DecidableRel M] :
    Fin k → Fin k → Bool :=
  fun i j => decide (M (e.symm i) (e.symm j))

theorem toBinaryDec_eq (e : P ≃ Fin k) (M : P → P → Prop) [DecidableRel M] :
    toBinaryDec e M = toBinary e M := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [toBinaryDec, toBinary_spec]

theorem uses_iff_flip [DecidableEq P] (f : (P → Bool) → Bool) (j : P) :
    Uses f j ↔ ∃ x, f x ≠ f (Function.update x j (!x j)) := by
  constructor
  · rintro ⟨x, y, same, ne⟩
    have diff : x j ≠ y j := by
      intro eq
      apply ne
      apply congrArg f
      funext i
      by_cases hi : i = j
      · exact hi.symm ▸ eq
      · exact same i hi
    have flip : (!x j) = y j :=
      (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ diff
    have hup : Function.update x j (!x j) = y := by
      funext i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self, flip]
      · rw [Function.update_of_ne hi, same i hi]
    exact ⟨x, by rw [hup]; exact ne⟩
  · rintro ⟨x, ne⟩
    exact ⟨x, Function.update x j (!x j),
      fun i hi => (Function.update_of_ne hi _ _).symm, ne⟩

private def word (e : P ≃ Q) : (P → Bool) ≃ (Q → Bool) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

private theorem uses_word (e : P ≃ Q) (f : (P → Bool) → Bool) (j : Q) :
    Uses (fun x => f ((word e).symm x)) j ↔ Uses f (e.symm j) := by
  constructor
  · rintro ⟨x, y, same, ne⟩
    refine ⟨(word e).symm x, (word e).symm y, ?_, ne⟩
    intro i hi
    apply same (e i)
    intro eq
    exact hi (by rw [← eq, e.symm_apply_apply])
  · rintro ⟨x, y, same, ne⟩
    refine ⟨word e x, word e y, ?_, ?_⟩
    · intro i hi
      exact same (e.symm i) (fun eq => hi (e.symm.injective eq))
    · simpa only [Equiv.symm_apply_apply] using ne

private theorem matrix_transport (e : P ≃ Q) (M : P → P → Prop) :
    MatrixReal M → MatrixReal (fun i j => M (e.symm i) (e.symm j)) := by
  rintro ⟨F, bij, spec⟩
  refine ⟨fun x => word e (F ((word e).symm x)), ?_, ?_⟩
  · exact (word e).bijective.comp (bij.comp (word e).symm.bijective)
  · intro i j
    exact (uses_word e (fun x => F x (e.symm i)) j).trans (spec _ _)

theorem matrix_equiv (e : P ≃ Fin k) (M : P → P → Prop) :
    MatrixReal M ↔ BinaryReal (toBinary e M) := by
  constructor
  · intro h
    obtain ⟨F, bij, spec⟩ := matrix_transport e M h
    refine ⟨F, bij, fun i j => ?_⟩
    exact (uses_iff_flip (fun x => F x i) j).symm.trans
      ((spec i j).trans (toBinary_spec e M i j).symm)
  · rintro ⟨F, bij, spec⟩
    have h : MatrixReal (fun i j => M (e.symm i) (e.symm j)) := by
      refine ⟨F, bij, fun i j => ?_⟩
      exact (uses_iff_flip (fun x => F x i) j).trans
        ((spec i j).trans (toBinary_spec e M i j))
    simpa only [Equiv.symm_symm, e.symm_apply_apply] using matrix_transport e.symm _ h

theorem matrix_equiv_dec (e : P ≃ Fin k) (M : P → P → Prop) [DecidableRel M] :
    MatrixReal M ↔ BinaryReal (toBinaryDec e M) := by
  rw [toBinaryDec_eq]
  exact matrix_equiv e M

end NRed

