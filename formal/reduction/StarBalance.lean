import Locality

/-!
A balanced Boolean row with two essential inputs is constant on the diagonals.
No counting library is needed: one constant half-cube would force the row to
depend on the slicing coordinate alone, by an injection of a finite cube into itself.
-/
namespace NRed

variable {P : Type} [Fintype P] {F : (P → Bool) → P → Bool} {r c e : P}

private theorem one_slice (hi : Function.Injective F) {u v : Bool}
    (hs : ∀ z, z c = u → F z r = v) (x y : P → Bool) (h : x c = y c) :
    F x r = F y r := by
  classical
  let cut (z : P → Bool) := Function.update z c u
  let g (z : P → Bool) := Function.update (F (cut z)) r (z c)
  have hc (z : P → Bool) : cut z c = u := Function.update_self _ _ _
  have hg (z : P → Bool) : g z r = z c := Function.update_self _ _ _
  have hk (z : P → Bool) (k : P) (hk : k ≠ r) : g z k = F (cut z) k :=
    Function.update_of_ne hk _ _
  have ginj : Function.Injective g := by
    intro a b eq
    have hab : cut a = cut b := by
      apply hi
      funext k
      by_cases kr : k = r
      · subst k
        exact (hs _ (hc a)).trans (hs _ (hc b)).symm
      · exact (hk a k kr).symm.trans ((congrFun eq k).trans (hk b k kr))
    funext k
    by_cases kc : k = c
    · subst k
      exact (hg a).symm.trans ((congrFun eq r).trans (hg b))
    · simpa only [cut, Function.update_of_ne kc] using congrFun hab k
  have rev (z : P → Bool) (hz : F z r = v) : z c = u := by
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective ginj (F z)
    have hcut : cut w = z := by
      apply hi
      funext k
      by_cases kr : k = r
      · subst k
        exact (hs _ (hc w)).trans hz.symm
      · exact (hk w k kr).symm.trans (congrFun hw k)
    exact (congrFun hcut.symm c).trans (hc w)
  by_cases hx : x c = u
  · exact (hs _ hx).trans (hs _ (h.symm.trans hx)).symm
  · exact (show ∀ i j k : Bool, i ≠ k → j ≠ k → i = j by decide) _ _ _
      (fun eq => hx (rev x eq)) (fun eq => hx (h.trans (rev y eq)))

private theorem other_matters (hi : Function.Injective F) (hne : c ≠ e)
    (he : Uses (fun x => F x r) e)
    (hlocal : ∀ x y, x c = y c → x e = y e → F x r = F y r)
    (x y : P → Bool) (h : x c = y c) (hd : x e ≠ y e) : F x r ≠ F y r := by
  intro eq
  have slice (z : P → Bool) (hz : z c = x c) : F z r = F x r := by
    by_cases hz' : z e = x e
    · exact hlocal z x hz hz'
    · have hy : z e = y e :=
        (show ∀ a b d : Bool, a ≠ b → b ≠ d → a = d by decide) _ _ _ hz' hd
      exact (hlocal z y (hz.trans h) hy).trans eq.symm
  obtain ⟨a,b,hab,hfalse⟩ := he
  exact hfalse (one_slice hi slice a b (hab c hne))

/-- For an injective finite cube endomorphism, equal differences on both
inputs of an exact binary row preserve its output, at arbitrary origins. -/
theorem short_diagonal (hi : Function.Injective F) (hne : c ≠ e)
    (hex : ∀ k, Uses (fun x => F x r) k ↔ (k = c ∨ k = e))
    (x y : P → Bool) (hd : (x c ^^ y c) = (x e ^^ y e)) : F x r = F y r := by
  classical
  have loc (z w : P → Bool) (h : z c = w c) (h' : z e = w e) : F z r = F w r := by
    apply uses_congr (fun x => F x r)
    intro k hk
    rcases (hex k).mp hk with eq|eq
    · subst k; exact h
    · subst k; exact h'
  by_cases hc : x c = y c
  · apply loc x y hc
    exact (show ∀ a b d t : Bool, (a ^^ b) = (d ^^ t) → a = b → d = t by decide)
      _ _ _ _ hd hc
  · have he : x e ≠ y e :=
      (show ∀ a b d t : Bool, (a ^^ b) = (d ^^ t) → a ≠ b → d ≠ t by decide)
        _ _ _ _ hd hc
    let z := Function.update x e (y e)
    have hzc : z c = x c := Function.update_of_ne hne _ _
    have hze : z e = y e := Function.update_self _ _ _
    have hx : F x r ≠ F z r := other_matters hi hne ((hex e).mpr (.inr rfl))
      loc x z hzc.symm (fun h => he (h.trans hze))
    have hy : F y r ≠ F z r := other_matters hi hne.symm ((hex c).mpr (.inl rfl))
      (fun a b u v => loc a b v u) y z hze.symm (fun h => hc (h.trans hzc).symm)
    exact (show ∀ a b d : Bool, a ≠ d → b ≠ d → a = b by decide) _ _ _ hx hy

end NRed
