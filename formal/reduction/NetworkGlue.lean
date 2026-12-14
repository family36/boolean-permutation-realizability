import NetworkRows
import Gadgets
import Mathlib.Tactic.Choose

/-! Gluing arbitrary local hits. Realizability makes the wires safe,
so a successor whose state changes can feed either terminal difference
while one whose state is fixed always permits a cut. -/
namespace NRed.Pack.Good
variable {U O : Type} {r : Pack U O} {n : Net U O}

/-- A purely private collision at a wire cannot be hidden elsewhere. -/
theorem wire_safe (h : r.Good n) (e : E O) : (r.wire e).Safe := by
  classical
  intro a b c d hs
  let only := fun (u : Bool) (j : E O) => if j = e then u else false
  let δ : Delta O := ⟨fun _ => false,fun _ => false,fun _ => false,
    only a,only b,only c,only d,fun _ => false,fun _ => false⟩
  have hδ : r.Cons n (fun _ => false) δ := by
    refine ⟨fun _ => MainHit.zero _ _,fun _ => Agg.zero _,?_,fun i => (r.sw i).zero _ _⟩
    intro j
    by_cases hj : j = e
    · subst j; simpa [δ,only] using hs
    · simpa [δ,only,hj] using (r.wire j).zero
  obtain ⟨_,_,_,ha,hb,hc,hd,_,_⟩ := h.2 _ δ hδ
  exact ⟨by simpa [δ,only] using ha e, by simpa [δ,only] using hb e,
    by simpa [δ,only] using hc e, by simpa [δ,only] using hd e⟩

/-- Any candidate support of nonzero state differences is empty if it
can be completed independently at every ordinary vertex and switch.
The existential witnesses here refer only to output *differences*. -/
theorem glue (h : r.Good n) (p : G U → Bool) (x : V O → Bool)
    (ho : ∀ o, ∃ b q,
      MainHit (r.main o) (p (n.grp o)) (x (.inl o)) b ∧
      Agg.Hit (r.agg o) b q ∧ (∀ v, q v = true → x v = true))
    (hi : ∀ i, ∃ l m z t,
      (r.sw i).Hit (fun u => p (.inl u)) (p (.inr (i,none))) (x (.inr i)) l m z t ∧
      (l = true → x (.inl (n.target i true)) = true) ∧
      (m = true → x (.inl (n.target i false)) = true)) :
    ∀ v, x v = false := by
  classical
  choose b u hu using ho
  choose l m z t hv using hi
  let q : E O → Bool
    | .inl (o,v) => u o v
    | .inr (i,true) => l i
    | .inr (i,false) => m i
  have link (e : E O) : q e = true → x (n.dst e) = true := by
    rcases e with ⟨o,v⟩ | ⟨i,j⟩
    · exact (hu o).2.2 v
    · cases j
      · exact (hv i).2.2
      · exact (hv i).2.1
  have hits (e : E O) : ∃ a w c d, (r.wire e).Hit (q e) (x (n.dst e)) a w c d := by
    cases hx : x (n.dst e)
    · have hq : q e = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        exact Bool.false_ne_true (hx.symm.trans (link e he))
      rw [hq]
      exact ⟨false,false,false,false,(r.wire e).zero⟩
    · exact (r.wire e).transmission (h.1.2.2.1 e) (wire_safe h e) (q e)
  choose a w c d hw using hits
  let δ : Delta O := ⟨x,b,q,a,w,c,d,z,t⟩
  exact (h.2 p δ ⟨fun o => (hu o).1,fun o => (hu o).2.1,hw,fun i => (hv i).1⟩).1

/-- Cut all incoming wires. A vertex must then separate its own state
when all its terminals are fixed. -/
theorem main_rigid (h : r.Good n) (o : O) (p : Bool) :
    ¬ MainHit (r.main o) p true false := by
  classical
  intro hm
  let x : V O → Bool := spike (.inl o)
  have dead : x (.inl o) = false := by
    apply glue h (fun _ => p) x _ _ (.inl o)
    · intro j
      refine ⟨false,fun _ => false,?_,Agg.zero _,by simp⟩
      by_cases hj : j = o
      · subst j; simpa [x,spike] using hm
      · simpa [x,spike,hj] using MainHit.zero (r.main j) p
    · intro i
      refine ⟨false,false,false,false,?_,by simp,by simp⟩
      simpa [x,spike] using (r.sw i).zero (fun _ => p) p
  simp [x,spike] at dead

theorem switch_rigid (h : r.Good n) (i : Ix) (p : G U → Bool) :
    (r.sw i).Rigid (fun u => p (.inl u)) (p (.inr (i,none))) := by
  classical
  intro a c hm
  let x : V O → Bool := spike (.inr i)
  have dead : x (.inr i) = false := by
    apply glue h p x _ _ (.inr i)
    · intro o
      refine ⟨false,fun _ => false,?_,Agg.zero _,by simp⟩
      simpa [x,spike] using MainHit.zero (r.main o) (p (n.grp o))
    · intro j
      by_cases hj : j = i
      · subst j
        refine ⟨false,false,a,c,?_,by simp,by simp⟩
        simpa [x,spike] using hm
      · refine ⟨false,false,false,false,?_,by simp,by simp⟩
        simpa [x,spike,hj] using
          (r.sw j).zero (fun u => p (.inl u)) (p (.inr (j,none)))
  simp [x,spike] at dead

/-- If an aggregate could change its own bit on fixed terminals, pass
that difference to the main row using its chosen active control. -/
theorem agg_rigid (h : r.Good n) (o : O) :
    ¬ Agg.Hit (r.agg o) true (fun _ => false) := by
  classical
  obtain ⟨p,hp⟩ := MainHit.color (h.1.1 o) (main_rigid h o)
  intro ha
  let x : V O → Bool := spike (.inl o)
  have dead : x (.inl o) = false := by
    apply glue h (fun _ => p) x _ _ (.inl o)
    · intro j
      by_cases hj : j = o
      · subst j
        refine ⟨true,fun _ => false,?_,ha,by simp⟩
        simpa [x,spike] using hp
      · refine ⟨false,fun _ => false,?_,Agg.zero _,by simp⟩
        simpa [x,spike,hj] using MainHit.zero (r.main j) p
    · intro i
      refine ⟨false,false,false,false,?_,by simp,by simp⟩
      simpa [x,spike] using (r.sw i).zero (fun _ => p) p
  simp [x,spike] at dead

end NRed.Pack.Good
