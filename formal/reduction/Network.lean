import NetworkDecode
import NetworkGlue

/-! Extracting a strategy from arbitrary tables. We only use the weak
dependence-respecting strategy for soundness; the decoding direction
uses the stronger XOR strategy so that both branches really occur. -/
namespace NRed
variable {U O : Type} {n : Net U O} {r : Pack U O}

/-- A trap gives a collision without assuming any canonical form for the
tables. Its vertices change state, each passing just one successor. -/
theorem Pack.Good.solves (h : r.Good n) : n.Solves := by
  classical
  have colors (o : O) : ∃ p, MainHit (r.main o) p true true :=
    MainHit.color (h.1.1 o) (h.main_rigid o)
  choose k hk using colors
  refine ⟨k,fun i => (r.sw i).pick,?_,?_⟩
  · intro i u v huv s
    exact (r.sw i).pick_congr (h.1.2.2.2 i) huv s
  intro p W ho hi v hv
  let x : V O → Bool := fun j => decide (W j)
  have dead : x v = false := by
    apply h.glue p x _ _ v
    · intro o
      by_cases hw : W (.inl o)
      · obtain ⟨on,u,adj,hu⟩ := ho o hw
        refine ⟨true,spike u,?_,Agg.pass (h.1.2.1 o) (h.agg_rigid o) adj,?_⟩
        · simpa [x,hw,on] using hk o
        · intro t ht
          have he : t = u := of_decide_eq_true ht
          subst t; simp [x,hu]
      · refine ⟨false,fun _ => false,?_,Agg.zero _,by simp⟩
        simpa [x,hw] using MainHit.zero (r.main o) (p (n.grp o))
    · intro i
      let u := fun a => p (.inl a)
      let s := p (.inr (i,none))
      by_cases hw : W (.inr i)
      · have edge : W (.inl (n.target i ((r.sw i).pick u s))) := hi i hw
        obtain ⟨z,t,go⟩ := (r.sw i).transmission (h.1.2.2.2 i) u s (h.switch_rigid i p)
        refine ⟨(r.sw i).pick u s,!((r.sw i).pick u s),z,t,?_,?_,?_⟩
        · simpa [x,hw] using go
        · intro hp
          rw [hp] at edge
          exact decide_eq_true edge
        · intro hm
          have hp : (r.sw i).pick u s = false := by simpa using hm
          rw [hp] at edge
          exact decide_eq_true edge
      · refine ⟨false,false,false,false,?_,by simp,by simp⟩
        simpa [x,hw] using (r.sw i).zero u s
  simp [x,hv] at dead

theorem Pack.solves (h : r.Good n) : n.Solves := h.solves

theorem Net.of_good (h : ∃ r : Pack U O, r.Good n) : n.Solves := by
  obtain ⟨r,hr⟩ := h
  exact hr.solves

#print axioms Net.Strong.good
#print axioms Pack.Good.solves
#print axioms Net.of_good

end NRed
