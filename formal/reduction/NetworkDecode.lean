import NetworkRows
import Gadgets

/-! Decoding direction: a nonzero state difference would give a trap,
and zero state differences force every other difference to vanish. -/
namespace NRed
variable {U O : Type} [Fintype U] {n : Net U O}

noncomputable def selected (n : Net U O) (k : O → Bool) (f : Ix → (U → Bool) → Bool) :
    Pack U O where
  main o := chosenMain (k o)
  agg o := chosenAgg (n.edge o)
  wire _ := goodWire
  sw i := goodSwitch (n.dep i) (f i)

private theorem decode {k : O → Bool} {f : Ix → (U → Bool) → Bool}
    {p : G U → Bool} {δ : Delta O}
    (hn : n.NoTrap k p (fun i => f i (fun u => p (.inl u)) ^^ p (.inr (i,none))))
    (h : (selected n k f).Cons n p δ) : δ.Zero := by
  classical
  -- First recover the state at every vertex.
  obtain ⟨hm,ha,hw,hs⟩ := h
  have clear (e : E O) (hx : δ.x (n.dst e) = false) :
      δ.q e = false ∧ δ.a e = false ∧ δ.w e = false ∧
      δ.c e = false ∧ δ.d e = false := by
    have t := hw e
    rw [hx] at t
    exact goodWire_clear t
  have next (e : E O) (hq : δ.q e = true) : δ.x (n.dst e) = true := by
    cases hx : δ.x (n.dst e)
    · have := (clear e hx).1
      rw [hq] at this
      contradiction
    · rfl
  have hx (v : V O) : δ.x v = false := by
    have notrap := hn (fun v => δ.x v = true)
    apply Bool.eq_false_iff.mpr
    apply notrap _ _ v
    · intro o ho
      have g := hm o
      rw [ho] at g
      obtain ⟨on,up⟩ := chosenMain_on g
      refine ⟨on,?_⟩
      by_contra bad
      have bot : δ.b o = false := by
        apply chosenAgg_clear (ha o)
        intro y edge
        apply Bool.eq_false_iff.mpr
        exact fun hy => bad ⟨y,edge,next (.inl (o,y)) hy⟩
      rw [bot] at up
      contradiction
    · intro i hi
      have branch := goodSwitch_state (hs i)
      rw [hi] at branch
      dsimp only
      cases hc : (f i (fun u => p (.inl u)) ^^ p (.inr (i,none)))
      · apply next (.inr (i,false))
        simpa [hc] using branch.symm
      · apply next (.inr (i,true))
        simpa [hc] using branch.symm
  -- Now recover all terminals and the internal coordinates.
  have hc (e : E O) := clear e (hx _)
  have hb (o : O) : δ.b o = false :=
    chosenAgg_clear (ha o) (fun v _ => (hc (.inl (o,v))).1)
  have hz (i : Ix) : δ.z i = false ∧ δ.t i = false := by
    have h' := hs i
    rw [hx,(hc _).1,(hc _).1] at h'
    exact goodSwitch_clear h'
  exact ⟨hx,hb,fun e => (hc e).1,fun e => (hc e).2.1,
    fun e => (hc e).2.2.1,fun e => (hc e).2.2.2.1,fun e => (hc e).2.2.2.2,
    fun i => (hz i).1,fun i => (hz i).2⟩

theorem Net.Strong.good (h : n.Strong) : ∃ r : Pack U O, r.Good n := by
  obtain ⟨k,f,hdep,ht⟩ := h
  refine ⟨selected n k f,⟨?_,?_,?_,?_⟩,fun p _ => decode (ht p)⟩
  · exact fun o => chosenMain_full (k o)
  · exact fun o => chosenAgg_full (n.edge o)
  · exact fun _ => goodWire_full
  · exact fun i => goodSwitch_full (n.dep i) (f i) (hdep i)

end NRed
