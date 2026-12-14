import Layout
import MainRow
import LongRow
import TriRow
import AggRow

/-! Exactness and difference patterns in the concrete matrix, one primary
row at a time.  None of the candidate truth tables occurs in Net.body. -/
namespace NRed.Net
variable {U O : Type} (n : Net U O)

def req (r : Pack U O) : Sig O → Prop
  | .x (.inl o) => Wire.Full (r.main o)
  | .x (.inr i) => Wire.Full (r.sw i).A
  | .b o => Agg.Full (r.agg o) (n.edge o)
  | .q e => Wire.Full (r.wire e).X
  | .a e => Wire.Full (r.wire e).Y
  | .c e => Wire.Full (r.wire e).Y'
  | .w e => Wire.Full (r.wire e).Z
  | .d e => Wire.Full (r.wire e).Z'
  | .z i => Wire.Full (r.sw i).B
  | .t i => LongFull (n.dep i) (r.sw i).H

def allow (r : Pack U O) (p : G U → Bool) (δ : Delta O) : Sig O → Prop
  | .x (.inl o) => MainHit (r.main o) (p (n.grp o)) (δ.x (.inl o)) (δ.b o)
  | .x (.inr i) => Wire.Ok (r.sw i).A (δ.x (.inr i), δ.z i, δ.q (.inr (i,true)))
  | .b o => Agg.Hit (r.agg o) (δ.b o) (fun v => δ.q (.inl (o,v)))
  | .q e => Wire.Ok (r.wire e).X (δ.q e, δ.a e, δ.w e)
  | .a e => Wire.Ok (r.wire e).Y (δ.x (n.dst e), δ.a e, δ.c e)
  | .c e => Wire.Ok (r.wire e).Y' (δ.x (n.dst e), δ.a e, δ.c e)
  | .w e => Wire.Ok (r.wire e).Z (δ.x (n.dst e), δ.w e, δ.d e)
  | .d e => Wire.Ok (r.wire e).Z' (δ.x (n.dst e), δ.w e, δ.d e)
  | .z i => Wire.Ok (r.sw i).B (δ.x (.inr i), δ.t i, δ.q (.inr (i,false)))
  | .t i => Wire.Equal ((r.sw i).H (fun u => p (.inl u)) (p (.inr (i,none)))) (δ.z i) (δ.t i)

theorem req_iff (r : Pack U O) : (∀ s, n.req r s) ↔ r.Full n := by
  constructor
  · intro h
    exact ⟨fun o => h (.x (.inl o)), fun o => h (.b o),
      fun e => ⟨h (.q e), h (.a e), h (.c e), h (.w e), h (.d e)⟩,
      fun i => ⟨h (.x (.inr i)), h (.z i), h (.t i)⟩⟩
  · rintro ⟨hm,hb,hw,hs⟩ s
    rcases s with (o|i)|o|e|e|e|e|e|i|i
    · exact hm o
    · exact (hs i).1
    · exact hb o
    · exact (hw e).1
    · exact (hw e).2.1
    · exact (hw e).2.2.2.1
    · exact (hw e).2.2.1
    · exact (hw e).2.2.2.2
    · exact (hs i).2.1
    · exact (hs i).2.2

theorem allow_iff (r : Pack U O) (p : G U → Bool) (δ : Delta O) :
    (∀ s, n.allow r p δ s) ↔ r.Cons n p δ := by
  constructor
  · intro h
    exact ⟨fun o => h (.x (.inl o)), fun o => h (.b o),
      fun e => ⟨h (.q e), h (.a e), h (.c e), h (.w e), h (.d e)⟩,
      fun i => ⟨h (.x (.inr i)), h (.z i), h (.t i)⟩⟩
  · rintro ⟨hm,hb,hw,hs⟩ s
    rcases s with (o|i)|o|e|e|e|e|e|i|i
    · exact hm o
    · exact (hs i).1
    · exact hb o
    · exact (hw e).1
    · exact (hw e).2.1
    · exact (hw e).2.2.2.1
    · exact (hw e).2.2.1
    · exact (hw e).2.2.2.2
    · exact (hs i).2.1
    · exact (hs i).2.2

theorem hit_iff (r : Pack U O) (p : G U → Bool) (δ : Delta O) :
    (∀ s, Body.Hit (n.evalRows r) p δ.bits s) ↔ r.Cons n p δ := by
  rw [← n.allow_iff]
  apply forall_congr'
  intro s
  rcases s with (o|i)|o|e|e|e|e|e|i|i
  · exact main_hit (Sig.x (.inl o)) (n.grp o) (.b o) nofun (r.main o) p δ.bits
  · exact tri_hit (Sig.x (.inr i)) (.z i) (.q (.inr (i,true))) nofun nofun nofun
      (r.sw i).A p δ.bits
  · exact agg_hit (.b o) _ (inj o) (sep o) (r.agg o) p δ.bits
  · exact tri_hit (Sig.q e) (.a e) (.w e) nofun nofun nofun (r.wire e).X p δ.bits
  · exact tri_hit (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun (r.wire e).Y p δ.bits
  · exact tri_hit (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun (r.wire e).Z p δ.bits
  · exact tri_hit (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun (r.wire e).Y' p δ.bits
  · exact tri_hit (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun (r.wire e).Z' p δ.bits
  · exact tri_hit (Sig.x (.inr i)) (.t i) (.q (.inr (i,false))) nofun nofun nofun
      (r.sw i).B p δ.bits
  · exact long_hit (Sig.z i) (.t i) nofun i (r.sw i).H p δ.bits

variable [Fintype U] [Fintype O]
theorem exact_iff (r : Pack U O) : n.body.Exact (n.evalRows r) ↔ r.Full n := by
  rw [n.all_exact, ← n.req_iff]
  apply forall_congr'
  intro s
  rcases s with (o|i)|o|e|e|e|e|e|i|i
  · exact main_exact (Sig.x (.inl o)) (n.grp o) (.b o) nofun (r.main o)
  · exact tri_exact (A:=G U) (Sig.x (O:=O) (.inr i)) (.z i) (.q (.inr (i,true)))
      nofun nofun nofun (r.sw i).A
  · exact agg_exact (A:=G U) (.b o) _ (inj o) (sep o) (n.edge o) (r.agg o)
  · exact tri_exact (A:=G U) (Sig.q e) (.a e) (.w e) nofun nofun nofun (r.wire e).X
  · exact tri_exact (A:=G U) (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun (r.wire e).Y
  · exact tri_exact (A:=G U) (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun (r.wire e).Z
  · exact tri_exact (A:=G U) (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun (r.wire e).Y'
  · exact tri_exact (A:=G U) (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun (r.wire e).Z'
  · exact tri_exact (A:=G U) (Sig.x (O:=O) (.inr i)) (.t i) (.q (.inr (i,false)))
      nofun nofun nofun (r.sw i).B
  · exact long_exact (Sig.z (O:=O) i) (.t i) nofun i (n.dep i) (r.sw i).H

end NRed.Net

