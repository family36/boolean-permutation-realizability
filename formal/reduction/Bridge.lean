import Extract
import Network
import Star

/-! The arbitrary-realization direction extracts unrestricted local functions
from the same matrix supports.  It does not assume any parity, mux or other
normal form for a primary row. -/
namespace NRed.Net
variable {U O : Type} [Fintype U] [Fintype O] (n : Net U O)

theorem fit (f : Tables (G U) (Sig O)) (he : n.body.Exact f) :
    ∃ r : Pack U O, f = n.evalRows r := by
  have h := (n.all_exact f).mp he
  choose m hm using fun o : O =>
    main_fit (Sig.x (.inl o)) (n.grp o) (.b o) nofun _ (h (.x (.inl o)))
  choose b hb using fun o : O =>
    agg_fit (Sig.b o) _ (inj o) (sep o) (n.edge o) _ (h (.b o))
  choose X hX using fun e : E O =>
    tri_fit (Sig.q e) (.a e) (.w e) nofun nofun nofun _ (h (.q e))
  choose Y hY using fun e : E O =>
    tri_fit (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun _ (h (.a e))
  choose Y' hY' using fun e : E O =>
    tri_fit (Sig.x (n.dst e)) (.a e) (.c e) nofun nofun nofun _ (h (.c e))
  choose Z hZ using fun e : E O =>
    tri_fit (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun _ (h (.w e))
  choose Z' hZ' using fun e : E O =>
    tri_fit (Sig.x (n.dst e)) (.w e) (.d e) nofun nofun nofun _ (h (.d e))
  choose A hA using fun i : Ix =>
    tri_fit (Sig.x (O:=O) (.inr i)) (.z i) (.q (.inr (i,true))) nofun nofun nofun _
      (h (.x (.inr i)))
  choose B hB using fun i : Ix =>
    tri_fit (Sig.x (O:=O) (.inr i)) (.t i) (.q (.inr (i,false))) nofun nofun nofun _
      (h (.z i))
  choose H hH using fun i : Ix =>
    long_fit (Sig.z (O:=O) i) (.t i) nofun i (n.dep i) _ (h (.t i))
  refine ⟨⟨m, b, fun e => ⟨X e, Y e, Y' e, Z e, Z' e⟩, fun i => ⟨A i, B i, H i⟩⟩, ?_⟩
  funext s
  rcases s with (o|i)|o|e|e|e|e|e|i|i
  · exact hm o
  · exact hA i
  · exact hb o
  · exact hX e
  · exact hY e
  · exact hZ e
  · exact hY' e
  · exact hZ' e
  · exact hB i
  · exact hH i

theorem possible_iff : n.body.Possible ↔ ∃ r : Pack U O, r.Good n := by
  constructor
  · rintro ⟨f, he, hs⟩
    obtain ⟨r, rfl⟩ := n.fit f he
    refine ⟨r, (n.exact_iff r).mp he, ?_⟩
    intro p d hd
    exact (Delta.allZero d).mpr (hs p d.bits ((n.hit_iff r p d).mpr hd))
  · rintro ⟨r, hf, h⟩
    refine ⟨n.evalRows r, (n.exact_iff r).mpr hf, ?_⟩
    intro p d hd
    have hit := (n.hit_iff r p (Delta.read d)).mp (by rw [Delta.bits_read]; exact hd)
    have zero := (Delta.allZero (Delta.read d)).mp (h p (Delta.read d) hit)
    rw [Delta.bits_read] at zero
    exact zero

theorem realize (h : n.Strong) : MatrixReal n.body.star :=
  n.body.star_iff.mpr (n.possible_iff.mpr h.good)

theorem sound (h : MatrixReal n.body.star) : n.Solves :=
  of_good (n.possible_iff.mp (n.body.star_iff.mp h))

end NRed.Net
#print axioms NRed.Net.fit
#print axioms NRed.Net.possible_iff
#print axioms NRed.Net.realize
#print axioms NRed.Net.sound

