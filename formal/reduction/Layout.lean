import Rows
/-! Concrete signals, local pin lists, and the assignment of primary output rows.
Every potential arc is allocated; the accumulator ignores nonexistent edges. -/
namespace NRed

inductive Sig (O : Type) where
  | x : V O → Sig O
  | b : O → Sig O
  | q : E O → Sig O
  | a : E O → Sig O
  | w : E O → Sig O
  | c : E O → Sig O
  | d : E O → Sig O
  | z : Ix → Sig O
  | t : Ix → Sig O

namespace Sig
variable {O : Type}
abbrev Code (O : Type) := V O ⊕ O ⊕ E O ⊕ E O ⊕ E O ⊕ E O ⊕ E O ⊕ Ix ⊕ Ix
def encode : Sig O → Code O
  | .x v => .inl v
  | .b v => .inr (.inl v)
  | .q v => .inr (.inr (.inl v))
  | .a v => .inr (.inr (.inr (.inl v)))
  | .w v => .inr (.inr (.inr (.inr (.inl v))))
  | .c v => .inr (.inr (.inr (.inr (.inr (.inl v)))))
  | .d v => .inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))
  | .z v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))
  | .t v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v))))))))
def decode : Code O → Sig O
  | .inl v => .x v
  | .inr (.inl v) => .b v
  | .inr (.inr (.inl v)) => .q v
  | .inr (.inr (.inr (.inl v))) => .a v
  | .inr (.inr (.inr (.inr (.inl v)))) => .w v
  | .inr (.inr (.inr (.inr (.inr (.inl v))))) => .c v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))) => .d v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))) => .z v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v)))))))) => .t v
def equivCode : Sig O ≃ Code O where
  toFun := encode
  invFun := decode
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (v|v|v|v|v|v|v|v|v) <;> rfl

instance [Fintype O] : Fintype (Sig O) := Fintype.ofEquiv (Code O) equivCode.symm

theorem card (O : Type) [Fintype O] :
    Fintype.card (Sig O) =
      Fintype.card (V O) + (Fintype.card O + (5 * Fintype.card (E O) + 6)) := by
  rw [Fintype.card_congr equivCode]
  simp only [Code, Fintype.card_sum]
  simp [Ix]
  omega
end Sig

namespace Net
variable {U O : Type}
def row (n : Net U O) : Sig O → Row (G U) (Sig O)
  | .x (.inl o) => mainRow (.x (.inl o)) (n.grp o) (.b o)
  | .x (.inr i) => triRow (.x (.inr i)) (.z i) (.q (.inr (i,true)))
  | .b o => aggRow (.b o) (fun v => .q (.inl (o,v))) (n.edge o)
  | .q e => triRow (.q e) (.a e) (.w e)
  | .a e => triRow (.x (n.dst e)) (.a e) (.c e)
  | .c e => triRow (.x (n.dst e)) (.a e) (.c e)
  | .w e => triRow (.x (n.dst e)) (.w e) (.d e)
  | .d e => triRow (.x (n.dst e)) (.w e) (.d e)
  | .z i => triRow (.x (.inr i)) (.t i) (.q (.inr (i,false)))
  | .t i => longRow (.z i) (.t i) i (n.dep i)

def body (n : Net U O) : Body (G U) (Sig O) :=
  ⟨fun s => (n.row s).ctl, fun s => (n.row s).sig⟩

theorem all_exact (n : Net U O) (f : Tables (G U) (Sig O)) :
    n.body.Exact f ↔ ∀ s, (n.row s).Exact (f s) :=
  ⟨fun h s => ⟨h.1 s, h.2 s⟩, fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩⟩

theorem inj (o : O) :
    Function.Injective (fun v : V O => Sig.q (.inl (o,v))) := by
  intro v w he
  simpa using he

theorem sep (o : O) :
    ∀ v : V O, Sig.b o ≠ Sig.q (.inl (o,v)) := by
  intro _; exact nofun

def evalRows (n : Net U O) (r : Pack U O) : Tables (G U) (Sig O)
  | .x (.inl o) => mainEval (.x (.inl o)) (n.grp o) (.b o) (r.main o)
  | .x (.inr i) => triEval (.x (.inr i)) (.z i) (.q (.inr (i,true))) (r.sw i).A
  | .b o => aggEval (.b o) (fun v => .q (.inl (o,v))) (r.agg o)
  | .q e => triEval (.q e) (.a e) (.w e) (r.wire e).X
  | .a e => triEval (.x (n.dst e)) (.a e) (.c e) (r.wire e).Y
  | .c e => triEval (.x (n.dst e)) (.a e) (.c e) (r.wire e).Y'
  | .w e => triEval (.x (n.dst e)) (.w e) (.d e) (r.wire e).Z
  | .d e => triEval (.x (n.dst e)) (.w e) (.d e) (r.wire e).Z'
  | .z i => triEval (.x (.inr i)) (.t i) (.q (.inr (i,false))) (r.sw i).B
  | .t i => longEval (.z i) (.t i) i (r.sw i).H
end Net

namespace Delta
variable {O : Type}
def bits (d : Delta O) : Sig O → Bool
  | .x v => d.x v
  | .b v => d.b v
  | .q v => d.q v
  | .a v => d.a v
  | .w v => d.w v
  | .c v => d.c v
  | .d v => d.d v
  | .z v => d.z v
  | .t v => d.t v
def read (d : Sig O → Bool) : Delta O :=
  ⟨fun i => d (.x i),
   fun i => d (.b i),
   fun i => d (.q i),
   fun i => d (.a i),
   fun i => d (.w i),
   fun i => d (.c i),
   fun i => d (.d i),
   fun i => d (.z i),
   fun i => d (.t i)⟩

theorem bits_read (d : Sig O → Bool) : (read d).bits = d := by
  funext i; cases i <;> rfl

theorem allZero (d : Delta O) : d.Zero ↔ ∀ s, d.bits s = false := by
  constructor
  · rintro ⟨x,b,q,a,w,c,u,z,t⟩ s
    cases s with
    | x i => exact x i
    | b i => exact b i
    | q i => exact q i
    | a i => exact a i
    | w i => exact w i
    | c i => exact c i
    | d i => exact u i
    | z i => exact z i
    | t i => exact t i
  · intro h
    exact ⟨fun i => h (.x i),
           fun i => h (.b i),
           fun i => h (.q i),
           fun i => h (.a i),
           fun i => h (.w i),
           fun i => h (.c i),
           fun i => h (.d i),
           fun i => h (.z i),
           fun i => h (.t i)⟩
end Delta
end NRed

