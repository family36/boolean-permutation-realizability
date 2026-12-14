import Final
/-! Small source examples. The proofs never enumerate an input cube.
Only a few individual entries of each very large matrix are evaluated. -/
namespace NRed.Smoke
open Circuit

/-- The three dependency sets are disjoint singletons.  The matrix of
the input formula reads either the first Skolem choice or a universal bit. -/
def exampleD (choice : Bool) : Instance 3 0 where
  mask := fun i j => decide (i = j)
  left := fun g => Fin.elim0 g
  right := fun g => Fin.elim0 g
  gate := fun g => Fin.elim0 g
  out := .inl (if choice then .inr 0 else .inl 0)

theorem disjoint (b : Bool) : (exampleD b).disjointSource := by
  constructor
  · intro i; exact ⟨i, by simp [exampleD]⟩
  · intro i k j hi hk
    simp [exampleD] at hi hk
    exact hi.trans hk.symm

theorem yes : BinaryReal (exampleD true).matrix := by
  apply (exampleD true).correct.mp
  exact ⟨fun _ _ => true, fun _ _ _ _ => rfl, fun _ => rfl⟩

theorem no : ¬ BinaryReal (exampleD false).matrix := by
  intro h
  obtain ⟨_,_,hbad⟩ := (exampleD false).correct.mpr h
  exact Bool.false_ne_true (hbad (fun _ => false))

/-- Probe the potential arc from the last positive anchor to one of
two literal slots in the output-zero clause. -/
def probe (choice slot : Bool) : Bool :=
  let o : Ordinary (Fin 3) 0 := Layer.anchor 2 true
  let v : Ordinary (Fin 3) 0 :=
    Layer.occurrence (.inr ()) (if slot then .inr 0 else .inl (.inl 0)) false
  let code := indexEquivOrder 3 0
  let i := code (.inr (.inl (.b o)))
  let j := code (.inr (.inr (.b o, .q (.inl (o,.inl v)))))
  (exampleD choice).matrix i j

#eval (order 3 0, probe true true, probe true false, probe false true, probe false false)
#print axioms yes
#print axioms no
end NRed.Smoke

