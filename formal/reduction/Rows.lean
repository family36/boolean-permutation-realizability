import Locality
import NetworkDefs

namespace NRed
abbrev Table (A S : Type) := (A → Bool) → (S → Bool) → Bool
structure Row (A S : Type) where
  ctl : A → Prop
  sig : S → Prop

variable {A U S V : Type}

def Row.Exact (r : Row A S) (f : Table A S) :=
  (∀ a, (∃ x, Uses (fun p => f p x) a) ↔ r.ctl a) ∧
  (∀ j, (∃ p, Uses (f p) j) ↔ r.sig j)

def RowHit (f : Table A S) (p : A → Bool) (d : S → Bool) :=
  ∃ x : S → Bool, f p (fun j => x j ^^ d j) = f p x

theorem Row.Exact.congr [Fintype A] [Fintype S] {r : Row A S} {f : Table A S}
    (h : r.Exact f) {p p' : A → Bool} {x x' : S → Bool}
    (hp : ∀ a, r.ctl a → p a = p' a) (hx : ∀ j, r.sig j → x j = x' j) :
    f p x = f p' x' := by
  exact Eq.trans (uses_congr (fun c => f c x) (y := p') (fun a ha => hp a ((h.1 a).mp ⟨_,ha⟩)))
    (uses_congr (f p') (fun j hj => hx j ((h.2 j).mp ⟨_,hj⟩)))

def longRow (z t : S) (i : Ix) (D : U → Prop) : Row (G U) S :=
  ⟨fun g => (∃ u, D u ∧ g = .inl u) ∨ g = .inr (i, none), fun j => j = z ∨ j = t⟩
def longEval (z t : S) (i : Ix) (H : (U → Bool) → Bool → Wire.BitRow) : Table (G U) S :=
  fun p x => H (fun u => p (.inl u)) (p (.inr (i, none))) (x z) (x t)
def LongFull (D : U → Prop) (H : (U → Bool) → Bool → Wire.BitRow) : Prop :=
  (∀ u v : U → Bool, (∀ i, D i → u i = v i) → H u = H v) ∧
  (∀ i, D i → ∃ (u v : U → Bool) (s z t : Bool), (∀ j, j ≠ i → u j = v j) ∧ H u s z t ≠ H v s z t) ∧
  (∃ u z t, H u false z t ≠ H u true z t) ∧
  (∃ u s t, H u s false t ≠ H u s true t) ∧
  (∃ u s z, H u s z false ≠ H u s z true)

def aggRow (b : S) (q : V → S) (D : V → Prop) : Row A S :=
  ⟨fun _ => False, fun j => j = b ∨ ∃ v, D v ∧ j = q v⟩
def aggEval (b : S) (q : V → S) (f : Agg V) : Table A S :=
  fun _ x => f (x b) (fun v => x (q v))

def mainRow (a : S) (g : A) (b : S) : Row A S :=
  ⟨fun k => k = g, fun j => j = a ∨ j = b⟩
def mainEval (a : S) (g : A) (b : S) (f : Wire.F) : Table A S :=
  fun p x => f (x a, p g, x b)

def triRow (a b c : S) : Row A S :=
  ⟨fun _ => False, fun j => j = a ∨ j = b ∨ j = c⟩
def triEval (a b c : S) (f : Wire.F) : Table A S :=
  fun _ x => f (x a, x b, x c)
end NRed

