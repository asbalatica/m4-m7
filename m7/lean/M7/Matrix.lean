import M7.Certificate
import M7.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-! Full signed moment matrices, with exact rational entries. The expansion
of each moment into a column is carried out by sage_certificate.py. -/
namespace M7
open Certificate

abbrev Triple (α : Type) := Fin 2 → Fin 4 → Fin 4 → α
abbrev Pair (α : Type) := Fin 2 → Fin 2 → α

private def parseRow (n : ℕ) (s : String) : Array ℚ :=
  (s.splitOn " ").foldl (fun row item =>
    match item.splitOn ":" with
    | [j, p, q] => row.set! j.toNat! ((p.toInt! : ℚ) / q.toNat!)
    | _ => row) (Array.replicate n 0)

private def unpack (n : ℕ) (s : String) : Array (Array ℚ) :=
  ((s.replace "\r" "").splitOn "\n").toArray.map (parseRow n)

structure MomentRows (N M : ℕ) where
  tr : Fin N → Triple ℚ
  db : Fin N → Pair ℚ
  lo : Fin N → Fin 3 → ℚ
  cs : Fin N → Fin 3 → ℚ
  rest : Fin N → Fin M → ℚ

private def fromRows (N M : ℕ) (A : Array (Array ℚ)) : MomentRows N M where
  tr i a b c := (A[16*a.val + 4*b.val + c.val]!)[i.val]!
  db i b a := (A[32 + 2*b.val + a.val]!)[i.val]!
  lo i j := (A[36 + j.val]!)[i.val]!
  cs i j := (A[39 + j.val]!)[i.val]!
  rest i j := (A[42 + j.val]!)[i.val]!

def rows111 := fromRows 584 extra1 (unpack 584 raw1)
def rows122 := fromRows 911 extra2 (unpack 911 raw2)

def MomentRows.Checked {N M : ℕ} (r : MomentRows N M) (q : Fin N → ℚ)
    (t : Triple ℚ) (d : Pair ℚ) (c z : Fin 3 → ℚ) : Prop :=
  (∀ a b k, ∑ i, q i * r.tr i a b k = t a b k) ∧
  (∀ a b, ∑ i, q i * r.db i a b = d a b) ∧
  (∀ j, ∑ i, q i * r.lo i j = c j) ∧
  (∀ j, ∑ i, q i * r.cs i j = z j) ∧
  (∀ j, ∑ i, q i * r.rest i j = 0)

def MatrixChecks : Prop :=
  rows111.Checked coeff1 triples1 doubles1 lower1 cusp1 ∧
  rows122.Checked coeff2 triples2 doubles2 lower2 cusp2

end M7
