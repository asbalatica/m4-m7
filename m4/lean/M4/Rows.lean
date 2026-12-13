import M4.CM

/-!
# Tracing the two four-line identities

Each slot is one Fourier kernel. Graph and product slots include the
degree of the isogeny, so their traces are sums over the full fibres.
The summation hypotheses are per term. Neither linear combination is
an input to the analytic trace laws.
-/
noncomputable section
open scoped ComplexConjugate
namespace M4.CM
open Levin

inductive Slot where
  | g₀ | g₁ | g₂ | g₃ | g₄ | g₅ | a₀ | a₁ | a₂ | a₃ | b
open Slot

def atom (two : Bool) (u : ℂ) (i : Slot) : Symbol :=
  symbol fun p q =>
    let v := 1-u
    let m := u*conj u
    let n := v*conj v
    let h := p+q
    let t := p+u*q
    match two,i with
    | false, g₀ => graph p q (-h)
    | false, g₁ => m*graph (-t) (u*q) p
    | false, g₂ => n*graph (-t) (-v*q) h
    | false, g₃ => m*n*graph (u*h) (-t) (v*p)
    | false, g₄ => m*n*graph (-t) (v*p) (u*h)
    | false, g₅ => m*n*graph (-t) (u*h) (v*p)
    | true, g₀ => graph p (-h) q
    | true, g₁ => m*graph (u*q) (-t) p
    | true, g₂ => m*graph (-t) p (u*q)
    | true, g₃ => m*graph (-t) (u*q) p
    | true, g₄ => m*n*graph (-t) (u*h) (v*p)
    | true, g₅ => n*graph (-t) h (-v*q)
    | _, a₀ => mixed p q
    | _, a₁ => mixed p h
    | false, a₂ => mixed h p
    | false, a₃ => n*mixed h t
    | true, a₂ => mixed q p
    | true, a₃ => mixed q t
    | false, b => square p h
    | true, b => square p q

def combine {V : Type} [AddCommGroup V] [Module ℂ V]
    (two : Bool) (u : ℂ) (f : Slot → V) :=
  let v := 1-u
  if two then
    f g₀ + u • f g₁ - (u*v) • f g₂ - v • f g₃ + v^2 • (f g₄ - f g₅) +
      f a₁ - f a₀ + (1/u) • (f a₃ - f a₂) + f b
  else
    f g₀ + f g₁ - f g₂ - (u*v) • f g₃ + u • f g₄ - v • f g₅ +
      f a₀ - f a₁ + (v/u) • (f a₂ - f a₃) - f b

def family (two : Bool) (u : ℂ) := if two then second u else first u

theorem assemble (two : Bool) (u : ℂ) :
    combine two u (atom two u) = symbol (family two u) := by
  funext d
  cases two <;> cases d <;>
    simp only [combine, atom, family, first, second, symbol, Bool.false_eq_true, ↓reduceIte,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

variable (d : Values) (k : Kind) (x y : A)

def isSecond : Kind → Bool
  | .barBeta => true
  | _ => false

/-- At z'=0 the transverse coordinate is divided by M-1. Removing the
common logarithm leaves the finite scale term log N(1-μ). -/
def traced (i : Slot) : ℂ :=
  let ys := Y k y
  let zs := Z k x y
  match isSecond k,i with
  | false, g₀ => d.g x y
  | false, g₁ => ∑ r ∈ ys, d.g (-x) (r-x)
  | false, g₂ => ∑ s ∈ zs, d.g (-x) (s-x)
  | false, g₃ => ∑ r ∈ ys, ∑ s ∈ zs, d.g (r-s) (-s)
  | false, g₄ => ∑ r ∈ ys, ∑ s ∈ zs, d.g (-r) (s-r)
  | false, g₅ => ∑ r ∈ ys, ∑ s ∈ zs, d.g (-s) (r-s)
  | true, g₀ => d.g (x-y) (-y)
  | true, g₁ => ∑ r ∈ ys, d.g (r-x) (-x)
  | true, g₂ => ∑ r ∈ ys, d.g (-r) (x-r)
  | true, g₃ => ∑ r ∈ ys, d.g (-x) (r-x)
  | true, g₄ => ∑ r ∈ ys, ∑ s ∈ zs, d.g (-s) (r-s)
  | true, g₅ => ∑ s ∈ zs, d.g (-s) (x-s)
  | _, a₀ => prodA d x y
  | _, a₁ => prodA d (x-y) y
  | false, a₂ => prodA d y (x-y)
  | false, a₃ => ∑ s ∈ zs,
      if s = 0 then d.c 3 1 x * d.ell (degN k) else prodA d (x-s) s
  | true, a₂ => prodA d y x
  | true, a₃ => prodA d (y-M k x) x
  | false, b => prodB d (x-y) y
  | true, b => prodB d x y

/-- A common linear Fourier finite part at the given twist. -/
structure FourierTrace where
  sum : Symbol →ₗ[ℂ] ℂ
  trace : ∀ i, sum (atom (isSecond k) (mu k) i) = traced d k x y i
  zero : sum (line (some 0)) = d.c 4 2 y
  infinity : sum (line none) = d.c 4 2 x
  minusOne : sum (line (some (-1))) = d.c 4 2 (x-y)
  minusMu : sum (line (some (-mu k))) = d.c 4 2 (y-M k x)

def Row : Prop :=
  combine (isSecond k) (mu k) (traced d k x y) =
    boundary (family (isSecond k) (mu k)) (mu k)
      (d.c 4 2 y) (d.c 4 2 x) (d.c 4 2 (x-y)) (d.c 4 2 (y-M k x))

theorem row_of_trace (t : FourierTrace d k x y) : Row d k x y := by
  have e := four_line (mu k) (regular k).1 (regular k).2 t.sum
  have f : t.sum (symbol (family (isSecond k) (mu k))) =
      boundary (family (isSecond k) (mu k)) (mu k) (t.sum (line (some 0)))
        (t.sum (line none)) (t.sum (line (some (-1)))) (t.sum (line (some (-mu k)))) := by
    cases isSecond k
    · exact e.1
    · exact e.2
  rw [← assemble, t.zero, t.infinity, t.minusOne, t.minusMu] at f
  unfold Row
  have lin (m : Bool) (a : ℂ) (s : Slot → Symbol) :
      t.sum (combine m a s) = combine m a (fun i => t.sum (s i)) := by
    cases m <;> simp [combine]
  rw [lin] at f
  simpa only [t.trace] using f

/-- The finite row-space assertion checked by scripts/verify_m4_H_certificate.py.
All symbols are arbitrary complex values. In particular this certificate
contains no Mahler measure, Brown integral, modular form or L-value. -/
def Certificate : Prop :=
  ∀ z : Values, Symmetry z → Distribution z →
    (∀ i j, z.g i j = W z i j + reflect z i j / 2 -
      (6*z.c 4 2 i - z.c 4 2 j - 3*z.c 4 2 (i-j))/4) →
    (∀ l i j, Admissible l i j → Row z l i j) →
    P z = 40/31 * S₀ z + 90/31 * S₁ z

theorem reduce (cert : Certificate) (hs : Symmetry d) (hd : Distribution d)
    (r : ∀ i j, Nonempty (ReflectionTrace d i j))
    (t : ∀ l i j, Admissible l i j → Nonempty (FourierTrace d l i j)) :
    P d = 40/31 * S₀ d + 90/31 * S₁ d := by
  apply cert d hs hd
  · intro i j
    obtain ⟨u⟩ := r i j
    exact raw_in_terms_of_W d i j u
  · intro l i j h
    obtain ⟨u⟩ := t l i j h
    exact row_of_trace d l i j u

end M4.CM
