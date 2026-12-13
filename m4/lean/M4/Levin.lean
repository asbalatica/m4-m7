import M4.Kernels

/-!
# The two CM variants of the four-line relation

Projectivize by q. Some t denotes (t,1) and none denotes (1,0).
All symbols have bidegree (-4,-2), so the common radial factor is
1/(q⁴ q̄²) away from q=0. At q=0 the radial variable is p.
-/
noncomputable section
open scoped ComplexConjugate
namespace M4.Levin

abbrev Direction := Option ℂ
abbrev Symbol := Direction → ℂ
def graph (a b c : ℂ) := 1 / (a^3*b*conj b*conj c)
def mixed (a b : ℂ) := 1 / (a^3*conj a*b*conj b)
def square (a b : ℂ) := 1 / (a^2*conj a*b^2*conj b)

/-- The frames are (p,q,-h), (p,μq,-t), (νp,μh,-t), (h,-νq,-t).
The coefficients contain the degrees m and n before tracing. -/
def first (μ p q : ℂ) :=
  let ν := 1-μ
  let m := μ*conj μ
  let n := ν*conj ν
  let h := p+q
  let t := p+μ*q
  graph p q (-h) + m*graph (-t) (μ*q) p - n*graph (-t) (-ν*q) h +
    m*n*(-μ*ν*graph (μ*h) (-t) (ν*p) + μ*graph (-t) (ν*p) (μ*h) -
      ν*graph (-t) (μ*h) (ν*p)) +
    mixed p q - mixed p h + ν/μ * (mixed h p - n*mixed h t) - square p h

def second (μ p q : ℂ) :=
  let ν := 1-μ
  let m := μ*conj μ
  let n := ν*conj ν
  let h := p+q
  let t := p+μ*q
  graph p (-h) q +
    m*(μ*graph (μ*q) (-t) p - μ*ν*graph (-t) p (μ*q) - ν*graph (-t) (μ*q) p) +
    ν^2*m*n*graph (-t) (μ*h) (ν*p) - ν^2*n*graph (-t) h (-ν*q) +
    mixed p h - mixed p q + 1/μ * (mixed q t - mixed q p) + square p q

set_option maxHeartbeats 2000000 in
theorem off_lines (μ p : ℂ) (hu : μ ≠ 0) (hv : 1-μ ≠ 0)
    (hp : p ≠ 0) (hh : p+1 ≠ 0) (ht : p+μ ≠ 0) :
    first μ p 1 = 0 ∧ second μ p 1 = 0 := by
  have hb (x : ℂ) (hx : x ≠ 0) : conj x ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hx
  have bu := hb _ hu
  have bv := hb _ hv
  have bp := hb _ hp
  have bh := hb _ hh
  have bt := hb _ ht
  simp only [first, second, graph, mixed, square, mul_one, one_mul, one_pow,
    map_one, map_neg, map_mul]
  constructor <;> field_simp <;> simp only [map_add, map_sub, map_one] <;> ring



/-- Restriction of a homogeneous kernel to projective representatives. -/
def symbol (f : ℂ → ℂ → ℂ) : Symbol
  | none => f 1 0
  | some p => f p 1

open Classical in
def line (x : Direction) : Symbol := fun d => if d = x then 1 else 0

theorem supported (μ : ℂ) (hu : μ ≠ 0) (hv : 1-μ ≠ 0) (f : ℂ → ℂ → ℂ)
    (h : ∀ p, p ≠ 0 → p+1 ≠ 0 → p+μ ≠ 0 → f p 1 = 0) :
    symbol f =
    f 0 1 • line (some 0) + f 1 0 • line none +
    f (-1) 1 • line (some (-1)) + f (-μ) 1 • line (some (-μ)) := by
  have h1 : μ ≠ 1 := fun e => hv (by rw [e, sub_self])
  funext d
  cases d with
  | none => simp [line, symbol]
  | some p =>
    by_cases hp : p = 0
    · simp [hp, line, symbol, hu]
    by_cases hh : p = -1
    · simp [hh, line, symbol, h1.symm]
    by_cases ht : p = -μ
    · simp [ht, line, symbol, hu, h1]
    simp [line, symbol, hp, hh, ht,
      h p hp (mt eq_neg_of_add_eq_zero_left hh) (mt eq_neg_of_add_eq_zero_left ht)]

def boundary (f : ℂ → ℂ → ℂ) (μ y x z w : ℂ) : ℂ :=
  f 0 1 * y + f 1 0 * x + f (-1) 1 * z + f (-μ) 1 * w

/-- Fourier evaluation is needed only as a linear map on a finite span.
The four exceptional directions are kept through the summation. -/
theorem four_line (μ : ℂ) (hu : μ ≠ 0) (hv : 1-μ ≠ 0)
    (L : Symbol →ₗ[ℂ] ℂ) :
    let b := fun f => boundary f μ (L (line (some 0))) (L (line none))
      (L (line (some (-1)))) (L (line (some (-μ))))
    L (symbol (first μ)) = b (first μ) ∧ L (symbol (second μ)) = b (second μ) := by
  rw [supported μ hu hv (first μ) (fun p hp hh ht => (off_lines μ p hu hv hp hh ht).1),
      supported μ hu hv (second μ) (fun p hp hh ht => (off_lines μ p hu hv hp hh ht).2)]
  simp [boundary]

end M4.Levin
