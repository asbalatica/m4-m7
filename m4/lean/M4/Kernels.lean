import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Weight-six modular graph kernels

Division by zero in ℂ implements omission of a zero momentum. Completing
a graph adds three distributions supported on the missing lines. We check
the identities *on* those lines as well as on the open set pqr ≠ 0.
-/
noncomputable section
open scoped ComplexConjugate
namespace M4.Kernel

abbrev Symbol := ℂ → ℂ → ℂ

def raw (p q : ℂ) : ℂ := 1 / (p^3 * q * conj q * conj (-p-q))

/-- One term after applying ∂₄. -/
def raised (p q : ℂ) : ℂ :=
  3 * conj p / (p^4*q*conj q*conj (-p-q)) + 1 / (p^3*q^2*conj (-p-q))

def diag (i j : ℕ) (p : ℂ) : ℂ := 1 / (p^i * conj p^j)

def dx (i j : ℕ) (p q : ℂ) : ℂ := if q = 0 then diag i j p else 0
def dy (i j : ℕ) (p q : ℂ) : ℂ := if p = 0 then diag i j q else 0
def dz (i j : ℕ) (p q : ℂ) : ℂ := if -p-q = 0 then diag i j p else 0

/-- The five separated products in the derivative, with common character
(x,p)(y,q). The labels refer to the first scalar factor. -/
def p40 (p q : ℂ) := 1 / (p^4*(-p-q)*conj (-p-q)) - 1 / (p^4*q*conj q)
def p30 (p q : ℂ) := -1 / (p^3*(-p-q)^2*conj (-p-q))
def p20 (p q : ℂ) := 1 / (p^2*(-p-q)^3*conj (-p-q)) - 1 / (q^2*(-p-q)^3*conj (-p-q))

theorem partial_fractions (p q r : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : p+q+r = 0) :
    1/(p^3*q^2) - 3/(p^4*q) =
      3/(r*p^4) - 2/(r^2*p^3) + 1/r^3 * (1/p^2 - 1/q^2) := by
  field_simp
  rw [show r = -(p+q) from eq_neg_of_add_eq_zero_right hs]
  ring

/-- The completion cancels all three diagonals of the differentiated graph. -/
theorem raising :
    raised + (6 : ℂ) • dx 5 1 - dy 5 1 - (3 : ℂ) • dz 5 1 =
    (3 : ℂ) • p40 + (2 : ℂ) • p30 + p20 := by
  funext p q
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    raised, dx, dy, dz, p40, p30, p20]
  by_cases hp : p = 0
  · subst p
    simp [diag]
    ring
  by_cases hq : q = 0
  · subst q
    simp [diag, hp]
    field_simp
    ring
  by_cases hr : -p-q = 0
  · rw [show q = -p from (sub_eq_zero.mp hr).symm]
    simp [diag, hp]
    field_simp
  rw [if_neg hp, if_neg hq, if_neg hr]
  have hb : conj (-p-q) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hr
  have hc : conj q ≠ 0 := by simpa
  field_simp
  simp only [map_sub, map_neg]
  ring

def reflectA (p q : ℂ) :=
  1 / (p^3 * conj p * (-p-q) * conj (-p-q)) +
  1 / ((-p-q)^3 * conj (-p-q) * p * conj p) -
  1 / (p^3 * conj p * q * conj q) -
  1 / ((-p-q)^3 * conj (-p-q) * q * conj q)

def reflectB (p q : ℂ) := -1 / (p^2 * conj p * (-p-q)^2 * conj (-p-q))

theorem reflection :
    raw + (fun p q => raw (-p-q) q) + (3 : ℂ) • dx 4 2 - dy 4 2 - dz 4 2 =
      reflectA + reflectB := by
  funext p q
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, raw, dx, dy, dz,
    reflectA, reflectB, show -(-p-q)-q = p by ring]
  by_cases hp : p = 0
  · subst p
    simp [diag]
    ring
  by_cases hq : q = 0
  · subst q
    simp [diag, hp]
    field_simp
    ring
  by_cases hr : -p-q = 0
  · rw [show q = -p from (sub_eq_zero.mp hr).symm]
    simp [diag, hp]
    field_simp
  rw [if_neg hp, if_neg hq, if_neg hr]
  have hb : conj (-p-q) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hr
  have hc : conj q ≠ 0 := by simpa
  have hd : conj p ≠ 0 := by simpa
  field_simp
  simp only [map_sub, map_neg]
  ring

end M4.Kernel
