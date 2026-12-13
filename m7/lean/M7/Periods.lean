import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real-height periods used in the proof. The finite part is taken only
on the Laurent expansions without logarithms occurring in this problem. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace M7

def mahler : ℝ :=
  ∫ x in Icc (0 : Fin 7 → ℝ) 1, Real.log ‖(1 : ℂ) +
    ∑ j : Fin 7, Complex.exp (2 * π * (x j : ℂ) * Complex.I)‖

def zeta (s : ℕ) : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1)^s

def eta (t : ℝ) : ℝ :=
  Real.exp (-π*t/12) * ∏' m : ℕ, (1 - Real.exp (-2*π*t*((m : ℝ)+1)))

def f₆ (t : ℝ) : ℝ :=
  (eta (2*t) * eta (3*t))^9 / (eta t * eta (6*t))^3 +
  (eta t * eta (6*t))^9 / (eta (2*t) * eta (3*t))^3

/-- The ordinary L-value in its absolutely convergent Mellin normalization. -/
def L₇ : ℝ := (2*π)^7 / 720 * ∫ t in Ioi (0 : ℝ), t^6 * f₆ t

def g (k : ℕ) (c t : ℝ) : ℝ :=
  c + ∑' m : ℕ, ∑' l : ℕ, ((l : ℝ)+1)^(k-1) *
    Real.exp (-2*π*t*((m : ℝ)+1)*((l : ℝ)+1))

def g₂ := g 2 (-1/24)
def g₄ := g 4 (1/240)
def g₆ := g 6 (-1/504)
def A (t : ℝ) := 3 * (g₂ t - 2*g₂ (2*t) + 3*g₂ (3*t) - 6*g₂ (6*t))
def B (t : ℝ) := g₄ t - g₄ (2*t) - 9*g₄ (3*t) + 9*g₄ (6*t)
def F (t : ℝ) := g₄ t - 3*g₄ (3*t)
def H (t : ℝ) := -g₆ t + 2*g₆ (2*t) + 9*g₆ (3*t) - 18*g₆ (6*t)

/-- The j-th dilation difference preserves constants and removes t^(-j).
Seven steps suffice since the largest pole order here is seven. -/
def remove (j : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((2 : ℝ)^j * f (2*t) - f t) / (2^j - 1)

def clean : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | j+1, f => remove (j+1) (clean j f)

def fp (f : ℝ → ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) (clean 7 f)

theorem remove_term (j : ℕ) (hj : 0 < j) (a c t : ℝ) (ht : t ≠ 0) :
    remove j (fun u => c + a/u^j) t = c := by
  have h : (2 : ℝ)^j - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) hj.ne'))
  simp only [remove, mul_pow]
  field_simp
  ring

def tail (f : ℝ → ℝ) (c : ℝ) (s : ℕ) (v : ℝ) : ℝ :=
  (∫ u in Ioi v, u^(s-1)*(f u - c)) - c*v^s/s

/-- Twice the ordered inner simplex equals the square of the tail. -/
def T (n : ℕ) : ℝ :=
  fp (fun δ => ∫ t in Ioi δ, A t * tail B 0 n t ^ 2 / 2)

/-- The constants of F and H are -1/120 and 1/63, respectively. -/
def doubleFH (r s : ℕ) : ℝ :=
  let c : ℝ := (-1/120)*(1/63)/s
  fp (fun δ => (∫ t in Ioi δ, t^(r-1)*(F t * tail H (1/63) s t + c*t^s)) +
    c*δ^(r+s)/(r+s))

def delta (n : ℕ) := doubleFH 1 (2*n) - doubleFH (n+1) n

end M7
