import M7.Periods
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Analytic quantities and reductions from Appendix A. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace M7

def radius := 2 * Real.exp (-Real.eulerMascheroniConstant)

def J₀ (t : ℝ) := (∫ θ in (0:ℝ)..π, Real.cos (t * Real.sin θ)) / π
def I₀ (t : ℝ) := (∫ θ in (0:ℝ)..π, Real.exp (t * Real.cos θ)) / π
def K₀ (t : ℝ) := ∫ u in Ioi (0 : ℝ), Real.exp (-t * Real.cosh u)

def walkMoment : ℝ := limUnder (𝓝[>] (0:ℝ)) (fun ε =>
  (∫ t in Ioi (radius*ε), J₀ t ^ 8 / t) + Real.log ε)

def bessel (a b : ℕ) : ℝ := limUnder (𝓝[>] (0:ℝ)) (fun ε =>
  (∫ t in Ioi (radius*ε), I₀ t ^ a * K₀ t ^ b / t) -
    (-Real.log ε)^(b+1) / (b+1 : ℝ))

def hankel (j : ℕ) (x : ℝ) : ℝ :=
  x * ∫ t in Ioi (0:ℝ),
    ((∫ θ in (0:ℝ)..π, Real.cos (θ - x*t*Real.sin θ))/π) *
    I₀ t ^ (4-j) * K₀ t ^ j

def squared (j : ℕ) (poly : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun x : ℝ =>
    (∫ u in Ioo (0:ℝ) x, hankel j u ^ 2 / u) - poly (Real.log x))

def cutoff₂ (l : ℝ) := l^5/5
def cutoff₃ (l : ℝ) := l^7/7 + zeta 3*l^4/4 + (zeta 3)^2*l/4

def wickPoly (j h : ℂ) := j*h^4/16 * (70*j^3 - 84*j^2*h + 35*j*h^2 - 5*h^3)

theorem wick_real (j y : ℝ) :
    (wickPoly j (j + (y:ℂ)*Complex.I)).re = j^8 := by
  simp [wickPoly, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem wick_vertical (i k : ℝ) :
    (wickPoly i ((k:ℂ)*Complex.I)).re = 70/16*i^4*k^4 - 35/16*i^2*k^6 := by
  simp [wickPoly, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- Analytic identities in Appendix A, prior to eliminating the moments. -/
structure WalkLaws : Prop where
  angular : mahler = -walkMoment
  rotation : walkMoment = 70/π^4*bessel 4 4 - 140/π^6*bessel 2 6
  plancherel₂ : bessel 4 4 - squared 2 cutoff₂ = -zeta 5 / 20
  plancherel₃ : bessel 2 6 - squared 3 cutoff₃ = 9*zeta 7 / 112
  parametrisation₂ : squared 2 cutoff₂ = 2*π*(16*π^2)^2*2*T 2
  parametrisation₃ : squared 3 cutoff₃ = 2*π*(4*π^3)^2*2*T 1

theorem walk (h : WalkLaws) :
    mahler = 8960*π*(T 1 - 8*T 2) + 7*zeta 5/(2*π^4) + 45*zeta 7/(4*π^6) := by
  have hp := pi_pos.ne'
  rw [h.angular, h.rotation, eq_add_of_sub_eq h.plancherel₂,
    eq_add_of_sub_eq h.plancherel₃, h.parametrisation₂, h.parametrisation₃]
  field_simp
  ring

end M7
