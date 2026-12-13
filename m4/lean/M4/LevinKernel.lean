import M4.Kernels
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Levin's four-line identity for H(1;x,y)

This is the weight-two identity in Notes/mgf_distribution_fourier.tex.
The weight-four variants used by m₄ are in Levin.lean and Rows.lean.
The common regulator vanishes on each excluded line for s > 0.
-/
noncomputable section
open scoped ComplexConjugate
open Real
namespace M4.Levin

def N (a : ℂ) := a*conj a
def bracket (p q : ℂ) := conj p*q-p*conj q

/-- The three-factor kernel with independent holomorphic variables.
Taking P=p, Q=q gives R(p,q). -/
def Rgen (p q P Q : ℂ) :=
  bracket p q / (conj p * conj q * conj (-p-q) * P * Q * (-P-Q))

def R (p q : ℂ) := Rgen p q p q

theorem N_ne {z : ℂ} (h : z ≠ 0) : N z ≠ 0 :=
  mul_ne_zero h ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h)

def Good (u p q : ℂ) := p ≠ 0 ∧ q ≠ 0 ∧ p+q ≠ 0 ∧ p+u*q ≠ 0

set_option maxHeartbeats 2000000 in
theorem rational_four_line {u p q P Q : ℂ} (hu : u ≠ 0) (hv : 1-u ≠ 0)
    (hpq : Good u p q) (hPQ : Good u P Q) :
    Rgen p q P Q - N u * Rgen p (u*q) P (u*Q)
      + N u * N (1-u) * Rgen ((1-u)*p) (u*(p+q)) ((1-u)*P) (u*(P+Q))
      - N (1-u) * Rgen (-(1-u)*q) (p+q) (-(1-u)*Q) (P+Q) = 0 := by
  obtain ⟨hp,hq,hr,ht⟩ := hpq
  obtain ⟨hP,hQ,hR,hT⟩ := hPQ
  have hb (x : ℂ) (hx : x ≠ 0) : conj x ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hx
  have bu := hb _ hu
  have bv := hb _ hv
  have bp := hb _ hp
  have bq := hb _ hq
  have br := hb _ hr
  have bt := hb _ ht
  have e₁ (x y : ℂ) : -((1-u)*x)-u*(x+y) = -(x+u*y) := by ring
  have e₂ (x y : ℂ) : -(-(1-u)*y)-(x+y) = -(x+u*y) := by ring
  simp only [Rgen, e₁, e₂, ← neg_add', bracket, N, map_neg, map_mul]
  rw [mul_comm u q] at bt
  rw [mul_comm u Q] at hT
  field_simp
  simp only [map_add, map_sub, map_one, map_mul]
  ring

theorem R_swap (p q : ℂ) : R q p = -R p q := by
  rw [R,R,Rgen,Rgen, show -q-p = -p-q by ring, show bracket q p = -bracket p q by
    unfold bracket; ring, neg_div]
  congr 2
  ring

theorem R_cycle (p q : ℂ) : R p q = R (-p-q) p := by
  rw [R,R,Rgen,Rgen, show -(-p-q)-p = q by ring, show bracket (-p-q) p = bracket p q by
    simp only [bracket, map_neg, map_sub]; ring]
  congr 1
  ring

/-- Product of the four momenta. -/
def vol (u p q : ℂ) := p*q*(-p-q)*(p+u*q)

def wt (v s : ℝ) (u p q : ℂ) : ℂ :=
  ((v^s / ‖vol u p q‖^(s/2) : ℝ) : ℂ)

def factor (c : ℂ) (s : ℝ) : ℂ := ((‖c‖^(s/2) : ℝ) : ℂ)

theorem rescale (v s : ℝ) {u p q a b c : ℂ} (hc : c ≠ 0)
    (h : vol u a b = c * vol u p q) :
    factor c s * wt v s u a b = wt v s u p q := by
  have hn := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) (s/2)).ne'
  rw [factor, wt, wt, h, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← Complex.ofReal_mul]
  congr 1
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn]

open Filter Topology in
theorem rescale_limit (c : ℂ) (hc : c ≠ 0) :
    Tendsto (factor c) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (factor c) := Complex.continuous_ofReal.comp
    ((Real.continuous_const_rpow (norm_ne_zero_iff.mpr hc)).comp
      (continuous_id.div_const 2))
  simpa [factor] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem weighted {u : ℂ} (hu : u ≠ 0) (hv : 1-u ≠ 0)
    (v : ℝ) {s : ℝ} (hs : 0 < s) (p q : ℂ) :
    wt v s u p q * (R p q - N u * R p (u*q) +
    N u * N (1-u) * R ((1-u)*p) (u*(p+q)) - N (1-u) * R (-(1-u)*q) (p+q)) = 0 := by
  by_cases h : Good u p q
  · exact mul_eq_zero_of_right _ (rational_four_line hu hv h h)
  have e : vol u p q = 0 := by
    simp only [Good, ne_eq, not_and_or, not_not] at h
    simpa only [vol, mul_eq_zero, ← neg_add', neg_eq_zero, or_assoc] using h
  rw [wt, e, norm_zero, Real.zero_rpow (by positivity : s / 2 ≠ 0)]
  simp

end M4.Levin
