import M4.Theta

/-! Elementary absolute convergence for the four Dirichlet series.
No estimates for Fourier coefficients of cusp forms are needed. -/
noncomputable section
open Finset
namespace M4

private theorem eta_bound (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |etaPair a b k| ≤ ((k : ℝ)+1)*(8*k) := by
  let f (i j : ℕ) : ℝ :=
    if a*(2*i+1)^2 + b*(2*j+1)^2 = 8*k then
      (-1:ℝ)^(i+j) * (2*i+1 : ℕ) * (2*j+1 : ℕ) else 0
  change |∑ i ∈ range (k+1), ∑ j ∈ range (k+1), f i j| ≤ _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _i ∈ range (k+1), (8:ℝ)*k := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : ∃ j ∈ range (k+1), a*(2*i+1)^2 + b*(2*j+1)^2 = 8*k
      · obtain ⟨j,hj,e⟩ := h
        have only : ∀ l ∈ range (k+1), l ≠ j → f i l = 0 := by
          intro l _ hl
          unfold f
          rw [if_neg]
          intro eq
          have hsq := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel (eq.trans e.symm))
          have hlin : 2*l+1 = 2*j+1 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
          omega
        rw [Finset.sum_eq_single_of_mem j hj only, show f i j = _ from if_pos e]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Nat.abs_cast, Nat.abs_cast]
        have h1 : (2*i+1)^2 ≤ a*(2*i+1)^2 := Nat.le_mul_of_pos_left _ ha
        have h2 : (2*j+1)^2 ≤ b*(2*j+1)^2 := Nat.le_mul_of_pos_left _ hb
        have h3 : (2*i+1)*(2*j+1) ≤ 8*k := by nlinarith [Nat.zero_le ((i-j)^2)]
        exact_mod_cast h3
      · have hz : ∀ j ∈ range (k+1), f i j = 0 := fun j hj =>
          if_neg (fun e => h ⟨j,hj,e⟩)
        rw [Finset.sum_eq_zero hz, abs_zero]
        positivity
    _ = _ := by simp

theorem eta_summable : Summable (dirichlet f15) := by
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 32
  refine Summable.of_norm_bounded s fun k => ?_
  by_cases hk : k = 0
  · simp [dirichlet, hk]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h0 : (0:ℝ) < k := by linarith
  rw [Real.norm_eq_abs, dirichlet, abs_div, abs_of_pos (by positivity : (0:ℝ) < (k:ℝ)^4)]
  have h : |f15 k| ≤ 32*(k:ℝ)^2 := by
    have e₁ := eta_bound 3 5 k (by decide) (by decide)
    have e₂ := eta_bound 1 15 k (by decide) (by decide)
    exact (abs_add_le _ _).trans (by nlinarith)
  calc
    _ ≤ 32*(k:ℝ)^2/(k:ℝ)^4 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

private theorem signs_bound (p : Index) : |signs p| ≤ 4 := by
  unfold signs mult
  split_ifs <;> norm_num

theorem moment_summable (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Summable (moment a b) := by
  have s : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have h0 : 0 ≤ (fun n : ℕ => 1/((n:ℝ)+1)^2) := fun _ => by change 0 ≤ 1/_; positivity
  refine Summable.of_norm_bounded ((s.mul_of_nonneg s h0 h0).mul_left 32) fun p => ?_
  rw [Real.norm_eq_abs, moment, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Q a b p:ℝ)^4)]
  by_cases hq : Q a b p = 0
  · rw [hq]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    positivity
  have hq1 : 1 ≤ (Q a b p : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hqp : 0 < (Q a b p : ℝ) := by linarith
  have hh : |harmonic a b p| ≤ 2 * (Q a b p : ℝ) := by
    rw [harmonic, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h' : |(b:ℝ)*p.2^2 - a*p.1^2| ≤ (Q a b p:ℝ) := by
      simp only [Q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ (a:ℝ)*(p.1:ℝ)^2 by positivity,
        show 0 ≤ (b:ℝ)*(p.2:ℝ)^2 by positivity]
    linarith [mul_le_mul (signs_bound p) h' (abs_nonneg _) (by norm_num)]
  have h1 : (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ (Q a b p:ℝ) := by
    exact_mod_cast Nat.add_le_add (Nat.le_mul_of_pos_left (p.1^2) ha)
      (Nat.le_mul_of_pos_left (p.2^2) hb)
  have h2 : ((p.1:ℝ)+1)*((p.2:ℝ)+1) ≤ 4*(Q a b p:ℝ) := by
    nlinarith [sq_nonneg ((p.1:ℝ)-p.2), sq_nonneg ((p.1:ℝ)-1), sq_nonneg ((p.2:ℝ)-1)]
  calc
    _ ≤ 2*(Q a b p:ℝ)/(Q a b p:ℝ)^4 := div_le_div_of_nonneg_right hh (by positivity)
    _ ≤ 2/(Q a b p:ℝ)^2 := by field_simp; linarith
    _ = 32/(4*(Q a b p:ℝ))^2 := by field_simp; ring
    _ ≤ 32/(((p.1:ℝ)+1)*((p.2:ℝ)+1))^2 := by gcongr
    _ = _ := by field_simp

theorem convergence : Convergence :=
  ⟨eta_summable, moment_summable 15 1 (by decide) (by decide),
    moment_summable 3 5 (by decide) (by decide)⟩

end M4
