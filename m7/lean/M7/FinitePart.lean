import M7.Periods

/-! Justification of the finite part used by the period definitions.
The Laurent coefficients can be arbitrary real numbers. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M7

theorem clean_add (n : ℕ) (f g : ℝ → ℝ) :
    clean n (f + g) = clean n f + clean n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [clean, ih, remove, Pi.add_apply]
    ring

theorem clean_pole (n k : ℕ) (hk : 0 < k) (a : ℝ) :
    ∃ b : ℝ, clean n (fun t => a/t^k) = (fun t => b/t^k) ∧ (k ≤ n → b = 0) := by
  induction n with
  | zero => exact ⟨a, rfl, by omega⟩
  | succ n ih =>
    obtain ⟨b, hb, hz⟩ := ih
    refine ⟨((2:ℝ)^(n+1)*b/2^k-b)/(2^(n+1)-1), ?_, ?_⟩
    · funext t
      rw [clean, hb]
      simp only [remove, mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    · intro h
      by_cases h' : k ≤ n
      · simp [hz h']
      · have he : k = n + 1 := by omega
        rw [he, mul_comm _ b, mul_div_cancel_right₀ _ (by positivity)]
        simp

theorem clean_limit (n : ℕ) {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (clean n f) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have scale : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousWithinAt
          (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos (by norm_num) (show 0 < t from ht)
    have hn : (2 : ℝ)^(n+1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) (by omega)))
    have hl := (((ih.comp scale).const_mul ((2:ℝ)^(n+1))).sub ih).div_const
      ((2:ℝ)^(n+1)-1)
    rw [show ((2:ℝ)^(n+1)*c-c)/(2^(n+1)-1) = c by field_simp] at hl
    exact hl

/-- For a function with such an expansion, fp is the Laurent constant. -/
theorem fp_laurent {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) (a : ℕ → ℝ)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k ∧ k ≤ 7) :
    fp (f + ∑ k ∈ s, (fun t : ℝ => a k/t^k)) = c := by
  have vanish : clean 7 (∑ k ∈ s, (fun t : ℝ => a k/t^k)) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (add_left_cancel (show clean 7 0 + clean 7 0 = clean 7 0 + 0 by
        rw [← clean_add, zero_add, add_zero]))
    | @insert k s hk ih =>
      have hm := hs k (Finset.mem_insert_self _ _)
      obtain ⟨b, hb, hz⟩ := clean_pole 7 k hm.1 (a k)
      rw [Finset.sum_insert hk, clean_add, hb, hz hm.2, ih (fun j hj =>
        hs j (Finset.mem_insert_of_mem hj))]
      funext t
      simp
  rw [fp, clean_add, vanish, add_zero]
  exact (clean_limit 7 h).limUnder_eq

end M7
