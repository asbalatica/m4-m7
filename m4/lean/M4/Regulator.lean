import M4.Fibre

/-!
# The two regularizations in Levin's identity

Take the skew part of the three- and four-factor series before
passing to the limit. The input from the change of regularization
is stated for the unsymmetrized series.
-/
noncomputable section
open Filter Topology Real
open scoped ComplexConjugate
namespace M4.Levin

def skew (z : ℂ) := conj z - z
def base (p q : ℂ) := 1 / (p*q*conj q*conj (-p-q))

theorem kernel_skew (p q : ℂ) : conj (base (-p) (-q)) - base p q = R p q := by
  by_cases hp : p = 0
  · simp [hp, base, R, Rgen, bracket]
  by_cases hq : q = 0
  · simp [hq, base, R, Rgen, bracket]
  have e : - -p - -q = -(-p-q) := by ring
  by_cases hr : -p-q = 0
  · simp only [base, R, Rgen, e, hr]
    simp
  have bp : conj p ≠ 0 := by simpa
  have bq : conj q ≠ 0 := by simpa
  have br : conj (-p-q) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hr
  simp only [base, R, Rgen, e, map_div₀, map_one, map_mul, map_neg, starRingEnd_self_apply]
  field_simp
  simp only [map_sub, map_neg, bracket]
  ring

variable {E : Type} [AddCommGroup E] {M : E →+ E} {u : ℂ}

namespace Frequencies
variable (f : Frequencies M u)

def weight (v s : ℝ) (four : Bool) (p q : ℂ) : ℝ :=
  if four then v^s / ‖vol u p q‖^(s/2) else v^s / ‖p*q*(-p-q)‖^(2*s/3)

def raw (v s : ℝ) (four : Bool) (a b : E) (r : f.Pair) : ℂ :=
  f.χ a r.1 * f.χ (-b) r.2 * weight (u := u) v s four r.1 r.2 * base r.1 r.2

def threeTerm (v s : ℝ) (a b : E) (r : f.Pair) :=
  f.χ a r.1 * f.χ (-b) r.2 * (weight (u := u) v s false r.1 r.2 : ℂ) * R r.1 r.2

private theorem weight_neg (v s : ℝ) (four : Bool) (p q : ℂ) :
    weight (u := u) v s four (-p) (-q) = weight (u := u) v s four p q := by
  rw [weight, weight, show vol u (-p) (-q) = vol u p q by unfold vol; ring,
    show -p * -q * (- -p - -q) = -(p*q*(-p-q)) by ring, norm_neg]

theorem skew_sum {v s : ℝ} {a b : E} {z : ℂ} {four : Bool}
    (h : HasSum (f.raw v s four a b) z) :
    HasSum (if four then f.term v s a b else f.threeTerm v s a b) (skew z) := by
  have hc := (Equiv.neg f.Pair).hasSum_iff.mpr (h.map (conj : ℂ →+* ℂ) Complex.continuous_conj)
  apply (hc.sub h).congr_fun
  intro r
  change _ = conj (f.raw v s four a b (-r)) - f.raw v s four a b r
  simp only [raw, Prod.fst_neg, Prod.snd_neg, AddSubgroup.coe_neg, weight_neg, map_mul,
    f.star, neg_neg, Complex.conj_ofReal, ← mul_sub, kernel_skew]
  cases four <;> rfl

def rotate : f.Pair ≃ f.Pair where
  toFun r := (-r.1-r.2,r.1)
  invFun r := (r.2,-r.2-r.1)
  left_inv := by intro r; simp
  right_inv := by intro r; simp

theorem swap_sum {v s : ℝ} {a b : E} {z : ℂ}
    (h : HasSum (f.threeTerm v s a b) z) :
    HasSum (f.threeTerm v s (-b) (-a)) (-z) := by
  apply ((Equiv.prodComm f.L f.L).hasSum_iff.mpr h.neg).congr_fun
  intro r
  simp only [threeTerm, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, neg_neg, weight, Bool.false_eq_true, ↓reduceIte]
  rw [show (r.2:ℂ)*r.1*(-(r.2:ℂ)-r.1) = (r.1:ℂ)*r.2*(-(r.1:ℂ)-r.2) by ring,
    R_swap (r.2:ℂ)]
  ring

theorem cycle_sum {v s : ℝ} {a b : E} {z : ℂ}
    (h : HasSum (f.threeTerm v s a b) z) :
    HasSum (f.threeTerm v s (-a-b) a) z := by
  apply (f.rotate.hasSum_iff.mpr h).congr_fun
  intro r
  have e : f.χ a (-r.1-r.2) = f.χ (-a) r.1 * f.χ (-a) r.2 := by
    rw [← neg_add', ← f.neg, f.right]
  simp only [Function.comp_apply, rotate, Equiv.coe_fn_mk, threeTerm, e, weight,
    Bool.false_eq_true, ↓reduceIte, AddSubgroup.coe_sub, AddSubgroup.coe_neg]
  rw [show (-a-b) = -a + -b by abel, f.left, ← R_cycle,
    show (-(r.1:ℂ)-r.2)*r.1*(-(-(r.1:ℂ)-r.2)-r.1) = (r.1:ℂ)*r.2*(-(r.1:ℂ)-r.2) by ring]
  ring
end Frequencies

/-- The real common pole and log-log term disappear under conjugation.
D is the Bloch–Wigner value times the indicator of the zero twist. -/
theorem change {u : ℂ} (hu : u ≠ 0) (hv : 1-u ≠ 0) (C r D v : ℝ) :
    let z := (C:ℂ)/(u * conj (1-u)) + r + Complex.I * (π^2 * D / (2*v^2) : ℝ)
    conj z - z = (u-conj u) / (N u * N (1-u)) * C -
      Complex.I * (π^2*D/v^2 : ℝ) := by
  have bu := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hu
  have bv := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
  have h : (C:ℂ)/(conj u * (1-u)) - C/(u * conj (1-u)) =
      (u-conj u) / (N u * N (1-u)) * C := by
    unfold N
    field_simp
    simp only [map_sub, map_one]
    ring
  rw [← h]
  push_cast
  ring



variable {E : Type} [AddCommGroup E] [DecidableEq E]

def origin (a b : E) (D : ℝ) := if a = 0 ∧ b = 0 then D else 0

/-- H is the three-factor finite part. At strictly positive s we use
the unsymmetrized Fourier series. The local change-of-regularization
formula is stated modulo a real function, which can include both the
polar term and the log-log product. -/
structure Regulator (E : Type) [AddCommGroup E] [DecidableEq E] (u : ℂ) where
  M : E →+ E
  freq : Frequencies M u
  H : E → E → ℂ
  C : E → ℝ
  v : ℝ
  D : ℝ
  even : ∀ a, C (-a) = C a
  value : Bool → ℝ → E → E → ℂ
  series : ∀ k s, 0 < s → ∀ a b, HasSum (freq.raw v s k a b) (value k s a b)
  limitH : ∀ a b, Tendsto (fun s => skew (value false s a b)) (𝓝[>] 0) (𝓝 (H a b))
  comparison : ∀ a b, ∃ realPart : ℝ → ℝ,
    Tendsto (fun s => value false s a b - value true s a b - realPart s) (𝓝[>] 0)
      (𝓝 ((C (M a+b) : ℂ)/(u * conj (1-u)) +
        Complex.I * (π^2 * origin a b D / (2*v^2) : ℝ)))

variable (d : Regulator E u)
def errorTerm (a b : E) : ℂ := Complex.I * (π^2 * origin a b d.D / d.v^2 : ℝ)

namespace Regulator

def four (a b : E) := d.H a b - ((u-conj u)/(N u*N (1-u)) * d.C (d.M a+b) -
    errorTerm d a b)

theorem four_series (s : ℝ) (hs : 0 < s) (a b : E) :
    HasSum (d.freq.term d.v s a b) (skew (d.value true s a b)) := by
  have h := d.freq.skew_sum (d.series true s hs a b)
  exact h

theorem three_series (s : ℝ) (hs : 0 < s) (a b : E) :
    HasSum (d.freq.threeTerm d.v s a b) (skew (d.value false s a b)) := by
  have h := d.freq.skew_sum (d.series false s hs a b)
  exact h

theorem swap (a b : E) : d.H (-b) (-a) = -d.H a b := by
  apply tendsto_nhds_unique (d.limitH _ _)
  refine (d.limitH a b).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (d.freq.swap_sum (d.three_series s hs a b)).unique (d.three_series s hs _ _)

theorem cycle (a b : E) : d.H (-a-b) a = d.H a b := by
  apply tendsto_nhds_unique (d.limitH _ _)
  refine (d.limitH a b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (d.freq.cycle_sum (d.three_series s hs a b)).unique (d.three_series s hs _ _)

/-- Subtract the conjugate series before taking s → 0. Even a
divergent real counterterm cancels identically for every s. -/
theorem limit (hu : u ≠ 0) (hv : 1-u ≠ 0) (a b : E) :
    Tendsto (fun s => skew (d.value true s a b)) (𝓝[>] 0) (𝓝 (d.four a b)) := by
  obtain ⟨r,h⟩ := d.comparison a b
  have hc : Continuous skew :=
    (Complex.continuous_conj.sub continuous_id)
  have he := (hc.tendsto _).comp h
  have eq := change hu hv (d.C (d.M a+b)) 0 (origin a b d.D) d.v
  simp only [Complex.ofReal_zero, add_zero] at eq
  unfold four errorTerm
  rw [← eq]
  refine ((d.limitH a b).sub he).congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply, skew, map_sub, Complex.conj_ofReal]
  ring

end Regulator
end M4.Levin
