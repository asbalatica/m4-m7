import M4.Brown

/-!
# The top coefficient of Brown's level-six primitive

Differentiate in z, holding w = z̄ fixed. Evaluation at (X,Y)=(w,1)
selects M₂₀ after division by (w-z)². The second factor of (w-z)⁻²
comes from the normalization 2π⁴/(3y²).
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace M4.Brown

def eval (w : ℂ) (q : Quad) := q.1*w^2 + q.2.1*w + q.2.2
def normalized (w z : ℂ) (q : Quad) :=
  (-8*(π:ℂ)^4/3) * (eval w q / (w-z)^4)

/-- Holomorphic coefficients in dM = Ω/2 with the antiholomorphic
variable held fixed. The conjugated G₂ term contributes zero. -/
def Omega (M : ℂ → Quad) (z G E : ℂ) : Prop :=
  let a := π*Complex.I*G*E
  HasDerivAt (fun t => (M t).1) a z ∧
  HasDerivAt (fun t => (M t).2.1) (-2*z*a) z ∧
  HasDerivAt (fun t => (M t).2.2) (z^2*a) z

theorem eval_deriv {M : ℂ → Quad} {z G E : ℂ} (h : Omega M z G E) (w : ℂ) :
    HasDerivAt (fun t => eval w (M t)) (π*Complex.I*G*E*(w-z)^2) z := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  convert! ((h₁.mul_const (w^2)).add (h₂.mul_const w)).add h₃ using 1
  ring

def raise (z : ℂ) (f : ℂ → ℂ) := (z-conj z)*deriv f z + 4*f z

theorem top_derivative {M : ℂ → Quad} {z G E : ℂ} (hy : 0 < z.im) (h : Omega M z G E) :
    raise z (fun t => normalized (conj z) t (M t)) =
      2*(π : ℂ)^4 / (3*(z.im:ℂ)^2) * (-2*π*z.im*G*E) := by
  have hi : (z.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have he : conj z-z = -2*(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
    ring
  have ne : conj z-z ≠ 0 := by rw [he]; exact mul_ne_zero (mul_ne_zero (by norm_num) hi) Complex.I_ne_zero
  have hd : HasDerivAt (fun t => conj z-t) (-1) z := by
    simpa using! (hasDerivAt_const z (conj z)).sub (hasDerivAt_id' z)
  have hn := ((eval_deriv h (conj z)).div (hd.pow 4) (pow_ne_zero 4 ne)).const_mul
    (-8*(π:ℂ)^4/3)
  rw [raise, show deriv (fun t => normalized (conj z) t (M t)) z = _ from hn.deriv]
  simp only [normalized, Pi.pow_apply, show z-conj z = -(conj z-z) by ring]
  rw [he]
  field_simp
  ring

theorem normalized_rho (q : Quad) :
    normalized (conj rho) rho q = 2*(π:ℂ)^4/(3*(v:ℂ)^2) * top q := by
  have hv : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr v_pos.ne'
  simp only [normalized, top, eval, rho, map_mul, Complex.conj_ofReal, Complex.conj_I,
    show (v:ℂ) * -Complex.I - v * Complex.I = -2*(v:ℂ)*Complex.I by ring]
  field_simp
  ring_nf
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [show Complex.I ^ 5 = Complex.I ^ 4 * Complex.I from pow_succ _ 4, h4, Complex.I_sq]
  ring

end M4.Brown
