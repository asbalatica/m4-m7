import M4.Kernels
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differentiating MGF summands

For a momentum p=mτ+n, 2iy m = p-p̄. On a homogeneous summand of
holomorphic degree -k the Euler term cancels the +k of ∂ₖ. One can
therefore use p ↦ p-t p̄, keeping antiholomorphic arguments fixed.
-/
noncomputable section
open scoped ComplexConjugate
namespace M4.Kernel

def deform (p t : ℂ) := p-t*conj p

def varyingGraph (p q t : ℂ) :=
  1 / (deform p t ^ 3 * deform q t * conj q * conj (-p-q))

def varyingSingle (p t : ℂ) := 1 / (deform p t ^ 4 * conj p ^ 2)

private theorem d_deform (p : ℂ) : HasDerivAt (deform p) (-conj p) 0 := by
  simpa using! (hasDerivAt_const (0 : ℂ) p).sub
    ((hasDerivAt_id' (0 : ℂ)).mul_const (conj p))

theorem d_graph (p q : ℂ) : HasDerivAt (varyingGraph p q) (raised p q) 0 := by
  by_cases hp : p = 0
  · subst p
    unfold varyingGraph
    simpa [deform, raised] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  by_cases hq : q = 0
  · subst q
    unfold varyingGraph
    simpa [deform, raised] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  by_cases hr : -p-q = 0
  · unfold varyingGraph
    simpa [hr, raised] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have hb : conj (-p-q) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hr
  have hc : conj q ≠ 0 := by simpa
  have h := (((((d_deform p).pow 3).mul (d_deform q)).mul_const (conj q)).mul_const
    (conj (-p-q)))
  have hd := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div h
    (by
      simp only [Pi.mul_apply, Pi.pow_apply, deform, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) hq) hc) hb)
  convert! hd using 1
  simp only [raised, deform, zero_mul, sub_zero, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem d_single (p : ℂ) : HasDerivAt (varyingSingle p) (4 * diag 5 1 p) 0 := by
  by_cases hp : p = 0
  · subst p
    unfold varyingSingle
    simpa [deform, diag] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have hc : conj p ≠ 0 := by simpa
  have h := ((d_deform p).pow 4).mul_const (conj p ^ 2)
  have hd := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div h (by simp [deform,hp])
  convert! hd using 1
  simp only [diag, deform, zero_mul, sub_zero, Nat.cast_ofNat, Pi.pow_apply]
  field_simp
  ring

theorem graph_deriv : (fun p q => deriv (varyingGraph p q) 0) = raised :=
  funext fun p => funext fun q => (d_graph p q).deriv

theorem single_deriv : (fun p q => if q = (0:ℂ) then deriv (varyingSingle p) 0 else 0) =
    (4:ℂ) • dx 5 1 := by
  funext p q
  simp [dx, (d_single p).deriv]

end M4.Kernel
