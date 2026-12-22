module

public import RigidityBubbles.Geometry.Integrals
public import RigidityBubbles.Geometry.PohozaevAnalytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic.LinearCombination

/-! # The Pohozaev vector field

This module contains the vector field (2.4) `eq:pohozaev-vector`,
`X(x) = (x · ∇u) ∇u - ½ |∇u|² x`, and the Pohozaev identity (2.5) `eq:pohozaev`,
`∇ · X = (2 - d) / 2 |∇u|²` for harmonic `u` in dimension `d`.

In the plane the identity says that `X` is divergence free. In complex
coordinates `2 X` is the conjugate of the holomorphic function `z (∂u)²`,
where `∂u = u_x - i u_y`, so the flux of `2 X` through a curve is the imaginary
part of a complex line integral. On the free boundary this flux is
`(x · n) (∂ₙψ)²`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian Module
open scoped Gradient RealInnerProductSpace

namespace RigidityBubbles

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Pohozaev vector field (2.4) `eq:pohozaev-vector`. -/
def pohozaevField (u : E → ℝ) (x : E) : E :=
  ⟪x, ∇ u x⟫ • ∇ u x - (1 / 2 * ‖∇ u x‖ ^ 2) • x

/-- The divergence of a vector field, as the trace of its derivative. -/
def vectorDivergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap

/-- The gradient of a `C²` function is differentiable, and its derivative
represents the second derivative of the function. -/
private theorem gradient_hasFDerivAt {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∃ H : E →L[ℝ] E, HasFDerivAt (∇ u) H x ∧
      ∀ v w, ⟪H v, w⟫ = fderiv ℝ (fderiv ℝ u) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let J : StrongDual ℝ E →L[ℝ] E :=
    { toFun := (toDual ℝ E).symm
      map_add' := map_add _
      map_smul' := fun c f => (toDual ℝ E).symm.map_smulₛₗ c f
      cont := (toDual ℝ E).symm.continuous }
  refine ⟨J.comp (fderiv ℝ (fderiv ℝ u) x), J.hasFDerivAt.comp x hd.hasFDerivAt,
    fun v w => ?_⟩
  exact toDual_symm_apply

/-- The Pohozaev identity (2.5) `eq:pohozaev`: for a `C²` function which is
harmonic at `x`, the divergence of the Pohozaev field is `(2 - d) / 2 |∇u|²`. -/
theorem pohozaev_field_divergence [FiniteDimensional ℝ E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hΔ : (Δ u) x = 0) :
    vectorDivergence (pohozaevField u) x =
      (2 - (finrank ℝ E : ℝ)) / 2 * ‖∇ u x‖ ^ 2 := by
  obtain ⟨H, hH, hH2⟩ := gradient_hasFDerivAt hu
  have hsymm (v w : E) : ⟪H v, w⟫ = ⟪v, H w⟫ := by
    rw [hH2, real_inner_comm, hH2]
    exact (hu.isSymmSndFDerivAt (by simp)).eq v w
  let b := stdOrthonormalBasis ℝ E
  have htrace : ∑ i, ⟪b i, H (b i)⟫ = 0 := by
    rw [← hΔ, laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsymm, hH2, iteratedFDeriv_two_apply]
    rfl
  let G := ∇ u x
  have hX : HasFDerivAt (pohozaevField u)
      ((⟪x, G⟫ • H + (((innerSL ℝ x).comp H + innerSL ℝ G).smulRight G)) -
        ((1 / 2 * ‖G‖ ^ 2) • ContinuousLinearMap.id ℝ E +
          ((innerSL ℝ G).comp H).smulRight x)) x := by
    have h₁ : HasFDerivAt (fun y => ⟪y, ∇ u y⟫) ((innerSL ℝ x).comp H + innerSL ℝ G) x := by
      refine ((hasFDerivAt_id x).inner ℝ hH).congr_fderiv ?_
      ext v
      simp [fderivInnerCLM_apply, G]
    have h₂ : HasFDerivAt (fun y => 1 / 2 * ‖∇ u y‖ ^ 2) ((innerSL ℝ G).comp H) x := by
      refine (hH.norm_sq.const_mul (1 / 2)).congr_fderiv ?_
      ext v
      simp [G]
    exact (h₁.smul hH).sub (h₂.smul (hasFDerivAt_id x))
  have hG : ∑ i, ⟪b i, G⟫ * ⟪b i, G⟫ = ‖G‖ ^ 2 := by
    simpa [real_inner_comm, real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner G G
  have hmixed : ∑ i, ⟪x, H (b i)⟫ * ⟪b i, G⟫ = ∑ i, ⟪G, H (b i)⟫ * ⟪b i, x⟫ := by
    have h (v w : E) : ∑ i, ⟪v, H (b i)⟫ * ⟪b i, w⟫ = ⟪H v, w⟫ := by
      rw [← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [hsymm]
    rw [h, h, hsymm, real_inner_comm]
  have hcard : ∑ i, ⟪b i, b i⟫ = (finrank ℝ E : ℝ) := by
    simp [b.norm_eq_one]
  rw [vectorDivergence, hX.fderiv, LinearMap.trace_eq_sum_inner _ b]
  calc
    _ = ∑ i, (⟪x, G⟫ * ⟪b i, H (b i)⟫ + ⟪x, H (b i)⟫ * ⟪b i, G⟫ + ⟪b i, G⟫ * ⟪b i, G⟫ -
        1 / 2 * ‖G‖ ^ 2 * ⟪b i, b i⟫ - ⟪G, H (b i)⟫ * ⟪b i, x⟫) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ContinuousLinearMap.coe_coe, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_add_right,
        real_inner_smul_right, real_inner_comm (b i) G]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htrace, hG,
        hmixed, hcard]
      ring

/-- In dimension two the Pohozaev field of a harmonic function is divergence free. -/
theorem pohozaev_field_divergence_eq_zero [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2)
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hΔ : (Δ u) x = 0) :
    vectorDivergence (pohozaevField u) x = 0 := by
  rw [pohozaev_field_divergence hu hΔ, hd]
  norm_num

end Dimension

/-- The planar gradient is the conjugate of the complex partial derivative. -/
theorem gradient_eq_star_pohozaevComplexPartial (u : ℂ → ℝ) (z : ℂ) :
    ∇ u z = star (pohozaevComplexPartial u z) := by
  refine ext_inner_right ℝ fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp [Complex.real_smul]
  have h : ⟪∇ u z, v⟫ = v.re * fderiv ℝ u z 1 + v.im * fderiv ℝ u z Complex.I := by
    rw [gradient, toDual_symm_apply]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h, Complex.inner]
  simp [pohozaevComplexPartial, mul_comm]

/-- The holomorphic function `z (∂u)²` is the conjugate of twice the planar
Pohozaev field. -/
theorem mul_partial_sq_eq_star_pohozaevField (u : ℂ → ℝ) (z : ℂ) :
    z * pohozaevComplexPartial u z ^ 2 = star ((2 : ℝ) • pohozaevField u z) := by
  have h (g : ℂ) : z * g ^ 2 = star ((2 : ℝ) • (⟪z, star g⟫ • star g -
      (1 / 2 * ‖star g‖ ^ 2) • z)) := by
    rw [norm_star, ← Complex.normSq_eq_norm_sq, Complex.inner]
    apply Complex.ext <;> simp [pow_two, Complex.normSq_apply] <;> ring
  rw [h, pohozaevField, gradient_eq_star_pohozaevComplexPartial]

/-- The imaginary part of the complex line element of a conjugate field is
the flux of the field through the curve with right normal `n`. -/
theorem star_mul_tangent_im (w n : ℂ) : (star w * (Complex.I * n)).im = planarDot w n := by
  simp [planarDot]

/-- The boundary integrand of the stress for the gradient `q n` with a unit
normal `n`. -/
theorem pohozaev_trace_flux {z n : ℂ} {q : ℝ} (hn : ‖n‖ = 1) :
    (z * ((q : ℂ) * star n) ^ 2 * (Complex.I * n)).im = planarDot z n * q ^ 2 := by
  have h : z * ((q : ℂ) * star n) ^ 2 * (Complex.I * n) =
      ((q ^ 2 : ℝ) : ℂ) * (star n * n) * (z * star n * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.star_def, Complex.conj_mul', hn]
  simp [planarDot, -Complex.ofReal_pow]
  ring

/-- The Pohozaev flux on a level line: for `∇u = q n` with a unit normal `n`,
`2 X · n = (x · n) q²`. -/
theorem pohozaev_field_normal_flux (u : ℂ → ℝ) {z n : ℂ} {q : ℝ} (hn : ‖n‖ = 1)
    (hu : ∇ u z = q • n) :
    planarDot ((2 : ℝ) • pohozaevField u z) n = planarDot z n * q ^ 2 := by
  have hg : pohozaevComplexPartial u z = (q : ℂ) * star n := by
    rw [← star_star (pohozaevComplexPartial u z), ← gradient_eq_star_pohozaevComplexPartial, hu]
    simp
  rw [← star_mul_tangent_im, ← mul_partial_sq_eq_star_pohozaevField, hg, pohozaev_trace_flux hn]

end RigidityBubbles
