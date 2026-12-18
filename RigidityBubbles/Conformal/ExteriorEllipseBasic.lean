module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Affine ellipse coordinates and area

These unchanged supporting statements for Lemma 3.1 compare exterior level
areas with affine ellipses. Their separate module allows the geometric
asymptotic argument to develop independently of the annular integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace RigidityBubbles

/-- The affine image of a closed disk matching the first two Laurent modes. -/
def exteriorLinearEllipse {E : Set ℂ} (F : ExteriorMap E) (R ρ : ℝ) : Set ℂ :=
  (fun z : ℂ => (F.c : ℂ) *
    (F.β 0 + z + (F.β 1 / (↑(R ^ 2) : ℂ)) * star z)) '' Metric.closedBall 0 ρ

/-- The conjugate-linear coefficient of the ellipse map has norm below one. -/
theorem exteriorLinearEllipse_coeff_norm_lt_one {E : Set ℂ} (F : ExteriorMap E)
    {R : ℝ} (hR : 0 < R) (hβ : ‖F.β 1‖ < R ^ 2) :
    ‖F.β 1 / (↑(R ^ 2) : ℂ)‖ < 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hR),
    div_lt_one (sq_pos_of_pos hR)]
  exact hβ

/-- The real-linear map underlying an ellipse with conjugate coefficient `q`. -/
def ellipseRealLinear (q : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z + q * star z
  map_add' x y := by simp [mul_add, add_assoc, add_left_comm]
  map_smul' a z := by
    simp [mul_comm, mul_left_comm]

/-- The inverse of the conjugate-linear ellipse map has norm at most two
when its conjugate coefficient has norm at most one half. -/
theorem ellipseRealLinear_norm_lower (q z : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ‖z‖ ≤ 2 * ‖ellipseRealLinear q z‖ := by
  have ht : ‖z‖ ≤ ‖z + q * star z‖ + ‖q‖ * ‖z‖ := by
    have h := norm_sub_le (z + q * star z) (q * star z)
    simpa [norm_mul, Complex.star_def, Complex.norm_conj] using h
  have hm := mul_le_mul_of_nonneg_right hq (norm_nonneg z)
  change ‖z‖ ≤ 2 * ‖z + q * star z‖
  linarith

/-- The ellipse map is bijective with inverse bounded uniformly by two. -/
theorem ellipseRealLinear_surjective_with_bound (q : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ∀ y : ℂ, ∃ z : ℂ, ellipseRealLinear q z = y ∧ ‖z‖ ≤ 2 * ‖y‖ := by
  have hinj : Function.Injective (ellipseRealLinear q) := by
    intro x y hxy
    have hz : ellipseRealLinear q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn := ellipseRealLinear_norm_lower q (x - y) hq
    rw [hz, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro y
  obtain ⟨z, hz⟩ := hsurj y
  refine ⟨z, hz, ?_⟩
  simpa [hz] using ellipseRealLinear_norm_lower q z hq

#print axioms ellipseRealLinear_surjective_with_bound

/-- The affine inverse sends each level-boundary point within twice the
Laurent-tail bound of its original radius coordinate. -/
theorem exteriorLevel_boundary_inverse_estimate {E : Set ℂ} (F : ExteriorMap E)
    {R C : ℝ} (hR : 2 ≤ R) (_hC : 0 ≤ C)
    (hq : ‖F.β 1 / (↑(R ^ 2) : ℂ)‖ ≤ 1 / 2)
    (htail : ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹‖ ≤ C / ‖z‖ ^ 2)
    {z : ℂ} (hz : ‖z‖ = R) :
    ∃ u : ℂ, ellipseRealLinear (F.β 1 / (↑(R ^ 2) : ℂ)) u =
        F.φ z / (F.c : ℂ) - F.β 0 ∧
      |‖u‖ - R| ≤ 2 * C / R ^ 2 := by
  let q : ℂ := F.β 1 / (↑(R ^ 2) : ℂ)
  obtain ⟨u, hu, huNorm⟩ := ellipseRealLinear_surjective_with_bound q hq
    (F.φ z / (F.c : ℂ) - F.β 0)
  have hzInv : z⁻¹ = star z / (↑(R ^ 2) : ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp only [Complex.star_def, div_eq_mul_inv, Complex.ofReal_inv]
  have hdiff : ellipseRealLinear q (u - z) =
      F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹ := by
    rw [map_sub, hu]
    simp only [ellipseRealLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hzInv]
    dsimp [q]
    ring
  have ht := htail z (by rw [hz]; exact hR)
  rw [← hdiff, hz] at ht
  have hn := ellipseRealLinear_norm_lower q (u - z) hq
  have hdist : ‖u - z‖ ≤ 2 * C / R ^ 2 := by
    calc
      ‖u - z‖ ≤ 2 * ‖ellipseRealLinear q (u - z)‖ := hn
      _ ≤ 2 * (C / R ^ 2) := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 * C / R ^ 2 := by ring
  refine ⟨u, hu, ?_⟩
  calc
    |‖u‖ - R| = |‖u‖ - ‖z‖| := by rw [hz]
    _ ≤ ‖u - z‖ := abs_norm_sub_norm_le _ _
    _ ≤ 2 * C / R ^ 2 := hdist

#print axioms exteriorLevel_boundary_inverse_estimate

/-- The determinant of the real-linear ellipse map is one minus the coefficient norm squared. -/
theorem ellipseRealLinear_det (q : ℂ) :
    LinearMap.det (ellipseRealLinear q) = 1 - ‖q‖ ^ 2 := by
  have hmatrix : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (ellipseRealLinear q) = !![1 + q.re, q.im; q.im, 1 - q.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
        Complex.coe_basisOneI_repr, ellipseRealLinear, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmatrix, Matrix.det_fin_two_of,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- Complex multiplication, viewed as a real-linear map, has determinant the squared norm. -/
theorem ellipse_complex_mul_det (d : ℂ) :
    LinearMap.det (d • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = ‖d‖ ^ 2 := by
  have hmatrix : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (d • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = !![d.re, -d.im; d.im, d.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
        Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmatrix, Matrix.det_fin_two_of,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

theorem exteriorLinearEllipse_area {E : Set ℂ} (F : ExteriorMap E) {R ρ : ℝ}
    (hR : 0 < R) (hβ : ‖F.β 1‖ < R ^ 2) (hρ : 0 ≤ ρ) :
    (volume (exteriorLinearEllipse F R ρ)).toReal =
      Real.pi * F.c ^ 2 * (1 - ‖F.β 1‖ ^ 2 / R ^ 4) * ρ ^ 2 := by
  let q : ℂ := F.β 1 / (↑(R ^ 2) : ℂ)
  let L : ℂ →ₗ[ℝ] ℂ :=
    ((F.c : ℂ) • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp (ellipseRealLinear q)
  have hq : ‖q‖ < 1 := exteriorLinearEllipse_coeff_norm_lt_one F hR hβ
  have hq0 : 0 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  have hdet : LinearMap.det L = F.c ^ 2 * (1 - ‖q‖ ^ 2) := by
    simp [L, LinearMap.det_comp, ellipseRealLinear_det]
  have hdet0 : 0 ≤ LinearMap.det L := by rw [hdet]; positivity
  have himage : exteriorLinearEllipse F R ρ =
      (fun z : ℂ => (F.c : ℂ) * F.β 0 + z) '' (L '' Metric.closedBall 0 ρ) := by
    unfold exteriorLinearEllipse
    rw [Set.image_image]
    congr 1
    funext z
    simp [L, ellipseRealLinear, q, mul_add, add_assoc]
  have hnorm : ‖q‖ ^ 2 = ‖F.β 1‖ ^ 2 / R ^ 4 := by
    simp [q, Complex.norm_real, Real.norm_eq_abs, div_pow]
    ring
  rw [himage, image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, Complex.volume_closedBall,
    abs_of_nonneg hdet0, hdet]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg F.c) hq0)]
  simp [hρ, hnorm]
  ring

/-- The fixed center of the comparison ellipses belongs to all sufficiently large levels. -/
theorem exteriorLevel_ellipse_center_eventually {E : Set ℂ} (F : ExteriorMap E) :
    ∀ᶠ R : ℝ in atTop, (F.c : ℂ) * F.β 0 ∈ exteriorLevel F R := by
  obtain ⟨M, hM⟩ := exteriorMap_large_preimage_bound F
  filter_upwards [eventually_ge_atTop (max 2 (‖(F.c : ℂ) * F.β 0‖ / F.c + M + 1))] with R hR
  change (F.c : ℂ) * F.β 0 ∉ F.φ '' {z : ℂ | R < ‖z‖}
  rintro ⟨z, hz, hφ⟩
  change R < ‖z‖ at hz
  have hz2 : 2 ≤ ‖z‖ := by
    exact le_trans (le_max_left _ _) (le_trans hR hz.le)
  have hzbound := hM z hz2
  rw [hφ] at hzbound
  have hRbound := le_trans (le_max_right (2 : ℝ) _) hR
  linarith

/-- The conjugate coefficient is eventually at most one half. -/
theorem exteriorLinearEllipse_coeff_eventually_small {E : Set ℂ} (F : ExteriorMap E) :
    ∀ᶠ R : ℝ in atTop, ‖F.β 1 / (↑(R ^ 2) : ℂ)‖ ≤ 1 / 2 := by
  have ht : Tendsto (fun R : ℝ => ‖F.β 1‖ / R ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.pow 2).const_mul ‖F.β 1‖
    simpa [div_eq_mul_inv, inv_pow] using h
  filter_upwards [ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop (1 : ℝ)] with R hR hR1
  have hR0 : 0 < R := by linarith
  simpa [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hR0)] using hR.le

/-- A preconnected set disjoint from the frontier of a closed set lies on one side. -/
theorem preconnected_avoiding_closed_frontier {K S : Set ℂ} (hK : IsClosed K)
    (hS : IsPreconnected S) (havoid : Disjoint S (frontier K)) :
    S ⊆ K ∨ S ⊆ Kᶜ := by
  have hdis : Disjoint (interior K) Kᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hx' (interior_subset hx)
  have hsub : S ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hnot
      have hf : x ∈ frontier K := (mem_frontier_iff_notMem_interior hxK).2 hnot
      exact Set.disjoint_left.mp havoid hx hf
    · exact Or.inr hxK
  obtain h | h := hS.subset_or_subset isOpen_interior hK.isOpen_compl hdis hsub
  · exact Or.inl (h.trans interior_subset)
  · exact Or.inr h


end RigidityBubbles

#print axioms RigidityBubbles.exteriorLinearEllipse_area
#print axioms RigidityBubbles.exteriorLinearEllipse_coeff_norm_lt_one
#print axioms RigidityBubbles.ellipseRealLinear_det
#print axioms RigidityBubbles.ellipse_complex_mul_det
#print axioms RigidityBubbles.exteriorLevel_ellipse_center_eventually
#print axioms RigidityBubbles.exteriorLinearEllipse_coeff_eventually_small
#print axioms RigidityBubbles.preconnected_avoiding_closed_frontier
