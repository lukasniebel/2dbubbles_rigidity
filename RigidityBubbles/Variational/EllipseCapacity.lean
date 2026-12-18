module

public import RigidityBubbles.Variational.EllipseGeometry
public import RigidityBubbles.Variational.ConvexJordan
public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Geometry.JordanFill
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Logarithmic capacity of the area-preserving ellipses

Proposition 5.7 (`prop:localvar`) uses the classical capacity formula for
ellipses. Here `ellipseExteriorMap` is the two-term Laurent map with leading
coefficient `cosh t`. Its extension to the disk by the real-linear scaling
is bijective by the contraction principle. Lemma 3.1 then gives
`logCapacity_ellipse`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate NNReal

namespace RigidityBubbles

/-- Inversion outside the unit circle extends by conjugation inside. -/
private def ellipseReflection (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then conj z else z⁻¹

/-- Inversion does not increase the distance between exterior points. -/
private theorem ellipse_inv_dist {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    dist x⁻¹ y⁻¹ ≤ dist x y := by
  have hx0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hx).ne'
  have hy0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hy).ne'
  rw [dist_eq_norm, inv_sub_inv hx0 hy0, norm_div, norm_mul, norm_sub_rev,
    dist_eq_norm]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

/-- The extended reflection does not increase distances across the circle. -/
private theorem ellipse_mixed_dist {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) :
    dist (conj x) y⁻¹ ≤ dist x y := by
  obtain ⟨z, hz, hz1⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) continuous_norm.continuousOn
    (show (1 : ℝ) ∈ Set.Icc ‖x‖ ‖y‖ from ⟨hx, hy⟩)
  calc
    dist (conj x) y⁻¹ ≤ dist (conj x) z⁻¹ + dist z⁻¹ y⁻¹ := dist_triangle _ _ _
    _ ≤ dist x z + dist z y := by
      have hdist : dist (conj x) z⁻¹ = dist x z := by
        rw [Complex.inv_eq_conj hz1, Complex.dist_conj_conj]
      rw [hdist]
      exact add_le_add le_rfl (ellipse_inv_dist hz1.ge hy)
    _ = dist x y := dist_add_dist_of_mem_segment hz

/-- The extended reflection is nonexpansive on the whole plane. -/
private theorem ellipseReflection_dist (x y : ℂ) :
    dist (ellipseReflection x) (ellipseReflection y) ≤ dist x y := by
  unfold ellipseReflection
  split_ifs with hx hy hy
  · exact (Complex.dist_conj_conj _ _).le
  · exact ellipse_mixed_dist hx (le_of_not_ge hy)
  · rw [dist_comm, dist_comm x y]
    exact ellipse_mixed_dist hy (le_of_not_ge hx)
  · exact ellipse_inv_dist (le_of_not_ge hx) (le_of_not_ge hy)

/-- Extending the Laurent map by real-linear scaling gives a bijection of the plane. -/
private theorem ellipse_extension_bijective (t : ℝ) :
    Function.Bijective (fun z : ℂ => (Real.cosh t : ℂ) * z +
      (Real.sinh t : ℂ) * ellipseReflection z) := by
  have hc := Real.cosh_pos t
  have hs : |Real.sinh t| < Real.cosh t := by
    refine abs_lt.mpr ⟨?_, Real.sinh_lt_cosh t⟩
    linarith only [Real.cosh_add_sinh t, Real.exp_pos t]
  let K : ℝ≥0 := ⟨|Real.sinh t| / Real.cosh t, by positivity⟩
  rw [Function.bijective_iff_existsUnique]
  intro w
  let f : ℂ → ℂ := fun z =>
    (w - (Real.sinh t : ℂ) * ellipseReflection z) / (Real.cosh t : ℂ)
  have hf : ContractingWith K f := by
    refine ⟨NNReal.coe_lt_coe.mp ((div_lt_one hc).mpr hs), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x) (f y) ≤ |Real.sinh t| / Real.cosh t * dist x y
    unfold f
    rw [dist_eq_norm, ← sub_div, norm_div, ← dist_eq_norm, dist_sub_left,
      dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ellipseReflection_dist x y) (abs_nonneg _)) hc.le
  have hfix (z : ℂ) : Function.IsFixedPt f z ↔
      (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * ellipseReflection z = w := by
    change (w - (Real.sinh t : ℂ) * ellipseReflection z) / (Real.cosh t : ℂ) = z ↔ _
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hc.ne')]
    constructor <;> intro h <;> linear_combination -h
  refine ⟨hf.fixedPoint f, (hfix _).mp hf.fixedPoint_isFixedPt, ?_⟩
  intro z hz
  exact hf.fixedPoint_unique' ((hfix z).mpr hz) hf.fixedPoint_isFixedPt

/-- The two-term Laurent map bijects the exteriors of the disk and the ellipse. -/
theorem ellipse_laurent_bijOn (t : ℝ) :
    Set.BijOn (fun z : ℂ => (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * z⁻¹)
      exteriorDisk (ellipse t)ᶜ := by
  let g : ℂ → ℂ := fun z => (Real.cosh t : ℂ) * z +
    (Real.sinh t : ℂ) * ellipseReflection z
  have hg : Function.Bijective g := ellipse_extension_bijective t
  have him : g '' unitClosedDisk = ellipse t := by
    rw [ellipse_eq_image_unitClosedDisk]
    apply Set.image_congr
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      simpa [unitClosedDisk, Metric.mem_closedBall, dist_zero_right] using hz
    have hg' : g z = (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * conj z := by
      simp only [g, ellipseReflection, hz1, ↓reduceIte]
    rw [hg']
    apply Complex.ext
    · change _ = Real.exp t * z.re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, ← Real.cosh_add_sinh]
      ring
    · change _ = Real.exp (-t) * z.im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_im, ← Real.cosh_sub_sinh]
      ring
  have hb : Set.BijOn g unitClosedDisk (ellipse t) := by
    rw [← him]
    exact hg.1.bijOn_image
  have hD : exteriorDisk = unitClosedDiskᶜ := by
    ext z
    simp [exteriorDisk, unitClosedDisk, Metric.mem_closedBall, dist_zero_right, not_le]
  have hbc := hb.compl hg
  rw [← hD] at hbc
  apply hbc.congr
  intro z hz
  simp [g, ellipseReflection, not_le.mpr (show 1 < ‖z‖ from hz)]

/-- The normalized exterior map of the ellipse in Proposition 5.7. -/
def ellipseExteriorMap (t : ℝ) : ExteriorMap (ellipse t) where
  φ z := (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * z⁻¹
  c := Real.cosh t
  β n := if n = 1 then (Real.sinh t : ℂ) / (Real.cosh t : ℂ) else 0
  analytic := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (lt_trans zero_lt_one
      (show 1 < ‖z‖ from hz)).ne'
    exact (analyticAt_const.mul analyticAt_id).add
      (analyticAt_const.mul (analyticAt_id.inv hz0))
  bijective := ellipse_laurent_bijOn t
  positive := Real.cosh_pos t
  laurent := by
    intro z _
    have hc : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
    convert hasSum_single 0 (fun n hn => ?_) using 1
    · simp only [zero_add, ↓reduceIte, pow_one, zero_ne_one, sub_zero]
      field_simp
      ring
    · simp [hn]

/-- The logarithmic capacity is the arithmetic mean of the two semiaxes. -/
theorem logCapacity_ellipse (t : ℝ) :
    logCapacity (ellipse t) = ENNReal.ofReal (Real.cosh t) := by
  exact (exterior_area _ (ellipse_admissible t).toJordanAreaAdmissible.toFilledRectifiableJordanSet
    (ellipseExteriorMap t)).1

#print axioms ellipseExteriorMap
#print axioms logCapacity_ellipse

end RigidityBubbles
