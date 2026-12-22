module

public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Conformal.ExteriorAreaLeaves
public import RigidityBubbles.Conformal.HardyPerimeter
public import RigidityBubbles.Conformal.HardyCoefficientLeaves
public import RigidityBubbles.Analytic.Coefficients
public import RigidityBubbles.Potential.Perimeter

/-! # The perimeter–Hardy bridge

The coefficient function and the area and perimeter identities of Lemma 5.3
(`lem:perimeter-hardy`). The membership `1 - q ∈ H¹` comes from the reciprocal map
`f z = 1 / Φ (1 / z)` in `RigidityBubbles.Conformal.HardyReciprocal`, and the boundary
speed from `RigidityBubbles.Conformal.HardyTrace`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- Lemma 5.3: the coefficient function, normalized area, and perimeter identities.
The proof uses `exterior_perimeter_hardy_of_square` to identify the
normalised De Giorgi perimeter with the Hardy norm. -/
theorem perimeter_hardy (E : Set ℂ) (hE : FilledRectifiableJordanSet E)
    (harea : (volume E).toReal = Real.pi) (hzero : (0 : ℂ) ∈ interior E)
    (F : ExteriorMap E) :
    (∀ z ∈ unitDisk, Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℂ) * F.β (n + 1) * z ^ (n + 2))) ∧
    AnalyticOnNhd ℂ (exteriorCoefficientFunction F) unitDisk ∧
    exteriorCoefficientFunction F 0 = 0 ∧
    deriv (exteriorCoefficientFunction F) 0 = 0 ∧
    (∀ z ∈ unitDisk, 1 - exteriorCoefficientFunction F z ≠ 0) ∧
    MemHardyH1 (fun z => 1 - exteriorCoefficientFunction F z) ∧
    MemBergmanA2 (quadraticQuotient (exteriorCoefficientFunction F)) ∧
    deGiorgiPerimeter E < ⊤ ∧
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (bergmanA2Sq (quadraticQuotient (exteriorCoefficientFunction F))).toReal =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) =
      1 - (volume E).toReal / (Real.pi * F.c ^ 2) ∧
    (deGiorgiPerimeter E).toReal / (2 * Real.pi * F.c) =
      (hardyH1 (fun z => 1 - exteriorCoefficientFunction F z)).toReal := by
  obtain ⟨D, hD, hderiv⟩ := exteriorDerivative_diskSeries F
  obtain ⟨hq, hq0, hq1, hqz⟩ := exteriorCoefficientFunction_analytic_data F hD hderiv
  obtain ⟨g, hg, _, _, hsq⟩ :=
    exists_normalized_disk_square_root (exteriorCoefficientFunction F) hq hq0 hq1 hqz
  have hA : AnalyticOnNhd ℂ (fun z => 1 - exteriorCoefficientFunction F z) unitDisk :=
    analyticOnNhd_const.sub hq
  obtain ⟨hH, hP, hnorm⟩ := exterior_perimeter_hardy_of_square hE hzero F
    hA hg hsq (exteriorDerivative_eq_one_sub_coeff F hD hderiv)
  obtain ⟨hs, hareaEq⟩ := exterior_weighted_coeff_area E hE F
  rw [harea] at hareaEq ⊢
  obtain ⟨hB, hBnorm⟩ := exteriorCoefficientFunction_bergman F
    (exteriorCoefficientFunction_quotient_diskSeries F hD) hs
  exact ⟨fun z hz => (exteriorCoefficientFunction_hasSum F hD hz).summable,
    hq, hq0, hq1, hqz, hH, hB, hP, hs, hBnorm, hareaEq, hnorm⟩

end RigidityBubbles
