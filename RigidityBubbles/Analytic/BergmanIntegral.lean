module

public import RigidityBubbles.Analytic.CoefficientBasics
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Radial integration for the Bergman norm

This module contains the polar-coordinate and monomial integral steps for
Lemma 5.4 (`lem:hardy-bergman-estimate`). The main declarations are
`bergmanA2Sq_eq_radialMean_integral` and `radial_coeffSqSum_integral`.
Their extended nonnegative integrals retain infinite norms explicitly.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace RigidityBubbles

/-- The zero extension of an analytic disk function is measurable. -/
private theorem measurable_disk_extension {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) : Measurable (unitDisk.indicator f) := by
  classical
  have hs : MeasurableSet unitDisk := by
    exact (isOpen_lt continuous_norm continuous_const).measurableSet
  have hEq : unitDisk.indicator f = unitDisk.piecewise f (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ unitDisk
    · rw [Set.indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.indicator_of_notMem hz, Set.piecewise_eq_of_notMem _ _ _ hz]
  rw [hEq]
  exact hf.continuousOn.measurable_piecewise continuousOn_const hs

/-- A periodic nonnegative function has the same lower integral on any period. -/
private theorem periodic_lintegral_Ioc (T : ℝ) [Fact (0 < T)]
    (g : ℝ → ℝ≥0∞) (hg : Function.Periodic g T) (a b : ℝ) :
    (∫⁻ t in Set.Ioc a (a + T), g t) = ∫⁻ t in Set.Ioc b (b + T), g t := by
  calc
    (∫⁻ t in Set.Ioc a (a + T), g t) =
        ∫⁻ t in Set.Ioc a (a + T), hg.lift (t : AddCircle T) := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro t ht
          exact (Function.Periodic.lift_coe hg t).symm
    _ = ∫⁻ t : AddCircle T, hg.lift t := AddCircle.lintegral_preimage T a hg.lift
    _ = ∫⁻ t in Set.Ioc b (b + T), hg.lift (t : AddCircle T) :=
      (AddCircle.lintegral_preimage T b hg.lift).symm
    _ = ∫⁻ t in Set.Ioc b (b + T), g t := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro t ht
          exact Function.Periodic.lift_coe hg t

/-- Angular means do not depend on the choice of a full period. -/
private theorem angular_lintegral_shift (f : ℂ → ℂ) (r : ℝ) :
    (∫⁻ t in Set.Ioc (-Real.pi) Real.pi,
      ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2)) =
    ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2) := by
  let g : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2)
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro t
    dsimp [g]
    have h := Complex.exp_mul_I_periodic (t : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add] at h ⊢
    rw [h]
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hleft : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [hleft, zero_add, g] using
    periodic_lintegral_Ioc (2 * Real.pi) g hg (-Real.pi) 0

/-- Polar integration converts normalized disk measure to radial means. -/
theorem bergmanA2Sq_eq_radialMean_integral {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) :
    bergmanA2Sq f = ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * radialMean 2 f r := by
  classical
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖unitDisk.indicator f z‖ ^ 2)
  let R := Set.Ioo (0 : ℝ) 1
  let S := Set.Ioi (0 : ℝ)
  let A := Set.Ioo (-Real.pi) Real.pi
  let k : ℝ≥0∞ := ENNReal.ofReal (1 / Real.pi)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => k * F p
  have hs : MeasurableSet unitDisk :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_disk_extension hf).norm.pow_const 2)
  have hsymm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) :=
      funext Complex.polarCoord_symm_apply
    rw [heq]
    apply Continuous.measurable
    fun_prop
  have hF : Measurable F :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp hsymm)
  have hG : Measurable G := measurable_const.mul hF
  have hdisk : (∫⁻ z, g z) = ∫⁻ z in unitDisk, ENNReal.ofReal (‖f z‖ ^ 2) := by
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ unitDisk
    · simp [g, Set.indicator_of_mem hz]
    · simp [g, Set.indicator_of_notMem hz]
  have hpolar : (∫⁻ p in S ×ˢ A, F p) = ∫⁻ z, g z :=
    Complex.lintegral_comp_polarCoord_symm g
  have hsubset : R ×ˢ A ⊆ S ×ˢ A := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hrestrict : (∫⁻ p in S ×ˢ A, F p) = ∫⁻ p in R ×ˢ A, F p := by
    calc
      _ = ∫⁻ p in S ×ˢ A, (R ×ˢ A).indicator F p := by
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        by_cases h : p ∈ R ×ˢ A
        · rw [Set.indicator_of_mem h]
        · have hz : Complex.polarCoord.symm p ∉ unitDisk := by
            intro hz
            change ‖Complex.polarCoord.symm p‖ < 1 at hz
            rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1] at hz
            exact h ⟨⟨hp.1, hz⟩, hp.2⟩
          rw [Set.indicator_of_notMem h]
          dsimp only [F, g]
          rw [Set.indicator_of_notMem hz]
          simp
      _ = _ := by
        rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
          Set.inter_eq_left.mpr hsubset]
  have htonelli : (∫⁻ p in R ×ˢ A, G p) = ∫⁻ r in R, ∫⁻ t in A, G (r, t) :=
    setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) G hG.aemeasurable
  unfold bergmanA2Sq
  rw [← hdisk, ← hpolar, hrestrict, ← lintegral_const_mul _ hF]
  change (∫⁻ p in R ×ˢ A, G p) = _
  rw [htonelli]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hc : k * ENNReal.ofReal r = ENNReal.ofReal (2 * r) *
      ENNReal.ofReal (1 / (2 * Real.pi)) := by
    have hr0 : 0 < r := hr.1
    dsimp only [k]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    congr 1
    ring
  have hangle : (∫⁻ t in A, g (Complex.polarCoord.symm (r, t))) =
      ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2) := by
    calc
      _ = ∫⁻ t in A,
          ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        have hz : Complex.polarCoord.symm (r, t) ∈ unitDisk := by
          change ‖Complex.polarCoord.symm (r, t)‖ < 1
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          exact hr.2
        dsimp only [g]
        rw [Set.indicator_of_mem hz, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]
      _ = _ := by
        dsimp only [A]
        rw [restrict_Ioo_eq_restrict_Ioc, angular_lintegral_shift]
  calc
    (∫⁻ t in A, G (r, t)) = (k * ENNReal.ofReal r) *
        ∫⁻ t in A, g (Complex.polarCoord.symm (r, t)) := by
      simp only [G, F, ← mul_assoc]
      exact lintegral_const_mul _ (hg.comp (hsymm.comp measurable_prodMk_left))
    _ = ENNReal.ofReal (2 * r) * radialMean 2 f r := by
      rw [hc, hangle, radialMean, mul_assoc]

end RigidityBubbles
