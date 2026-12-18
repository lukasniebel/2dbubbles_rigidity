module

public import RigidityBubbles.Branches.BranchExterior
public import RigidityBubbles.Geometry.UnitCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Arc length for a conformal image of the unit circle

Integrate the positive periodic speed on the entire real line. Its inverse
changes from arc length to angle, including at the join of two periods.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Speed in the angular parameter. -/
def cwSpeed (f : ℂ → ℂ) (t : ℝ) := ‖deriv f (unitCircleCurve t)‖

/-- Signed arc length measured from angle zero. -/
def cwArc (f : ℂ → ℂ) (t : ℝ) := ∫ x in (0 : ℝ)..t, cwSpeed f x

/-- Full length of the image circle. -/
def cwLength (f : ℂ → ℂ) := cwArc f (2 * Real.pi)

/-- Inverse change of parameter, defined on all of the real line. -/
def cwAngle (f : ℂ → ℂ) := Function.invFun (cwArc f)

/-- Circle point corresponding to arc length `s` on the image curve. -/
def cwPoint (f : ℂ → ℂ) (s : ℝ) := unitCircleCurve (cwAngle f s)

/-- Boundary of the image in arc length. -/
def cwCurve (f : ℂ → ℂ) (s : ℝ) := f (cwPoint f s)

variable {f : ℂ → ℂ}

/-- The angular speed is continuous and strictly positive. -/
theorem CWRegular.speed (hf : CWRegular f) :
    Continuous (cwSpeed f) ∧ ∀ t, 0 < cwSpeed f t := by
  have hm (t : ℝ) : 1 ≤ ‖unitCircleCurve t‖ := by simp [unitCircleCurve]
  refine ⟨continuous_iff_continuousAt.mpr (fun t => ?_), fun t =>
    norm_pos_iff.mpr (hf.regular _ (hm t))⟩
  exact ((hf.analytic _ (hm t)).deriv.continuousAt.comp
    unitCircleCurve_C1.continuous.continuousAt).norm

/-- The fundamental theorem of calculus gives the derivative of signed length. -/
theorem CWRegular.arc_deriv (hf : CWRegular f) (t : ℝ) :
    HasDerivAt (cwArc f) (cwSpeed f t) t := by
  have hc := hf.speed.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- The length coordinate strictly increases. -/
theorem CWRegular.arc_strictMono (hf : CWRegular f) : StrictMono (cwArc f) := by
  exact strictMono_of_hasDerivAt_pos hf.arc_deriv hf.speed.2

/-- Translation through a full angle adds the same length at every starting point. -/
theorem CWRegular.arc_shift (hf : CWRegular f) (t : ℝ) :
    cwArc f (t + 2 * Real.pi) = cwArc f t + cwLength f := by
  have hp : Function.Periodic (cwSpeed f) (2 * Real.pi) := by
    intro x
    rw [cwSpeed, unitCircleCurve_periodic, cwSpeed]
  simpa only [cwArc, cwLength, zero_add] using
    hp.intervalIntegral_add_eq_add 0 t hf.speed.1.intervalIntegrable

/-- A full turn has strictly positive length. -/
theorem CWRegular.length_pos (hf : CWRegular f) : 0 < cwLength f := by
  simpa only [cwLength, cwArc, intervalIntegral.integral_same] using
    hf.arc_strictMono Real.two_pi_pos

/-- The primitive of a positive continuous periodic function runs from `-∞` to `+∞`. -/
theorem CWRegular.arc_surjective (hf : CWRegular f) : Function.Surjective (cwArc f) := by
  have hp : Function.Periodic (cwSpeed f) (2 * Real.pi) := by
    intro x
    rw [cwSpeed, unitCircleCurve_periodic, cwSpeed]
  have hc : Continuous (cwArc f) :=
    continuous_iff_continuousAt.mpr fun t => (hf.arc_deriv t).continuousAt
  exact hc.surjective (hp.tendsto_atTop_intervalIntegral_of_pos hf.length_pos Real.two_pi_pos)
    (hp.tendsto_atBot_intervalIntegral_of_pos hf.length_pos Real.two_pi_pos)

/-- Differentiation of the global inverse, including period endpoints. -/
theorem CWRegular.angle_deriv (hf : CWRegular f) (s : ℝ) :
    HasDerivAt (cwAngle f) ‖deriv f (cwPoint f s)‖⁻¹ s := by
  have hi : Function.RightInverse (cwAngle f) (cwArc f) :=
    Function.rightInverse_invFun hf.arc_surjective
  have hm : Monotone (cwAngle f) := by
    intro a b hab
    apply hf.arc_strictMono.le_iff_le.mp
    rwa [hi, hi]
  have hsurj : Function.Surjective (cwAngle f) :=
    (Function.leftInverse_invFun hf.arc_strictMono.injective).surjective
  exact (hf.arc_deriv (cwAngle f s)).of_local_left_inverse
    (hm.continuous_of_surjective hsurj).continuousAt (hf.speed.2 _).ne'
    (Filter.Eventually.of_forall hi)

/-- The arc-length parameter still runs through the whole circle. -/
theorem CWRegular.curve_range (hf : CWRegular f) :
    Set.range (cwCurve f) = f '' Metric.sphere (0 : ℂ) 1 := by
  have hsurj : Function.Surjective (cwAngle f) :=
    (Function.leftInverse_invFun hf.arc_strictMono.injective).surjective
  change Set.range ((f ∘ unitCircleCurve) ∘ cwAngle f) = _
  rw [hsurj.range_comp, Set.range_comp, unitCircleCurve, range_circleMap, abs_one]

/-- Adding one full length does not change the point of the curve. -/
theorem CWRegular.curve_periodic (hf : CWRegular f) (s : ℝ) :
    cwCurve f (s + cwLength f) = cwCurve f s := by
  have hi : Function.RightInverse (cwAngle f) (cwArc f) :=
    Function.rightInverse_invFun hf.arc_surjective
  have h : cwAngle f (s + cwLength f) = cwAngle f s + 2 * Real.pi := by
    apply hf.arc_strictMono.injective
    rw [hi, hf.arc_shift, hi]
  simp only [cwCurve, cwPoint, h, unitCircleCurve_periodic]

/-- A half-open period of the arc-length parametrisation is simple. -/
theorem CWRegular.curve_simple (hf : CWRegular f) :
    Set.InjOn (cwCurve f) (Set.Ico 0 (cwLength f)) := by
  have hi : Function.RightInverse (cwAngle f) (cwArc f) :=
    Function.rightInverse_invFun hf.arc_surjective
  have hm : Set.MapsTo (cwAngle f) (Set.Ico 0 (cwLength f)) (Set.Ico 0 (2 * Real.pi)) := by
    intro t ht
    refine ⟨hf.arc_strictMono.le_iff_le.mp ?_, hf.arc_strictMono.lt_iff_lt.mp ?_⟩
    · rw [hi, show cwArc f 0 = 0 from intervalIntegral.integral_same]
      exact ht.1
    · rw [hi]
      exact ht.2
  have hj : Set.InjOn (cwPoint f) (Set.Ico 0 (cwLength f)) :=
    unitCircleCurve_simple.comp hi.injective.injOn hm
  apply hf.injective.comp hj
  intro t _
  simp [cwPoint, unitCircleCurve]

/-- Each point of the lifted arc-length path is a unit complex number. -/
theorem cwPoint_norm (f : ℂ → ℂ) (s : ℝ) : ‖cwPoint f s‖ = 1 := by
  simp [cwPoint, unitCircleCurve]

end RigidityBubbles
