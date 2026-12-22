module

public import RigidityBubbles.Geometry.Minkowski
public import RigidityBubbles.Geometry.Pohozaev

/-! # The pressure formula

The formula (2.6) `eq:lambda-global-three`, `λ = P / (2π) - We / 2`, for every
solution of the free-boundary problem. As in the paper, the jump condition is
multiplied by `x · n` and integrated, and Lemmas 2.2 and 2.3 evaluate the
integrals.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The pressure formula (2.6) `eq:lambda-global-three`. -/
theorem BubbleSolution.pressure_formula (b : BubbleSolution) :
    b.pressure = b.domain.length / (2 * Real.pi) - b.weber / 2 := by
  let S := fun t => planarDot (b.domain.curve t) (b.domain.normal t)
  obtain ⟨hInt, hflux⟩ := b.pohozaev_flux
  obtain ⟨ha, hk⟩ := minkowski_identities b
  unfold boundaryIntegral at ha hk
  unfold boundaryFluxIntegral boundaryIntegral at hflux
  have hs : IntervalIntegrable S volume 0 b.domain.length := by
    by_contra h
    exact Real.two_pi_pos.ne (by rw [← ha]; exact (intervalIntegral.integral_undef h).symm)
  have heq : b.domain.length = b.pressure * (2 * Real.pi) + b.weber / 2 * (2 * Real.pi) := by
    calc
      b.domain.length = ∫ t in 0..b.domain.length, b.curvature t * S t := hk.symm
      _ = ∫ t in 0..b.domain.length,
          b.pressure * S t + b.weber / 2 * (S t * b.normalDerivative t ^ 2) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [b.jump_ae] with t ht _
        rw [← ht]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hs.const_mul _) (hInt.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [show (∫ t in 0..b.domain.length, S t) = 2 * Real.pi from ha, hflux]
  have hdiv : b.pressure + b.weber / 2 = b.domain.length / (2 * Real.pi) :=
    (eq_div_iff Real.two_pi_pos.ne').mpr (by rw [add_mul]; exact heq.symm)
  linarith

end RigidityBubbles
