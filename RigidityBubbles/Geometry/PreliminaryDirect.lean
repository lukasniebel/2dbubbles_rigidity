module

public import RigidityBubbles.Main
public import RigidityBubbles.Conformal.RigidityEnergy
public import RigidityBubbles.Geometry.IsoperimetricDomain

/-! # Proposition 2.1 along the manuscript's route

This module proves Proposition 2.1 (`prop:globalWe2`) by the argument of
Section 2 of the manuscript, independently of Theorem 1.1:

* the flux identity (2.2) `eq:fluxL1`, `∫_S ∂ₙψ dℋ¹ = 2π`;
* the total curvature `∫_S κ dℋ¹ = 2π` and the integrated jump law (2.3) `eq:jumpGB`;
* the pressure formula (2.6) `eq:lambda-global-three` from Lemmas 2.2 and 2.3;
* the second flux identity (2.7) `eq:fluxL2`;
* the Cauchy–Schwarz inequality `∫(∂ₙψ)² ≥ 4π²/L`, the factorisation of the
  resulting gap, and the sharp isoperimetric inequality.

The flux and total curvature identities are obtained here by changing
variables to the exterior conformal angle: there the normal derivative is the
reciprocal boundary speed, and curvature times speed is one plus the derivative
of a periodic phase. This replaces the divergence theorem and the
Gauss–Bonnet (rotation index) theorem cited in the manuscript. The Laurent
coefficients, the square root of the derivative and the gap estimate of
Theorem 1.1 are not used.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace RigidityBubbles

section ArcCoordinate

variable {D : JordanInterior} {F : ExteriorMap (closure D.interior)}
  {tr : RigidityExteriorTrace D F}

/-- The arc-length coordinate is continuous. -/
theorem RigidityArcCoordinate.continuous_s (coord : RigidityArcCoordinate tr) :
    Continuous coord.s :=
  continuous_iff_continuousAt.2 fun t => (coord.s_deriv t).continuousAt

/-- The arc-length coordinate is strictly increasing. -/
theorem RigidityArcCoordinate.strictMono_s (coord : RigidityArcCoordinate tr) :
    StrictMono coord.s :=
  strictMono_of_deriv_pos fun t => by
    rw [(coord.s_deriv t).deriv]
    exact (rigidity_speed_regular tr).2 t

/-- Advancing the angle by `n` periods advances arc length by `n` lengths. -/
theorem RigidityArcCoordinate.s_add_nat (coord : RigidityArcCoordinate tr) (t : ℝ) (n : ℕ) :
    coord.s (t + n * (2 * Real.pi)) = coord.s t + n * D.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := coord.s_period (t + n * (2 * Real.pi))
      have he : t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          t + n * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [he, h, ih]
      push_cast
      ring

/-- Going back by `n` angular periods goes back by `n` lengths. -/
theorem RigidityArcCoordinate.s_sub_nat (coord : RigidityArcCoordinate tr) (t : ℝ) (n : ℕ) :
    coord.s (t - n * (2 * Real.pi)) = coord.s t - n * D.length := by
  have h := coord.s_add_nat (t - n * (2 * Real.pi)) n
  rw [sub_add_cancel] at h
  linarith

/-- The arc-length coordinate is onto. -/
theorem RigidityArcCoordinate.surjective_s (coord : RigidityArcCoordinate tr) :
    Function.Surjective coord.s := by
  intro y
  have hL := D.length_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (|y - coord.s 0| / D.length)
  have h : |y - coord.s 0| ≤ n * D.length := by rwa [div_le_iff₀ hL] at hn
  have hlo : coord.s (0 - n * (2 * Real.pi)) ≤ y := by
    rw [coord.s_sub_nat]
    linarith [neg_abs_le (y - coord.s 0)]
  have hhi : y ≤ coord.s (0 + n * (2 * Real.pi)) := by
    rw [coord.s_add_nat]
    linarith [le_abs_self (y - coord.s 0)]
  have hle : (0 : ℝ) - n * (2 * Real.pi) ≤ 0 + n * (2 * Real.pi) := by
    have : (0 : ℝ) ≤ n * (2 * Real.pi) := by positivity
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle coord.continuous_s.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- One angular period starting at an angle of zero arc length covers one
arc-length period. -/
theorem RigidityArcCoordinate.image_Ioc (coord : RigidityArcCoordinate tr) {t₀ : ℝ}
    (h₀ : coord.s t₀ = 0) :
    coord.s '' Ioc t₀ (t₀ + 2 * Real.pi) = Ioc 0 D.length := by
  let e := coord.strictMono_s.orderIsoOfSurjective coord.s coord.surjective_s
  have he : ⇑e = coord.s := rfl
  have h1 : coord.s (t₀ + 2 * Real.pi) = D.length := by
    rw [coord.s_period, h₀, zero_add]
  rw [← he, e.image_Ioc, he, h₀, h1]

/-- Change of variables from arc length to the conformal angle, for an
arbitrary real function, including integrability. -/
theorem RigidityArcCoordinate.integral_change (coord : RigidityArcCoordinate tr) {t₀ : ℝ}
    (h₀ : coord.s t₀ = 0) (f : ℝ → ℝ) :
    (IntervalIntegrable f volume 0 D.length ↔
      IntegrableOn (fun t => rigidityBoundarySpeed tr t * f (coord.s t))
        (Ioc t₀ (t₀ + 2 * Real.pi))) ∧
    (∫ s in 0..D.length, f s) =
      ∫ t in Ioc t₀ (t₀ + 2 * Real.pi), rigidityBoundarySpeed tr t * f (coord.s t) := by
  have hL := D.length_pos
  have hd : ∀ x ∈ Ioc t₀ (t₀ + 2 * Real.pi),
      HasDerivWithinAt coord.s (rigidityBoundarySpeed tr x) (Ioc t₀ (t₀ + 2 * Real.pi)) x :=
    fun x _ => (coord.s_deriv x).hasDerivWithinAt
  have hinj : InjOn coord.s (Ioc t₀ (t₀ + 2 * Real.pi)) := coord.strictMono_s.injective.injOn
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hinj f
  have hci := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd hinj f
  rw [coord.image_Ioc h₀] at hcv hci
  have habs : (fun x => |rigidityBoundarySpeed tr x| • f (coord.s x)) =
      fun x => rigidityBoundarySpeed tr x * f (coord.s x) := by
    funext x
    rw [abs_of_pos ((rigidity_speed_regular tr).2 x), smul_eq_mul]
  rw [habs] at hcv hci
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).trans hci,
    (intervalIntegral.integral_of_le hL.le).trans hcv⟩

end ArcCoordinate

/-- The boundary phase is `2π`-periodic in the exterior angle. -/
theorem rigidityBoundaryPhase_periodic (L : ℂ → ℂ) :
    Function.Periodic (rigidityBoundaryPhase L) (2 * Real.pi) := by
  intro t
  unfold rigidityBoundaryPhase rigidityRadialPoint hardyCirclePoint
  congr 3
  have h : ((-(t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      ((-t : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_periodic.sub_eq]

/-- The common boundary data of a solution: an exterior map, its boundary
trace, the arc coordinate, and the reciprocal-speed normal derivative. -/
theorem BubbleSolution.exists_boundary_data (b : BubbleSolution) :
    ∃ (F : ExteriorMap (closure b.domain.interior)) (tr : RigidityExteriorTrace b.domain F)
      (coord : RigidityArcCoordinate tr) (t₀ : ℝ), coord.s t₀ = 0 ∧
      ∀ᵐ t ∂(volume : Measure ℝ),
        b.normalDerivative (coord.s t) = (rigidityBoundarySpeed tr t)⁻¹ := by
  obtain ⟨F⟩ := exteriorMap_exists _ b.domain.filled_rectifiable_closure
  obtain ⟨tr⟩ := rigidity_exterior_trace_exists b.domain F
  obtain ⟨coord⟩ := rigidity_arc_coordinate_exists tr
  obtain ⟨t₀, h₀⟩ := coord.surjective_s 0
  exact ⟨F, tr, coord, t₀, h₀,
    rigidity_pullback_normal_derivative b coord (rigidity_pullback_potential b tr)⟩

/-- The flux identity (2.2) `eq:fluxL1`: the normal derivative is integrable
over one period and integrates to `2π`. -/
theorem BubbleSolution.normal_flux (b : BubbleSolution) :
    IntervalIntegrable b.normalDerivative volume 0 b.domain.length ∧
      ∫ s in 0..b.domain.length, b.normalDerivative s = 2 * Real.pi := by
  obtain ⟨F, tr, coord, t₀, h₀, hq⟩ := b.exists_boundary_data
  obtain ⟨hI, hE⟩ := coord.integral_change h₀ b.normalDerivative
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      rigidityBoundarySpeed tr t * b.normalDerivative (coord.s t) = 1 := by
    filter_upwards [hq] with t ht
    rw [ht, mul_inv_cancel₀ ((rigidity_speed_regular tr).2 t).ne']
  have hae' := ae_restrict_of_ae (s := Ioc t₀ (t₀ + 2 * Real.pi)) hae
  refine ⟨hI.2 ?_, ?_⟩
  · exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr_fun_ae
      (Filter.EventuallyEq.symm hae')
  · rw [hE, integral_congr_ae hae', setIntegral_const, Real.volume_real_Ioc_of_le
      (by linarith [Real.pi_pos])]
    simp

/-- The squared normal derivative is integrable over one period. -/
theorem BubbleSolution.normal_flux_sq_integrable (b : BubbleSolution) :
    IntervalIntegrable (fun s => b.normalDerivative s ^ 2) volume 0 b.domain.length := by
  obtain ⟨F, tr, coord, t₀, h₀, hq⟩ := b.exists_boundary_data
  obtain ⟨hc, hv⟩ := rigidity_speed_regular tr
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      rigidityBoundarySpeed tr t * b.normalDerivative (coord.s t) ^ 2 =
        (rigidityBoundarySpeed tr t)⁻¹ := by
    filter_upwards [hq] with t ht
    have hne := (hv t).ne'
    rw [ht]
    field_simp
  refine ((coord.integral_change h₀ _).1).2 ?_
  exact ((hc.inv₀ fun t => (hv t).ne').integrableOn_Ioc).congr_fun_ae
    (Filter.EventuallyEq.symm (ae_restrict_of_ae hae))

/-- Total curvature of the boundary of a solution is `2π`. This is the
Gauss–Bonnet identity used in (2.3) `eq:jumpGB`; here it follows from the
periodicity of the phase of the conformal derivative. -/
theorem BubbleSolution.total_curvature (b : BubbleSolution) :
    IntervalIntegrable b.curvature volume 0 b.domain.length ∧
      ∫ s in 0..b.domain.length, b.curvature s = 2 * Real.pi := by
  obtain ⟨F, tr, coord, t₀, h₀, -⟩ := b.exists_boundary_data
  obtain ⟨L, -, hLc, hExp⟩ :=
    rigidity_logarithm_exists tr.G_analytic tr.G_continuous tr.G_nonzero
  obtain ⟨hAC, hder⟩ := rigidity_phase_curvature b coord hLc hExp
  let α := rigidityBoundaryPhase L
  have hle : t₀ ≤ t₀ + 2 * Real.pi := by linarith [Real.pi_pos]
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      rigidityBoundarySpeed tr t * b.curvature (coord.s t) = deriv α t + 1 := by
    filter_upwards [hder] with t ht
    rw [ht.deriv]
    ring
  have hae' := ae_restrict_of_ae (s := Ioc t₀ (t₀ + 2 * Real.pi)) hae
  have hint : IntervalIntegrable (fun t => deriv α t + 1) volume t₀ (t₀ + 2 * Real.pi) :=
    (hAC t₀ (t₀ + 2 * Real.pi)).intervalIntegrable_deriv.add intervalIntegrable_const
  obtain ⟨hI, hE⟩ := coord.integral_change h₀ b.curvature
  refine ⟨hI.2 (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint).congr_fun_ae
    (Filter.EventuallyEq.symm hae')), ?_⟩
  rw [hE, integral_congr_ae hae', ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_add (hAC t₀ (t₀ + 2 * Real.pi)).intervalIntegrable_deriv
      intervalIntegrable_const,
    (hAC t₀ (t₀ + 2 * Real.pi)).integral_deriv_eq_sub, intervalIntegral.integral_const,
    rigidityBoundaryPhase_periodic L t₀]
  simp

/-- The integrated jump law (2.3) `eq:jumpGB`:
`−(We/2) ∫ (∂ₙψ)² + 2π = λ L`. -/
theorem BubbleSolution.integrated_jump (b : BubbleSolution) :
    -(b.weber / 2) * (∫ s in 0..b.domain.length, b.normalDerivative s ^ 2) + 2 * Real.pi =
      b.pressure * b.domain.length := by
  obtain ⟨hκI, hκ⟩ := b.total_curvature
  have hq := b.normal_flux_sq_integrable
  have hjump : (∫ s in 0..b.domain.length,
      (b.curvature s - b.weber / 2 * b.normalDerivative s ^ 2)) =
      ∫ _ in 0..b.domain.length, b.pressure := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [b.jump_ae] with s hs _
    exact hs
  rw [intervalIntegral.integral_sub hκI (hq.const_mul _), intervalIntegral.integral_const_mul,
    hκ, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hjump
  linarith

/-- The pressure formula (2.6) `eq:lambda-global-three`, from Lemmas 2.2
and 2.3: `λ = L/(2π) − We/2`. -/
theorem BubbleSolution.pressure_formula (b : BubbleSolution) :
    b.pressure = b.domain.length / (2 * Real.pi) - b.weber / 2 := by
  obtain ⟨F, tr, coord, -, -, hq⟩ := b.exists_boundary_data
  obtain ⟨hInt, -⟩ := rigidity_flux_change_of_variables b coord hq
  exact rigidity_pressure_of_flux b hInt (pohozaev_identity b)

/-- The second flux identity (2.7) `eq:fluxL2` for positive Weber number. -/
theorem BubbleSolution.second_flux (b : BubbleSolution) (hWe : 0 < b.weber) :
    (∫ s in 0..b.domain.length, b.normalDerivative s ^ 2) =
      b.domain.length - b.domain.length ^ 2 / (Real.pi * b.weber) + 4 * Real.pi / b.weber := by
  have hj := b.integrated_jump
  rw [b.pressure_formula] at hj
  have hpi := Real.pi_pos
  field_simp at hj ⊢
  linarith

/-- The Cauchy–Schwarz inequality combined with the flux identity (2.2):
`∫ (∂ₙψ)² ≥ (2π)²/L`. -/
theorem BubbleSolution.flux_cauchy_schwarz (b : BubbleSolution) :
    4 * Real.pi ^ 2 / b.domain.length ≤
      ∫ s in 0..b.domain.length, b.normalDerivative s ^ 2 := by
  obtain ⟨h1, hflux⟩ := b.normal_flux
  have h2 := b.normal_flux_sq_integrable
  have hL := b.domain.length_pos
  set m := 2 * Real.pi / b.domain.length
  have hnn : 0 ≤ ∫ s in 0..b.domain.length, (b.normalDerivative s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have hexp : (fun s => (b.normalDerivative s - m) ^ 2) =
      fun s => (b.normalDerivative s ^ 2 - (2 * m) * b.normalDerivative s) + m ^ 2 := by
    funext s
    ring
  rw [hexp, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    hflux, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
  have hm : 2 * m * (2 * Real.pi) - b.domain.length * m ^ 2 =
      4 * Real.pi ^ 2 / b.domain.length := by
    simp only [m]
    field_simp
    ring
  linarith

/-- The factorisation of the Cauchy–Schwarz gap in the proof of
Proposition 2.1. -/
theorem preliminary_gap_factorisation (P We : ℝ) (hP : P ≠ 0) (hWe : We ≠ 0) :
    P - P ^ 2 / (Real.pi * We) + 4 * Real.pi / We - 4 * Real.pi ^ 2 / P =
      (P - 2 * Real.pi) * (P + 2 * Real.pi) * (Real.pi * We - P) / (We * Real.pi * P) := by
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

/-- A noncircular solution has length strictly greater than `2π`
(sharp isoperimetric inequality with its equality case). -/
theorem BubbleSolution.two_pi_lt_length (b : BubbleSolution)
    (hnc : ¬ IsCircle (Set.range b.domain.curve)) : 2 * Real.pi < b.domain.length := by
  have harea : (MeasureTheory.volume b.domain.interior).toReal = Real.pi := by
    have h := congrArg ENNReal.toReal b.area
    simpa [planarArea, ENNReal.toReal_ofReal Real.pi_pos.le] using h
  have hle := b.domain.area_le_length_sq
  rw [harea] at hle
  have hne : 4 * Real.pi * Real.pi ≠ b.domain.length ^ 2 := by
    intro heq
    apply hnc
    apply b.domain.circle_of_area_equality
    simpa [harea] using heq
  have hstrict : 4 * Real.pi * Real.pi < b.domain.length ^ 2 := lt_of_le_of_ne hle hne
  nlinarith [Real.pi_pos, b.domain.length_pos]

/-- Proposition 2.1 (`prop:globalWe2`) by the manuscript's argument: flux,
integrated jump, pressure, Cauchy–Schwarz and sharp isoperimetry. The
Weber number zero is treated with the same integrated identities. -/
theorem preliminary_global_rigidity_direct (b : BubbleSolution)
    (hnc : ¬ IsCircle (Set.range b.domain.curve)) : 2 < b.weber := by
  have hL := b.two_pi_lt_length hnc
  have hpi := Real.pi_pos
  have hLpos := b.domain.length_pos
  rcases b.weber_nonneg.lt_or_eq with hWe | hWe
  · have hQ := b.second_flux hWe
    have hCS := b.flux_cauchy_schwarz
    have hgap : 0 ≤ (b.domain.length - 2 * Real.pi) * (b.domain.length + 2 * Real.pi) *
        (Real.pi * b.weber - b.domain.length) / (b.weber * Real.pi * b.domain.length) := by
      rw [← preliminary_gap_factorisation _ _ hLpos.ne' hWe.ne', ← hQ]
      linarith
    have hden : 0 < b.weber * Real.pi * b.domain.length := by positivity
    have hpos : 0 < (b.domain.length - 2 * Real.pi) * (b.domain.length + 2 * Real.pi) := by
      apply mul_pos <;> linarith
    have hfac : 0 ≤ Real.pi * b.weber - b.domain.length := by
      by_contra h
      replace h := not_le.mp h
      have : (b.domain.length - 2 * Real.pi) * (b.domain.length + 2 * Real.pi) *
          (Real.pi * b.weber - b.domain.length) / (b.weber * Real.pi * b.domain.length) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos h) hden
      linarith
    nlinarith
  · -- At `We = 0` the integrated jump and the pressure formula give `L = 2π`.
    exfalso
    have hj := b.integrated_jump
    rw [b.pressure_formula, ← hWe] at hj
    have hsq : b.domain.length ^ 2 = (2 * Real.pi) ^ 2 := by
      field_simp at hj
      nlinarith
    nlinarith

#print axioms preliminary_global_rigidity_direct

end RigidityBubbles
