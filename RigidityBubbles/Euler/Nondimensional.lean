module

public import RigidityBubbles.Euler.HollowVortex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Nondimensionalisation: from (1.1) to (1.2)

Section 1 of the manuscript nondimensionalises the hollow-vortex problem
(1.1) `eq:hollowvortex` with the radius `R` of the disc of equal area, the
circulation parameter `α` and the surface tension `σ > 0`: the rescaled
domain `B_in / R` has area `π`, the stream function `ψ(Rx)/α` is
`log|x| + O(1)` at infinity, and the jump equation becomes
`κ − (We/2)(∂ₙψ)² = λR/σ` with Weber number `We = ρα²/(σR)`.

`HollowVortexSolution.nondimensionalise` constructs the corresponding
`BubbleSolution` of (1.2) `eq:ofbvp`, and
`StationaryBubbleFlow.toBubbleSolution` combines it with the derivation of
(1.1) from the stationary Euler equations.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Pointwise

namespace RigidityBubbles

section Scale

variable (D : JordanInterior) {k : ℝ} (hk : 0 < k)

/-- The dilated, arc-length reparametrised boundary curve. -/
def JordanInterior.scaleCurve (k : ℝ) (s : ℝ) : ℂ := k • D.curve (s / k)

include hk in
theorem JordanInterior.scaleCurve_hasDerivAt (t : ℝ) :
    HasDerivAt (D.scaleCurve k) (deriv D.curve (t / k)) t := by
  have hγ : HasDerivAt D.curve (deriv D.curve (t / k)) (t / k) :=
    ((D.curve_C1.differentiable (by norm_num)) (t / k)).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ => s / k) (1 / k) t := (hasDerivAt_id t).div_const k
  have h : HasDerivAt (D.scaleCurve k) (k • (1 / k) • deriv D.curve (t / k)) t :=
    (hγ.scomp t hdiv).const_smul k
  rwa [smul_smul, mul_one_div_cancel hk.ne', one_smul] at h

include hk in
theorem JordanInterior.deriv_scaleCurve :
    deriv (D.scaleCurve k) = fun t => deriv D.curve (t / k) :=
  funext fun t => (D.scaleCurve_hasDerivAt hk t).deriv

/-- Dilation of a Jordan interior by `k > 0`, with the arc-length parameter rescaled. -/
def JordanInterior.scale : JordanInterior where
  interior := k • D.interior
  length := k * D.length
  curve := D.scaleCurve k
  length_pos := mul_pos hk D.length_pos
  curve_C1 := by
    unfold JordanInterior.scaleCurve
    exact (D.curve_C1.comp (contDiff_id.div_const k)).const_smul k
  tangent_lipschitz := by
    obtain ⟨C, hC, hL⟩ := D.tangent_lipschitz
    refine ⟨C / k, by positivity, fun s t => ?_⟩
    rw [D.deriv_scaleCurve hk]
    calc ‖deriv D.curve (s / k) - deriv D.curve (t / k)‖ ≤ C * |s / k - t / k| := hL _ _
      _ = C / k * |s - t| := by
        rw [← sub_div, abs_div, abs_of_pos hk]
        ring
  unit_speed := fun t => by rw [D.deriv_scaleCurve hk]; exact D.unit_speed _
  periodic := fun t => by
    simp only [JordanInterior.scaleCurve]
    rw [show (t + k * D.length) / k = t / k + D.length by field_simp, D.periodic]
  simple := by
    intro s hs t ht he
    simp only [JordanInterior.scaleCurve] at he
    have he' := smul_right_injective ℂ hk.ne' he
    have hmem : ∀ u ∈ Ico 0 (k * D.length), u / k ∈ Ico 0 D.length := by
      intro u hu
      refine ⟨div_nonneg hu.1 hk.le, ?_⟩
      rw [div_lt_iff₀ hk]
      linarith [hu.2]
    have := D.simple _ (hmem s hs) _ (hmem t ht) he'
    field_simp at this
    exact this
  interior_open := D.interior_open.smul₀ hk.ne'
  interior_connected := by
    rw [← Set.image_smul]
    exact D.interior_connected.image _ (continuous_const_smul k).continuousOn
  interior_bounded := by
    obtain ⟨R, hR⟩ := D.interior_bounded
    refine ⟨k * R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (hR z hz) hk.le
  boundary_eq := by
    have h := (Homeomorph.smulOfNeZero k hk.ne' : ℂ ≃ₜ ℂ).image_frontier D.interior
    simp only [Homeomorph.smulOfNeZero_apply, Set.image_smul] at h
    rw [← h, D.boundary_eq]
    ext w
    simp only [Set.mem_smul_set, Set.mem_range, JordanInterior.scaleCurve]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨k * t, by rw [mul_div_cancel_left₀ _ hk.ne']⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t / k, rfl⟩, rfl⟩
  outward := by
    intro t
    obtain ⟨ε, hε, hout⟩ := D.outward (t / k)
    refine ⟨k * ε, mul_pos hk hε, fun r hr hrε => ?_⟩
    rw [closure_smul₀, D.deriv_scaleCurve hk]
    simp only [JordanInterior.scaleCurve]
    have heq : k • D.curve (t / k) + (r : ℂ) * -(Complex.I * deriv D.curve (t / k)) =
        k • (D.curve (t / k) + ((r / k : ℝ) : ℂ) * -(Complex.I * deriv D.curve (t / k))) := by
      have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [smul_add, Complex.real_smul, Complex.real_smul, ← mul_assoc, Complex.ofReal_div,
        mul_div_cancel₀ (r : ℂ) hkc]
    rw [heq, smul_mem_smul_set_iff₀ hk.ne']
    exact hout _ (div_pos hr hk) (by rw [div_lt_iff₀ hk]; linarith)

theorem JordanInterior.scale_curve (s : ℝ) :
    (D.scale hk).curve s = k • D.curve (s / k) := rfl

theorem JordanInterior.scale_normal (s : ℝ) :
    (D.scale hk).normal s = D.normal (s / k) := by
  simp only [JordanInterior.normal, JordanInterior.scale, D.deriv_scaleCurve hk]

theorem JordanInterior.mem_scale_exterior (y : ℂ) :
    y ∈ (D.scale hk).exterior ↔ k⁻¹ • y ∈ D.exterior := by
  simp only [JordanInterior.exterior, JordanInterior.scale, mem_compl_iff,
    closure_smul₀, mem_smul_set_iff_inv_smul_mem₀ hk.ne']

theorem JordanInterior.range_scale :
    Set.range (D.scale hk).curve = k • Set.range D.curve := by
  rw [← (D.scale hk).boundary_eq, ← D.boundary_eq]
  have h := (Homeomorph.smulOfNeZero k hk.ne' : ℂ ≃ₜ ℂ).image_frontier D.interior
  simp only [Homeomorph.smulOfNeZero_apply, Set.image_smul] at h
  exact h.symm

end Scale

/-- Almost-everywhere statements survive a linear change of variable. -/
theorem ae_comp_mul_left {a : ℝ} (ha : a ≠ 0) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume : Measure ℝ), P s) : ∀ᵐ s ∂(volume : Measure ℝ), P (a * s) := by
  obtain ⟨N, hsub, -, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [ae_iff]
  apply measure_mono_null (t := (a * ·) ⁻¹' N)
  · intro s hs
    exact hsub hs
  · rw [Real.volume_preimage_mul_left ha, hN, mul_zero]

/-- Nondimensionalisation of the hollow-vortex problem (1.1): dilate by the
radius `R`, divide the stream function by `α`, and measure curvature and
normal derivative in the new arc length. The Weber number is `ρα²/(σR)`. -/
theorem HollowVortexSolution.nondimensionalise (h : HollowVortexSolution)
    (hσ : 0 < h.tension) (hα : h.circulation ≠ 0) :
    ∃ b : BubbleSolution,
      b.weber = h.density * h.circulation ^ 2 / (h.tension * h.radius) ∧
      b.pressure = h.pressure * h.radius / h.tension ∧
      b.domain.length = h.radius⁻¹ * h.domain.length ∧
      (∀ s, b.domain.curve s = h.radius⁻¹ • h.domain.curve (h.radius * s)) ∧
      (∀ y, b.ψ y = h.ψ (h.radius • y) / h.circulation) ∧
      (∀ s, b.curvature s = h.radius * h.curvature (h.radius * s)) ∧
      (∀ s, b.normalDerivative s =
        h.radius / h.circulation * h.normalDerivative (h.radius * s)) := by
  set R := h.radius with hRdef
  set α := h.circulation with hαdef
  have hR : 0 < R := h.radius_pos
  have hk : 0 < R⁻¹ := inv_pos.mpr hR
  let D := h.domain.scale hk
  have hdiv : ∀ s : ℝ, s / R⁻¹ = R * s := fun s => by field_simp
  have hext : ∀ y, y ∈ D.exterior ↔ R • y ∈ h.domain.exterior := fun y => by
    rw [h.domain.mem_scale_exterior hk, inv_inv]
  have hcurve : ∀ s, D.curve s = R⁻¹ • h.domain.curve (R * s) := fun s => by
    rw [h.domain.scale_curve hk, hdiv]
  have hnormal : ∀ s, D.normal s = h.domain.normal (R * s) := fun s => by
    rw [h.domain.scale_normal hk, hdiv]
  have hderiv : deriv D.curve = fun s => deriv h.domain.curve (R * s) := by
    funext s
    show deriv (h.domain.scaleCurve R⁻¹) s = _
    rw [h.domain.deriv_scaleCurve hk]
    show deriv h.domain.curve (s / R⁻¹) = _
    rw [hdiv]
  have hRs : ∀ y : ℂ, R • y = (R : ℂ) * y := fun y => Complex.real_smul
  -- the second-derivative scaling for the Laplacian
  have hsecond : ∀ g : ℝ → ℝ, deriv (deriv (fun x : ℝ => g (R * x) / α)) 0 =
      R * R * deriv (deriv g) 0 / α := by
    intro g
    have h1 : deriv (fun x : ℝ => g (R * x) / α) = fun x => R * deriv g (R * x) / α := by
      funext x
      rw [deriv_div_const, deriv_comp_mul_left, smul_eq_mul]
    rw [h1]
    have h2 : (fun x : ℝ => R * deriv g (R * x) / α) =
        fun x => (R / α) * deriv g (R * x) := by
      funext x
      ring
    rw [h2, deriv_const_mul_field']
    show R / α * deriv (fun x => deriv g (R * x)) 0 = _
    rw [deriv_comp_mul_left, smul_eq_mul, mul_zero]
    ring
  let b : BubbleSolution :=
    { domain := D
      ψ := fun y => h.ψ (R • y) / α
      weber := h.density * α ^ 2 / (h.tension * R)
      pressure := h.pressure * R / h.tension
      curvature := fun s => R * h.curvature (R * s)
      normalDerivative := fun s => R / α * h.normalDerivative (R * s)
      area := by
        have h1 := h.area
        simp only [planarArea] at h1 ⊢
        show volume (R⁻¹ • h.domain.interior) = _
        rw [Measure.addHaar_smul, Complex.finrank_real_complex, h1, ← ENNReal.ofReal_mul
          (by positivity), abs_of_pos (pow_pos hk 2)]
        congr 1
        field_simp
        rfl
      weber_nonneg := by
        have := h.density_pos
        positivity
      ψ_C2 := by
        have hmaps : MapsTo (fun y : ℂ => R • y) D.exterior h.domain.exterior :=
          fun y hy => (hext y).mp hy
        exact (h.ψ_C2.comp (contDiff_const_smul R).contDiffOn hmaps).div_const α
      harmonic := by
        intro y hy
        have hz := h.harmonic _ ((hext y).mp hy)
        have e1 : (fun x : ℝ => h.ψ (R • (y + (x : ℂ))) / α) =
            fun x => (fun t : ℝ => h.ψ (R • y + (t : ℂ))) (R * x) / α := by
          funext x
          congr 2
          rw [hRs, hRs]
          push_cast
          ring
        have e2 : (fun x : ℝ => h.ψ (R • (y + (x : ℂ) * Complex.I)) / α) =
            fun x => (fun t : ℝ => h.ψ (R • y + (t : ℂ) * Complex.I)) (R * x) / α := by
          funext x
          congr 2
          rw [hRs, hRs]
          push_cast
          ring
        have k1 : deriv (deriv (fun x : ℝ => h.ψ (R • (y + (x : ℂ))) / α)) 0 =
            R * R * deriv (deriv (fun t : ℝ => h.ψ (R • y + (t : ℂ)))) 0 / α := by
          have := hsecond (fun t : ℝ => h.ψ (R • y + (t : ℂ)))
          rw [e1]
          exact this
        have k2 : deriv (deriv (fun x : ℝ => h.ψ (R • (y + (x : ℂ) * Complex.I)) / α)) 0 =
            R * R * deriv (deriv (fun t : ℝ => h.ψ (R • y + (t : ℂ) * Complex.I))) 0 / α := by
          have := hsecond (fun t : ℝ => h.ψ (R • y + (t : ℂ) * Complex.I))
          rw [e2]
          exact this
        show deriv (deriv (fun x : ℝ => h.ψ (R • (y + (x : ℂ))) / α)) 0 +
          deriv (deriv (fun x : ℝ => h.ψ (R • (y + (x : ℂ) * Complex.I)) / α)) 0 = 0
        rw [k1, k2, ← add_div, ← mul_add, hz, mul_zero, zero_div]
      zero_trace := by
        intro t ε hε
        obtain ⟨δ, hδ, hd⟩ := h.zero_trace (R * t) (ε * |α|) (mul_pos hε (abs_pos.mpr hα))
        refine ⟨δ / R, by positivity, fun z hz hnear => ?_⟩
        have hz' := (hext z).mp hz
        have hclose : ‖R • z - h.domain.curve (R * t)‖ < δ := by
          have : R • z - h.domain.curve (R * t) = R • (z - D.curve t) := by
            rw [hcurve, smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          rw [lt_div_iff₀ hR] at hnear
          linarith
        have := hd _ hz' hclose
        rw [abs_div]
        rw [div_lt_iff₀ (abs_pos.mpr hα)]
        exact this
      infinity := by
        obtain ⟨C, R₀, hC⟩ := h.infinity
        refine ⟨|Real.log R| + C / |α|, max (R₀ / R) 1, fun z hz hRz => ?_⟩
        have hz' := (hext z).mp hz
        have hnorm : ‖R • z‖ = R * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hRz)
        have hbig : R₀ ≤ ‖R • z‖ := by
          rw [hnorm]
          have := (le_max_left _ _).trans hRz
          rw [div_le_iff₀ hR] at this
          linarith
        have h1 := hC _ hz' hbig
        rw [hnorm, Real.log_mul hR.ne' hz0.ne'] at h1
        have heq : h.ψ (R • z) / α - Real.log ‖z‖ =
            Real.log R + (h.ψ (R • z) - α * (Real.log R + Real.log ‖z‖)) / α := by
          field_simp
          ring
        rw [heq]
        calc |Real.log R + (h.ψ (R • z) - α * (Real.log R + Real.log ‖z‖)) / α|
            ≤ |Real.log R| + |(h.ψ (R • z) - α * (Real.log R + Real.log ‖z‖)) / α| :=
              abs_add_le _ _
          _ ≤ |Real.log R| + C / |α| := by
              rw [abs_div]
              gcongr
      curvature_ae := by
        filter_upwards [ae_comp_mul_left hR.ne' h.curvature_ae] with s hs
        rw [hderiv, hnormal]
        have hlin : HasDerivAt (fun s : ℝ => R * s) R s := by
          simpa using (hasDerivAt_id s).const_mul R
        have := hs.scomp s hlin
        have hfun : (fun s => deriv h.domain.curve (R * s)) =
            deriv h.domain.curve ∘ (fun s : ℝ => R * s) := rfl
        rw [hfun]
        convert this using 1
        rw [Complex.real_smul]
        push_cast
        ring
      normal_trace_ae := by
        filter_upwards [ae_comp_mul_left hR.ne' h.normal_trace_ae] with s hs
        intro ε hε
        obtain ⟨δ, hδ, hd⟩ := hs (ε * |α| / R) (div_pos (mul_pos hε (abs_pos.mpr hα)) hR)
        refine ⟨δ / R, by positivity, fun r hr hrδ => ?_⟩
        have hpt : R • (D.curve s + (r : ℂ) * D.normal s) =
            h.domain.curve (R * s) + ((R * r : ℝ) : ℂ) * h.domain.normal (R * s) := by
          rw [hcurve, hnormal, smul_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, hRs]
          push_cast
          ring
        have hq := hd (R * r) (by positivity) (by rw [lt_div_iff₀ hR] at hrδ; linarith)
        show |h.ψ (R • (D.curve s + (r : ℂ) * D.normal s)) / α / r -
          R / α * h.normalDerivative (R * s)| < ε
        rw [hpt]
        have heq : h.ψ (h.domain.curve (R * s) + ((R * r : ℝ) : ℂ) * h.domain.normal (R * s)) /
            α / r - R / α * h.normalDerivative (R * s) =
            R / α * (h.ψ (h.domain.curve (R * s) + ((R * r : ℝ) : ℂ) *
              h.domain.normal (R * s)) / (R * r) - h.normalDerivative (R * s)) := by
          field_simp
        rw [heq, abs_mul, abs_div, abs_of_pos hR]
        calc R / |α| * |h.ψ (h.domain.curve (R * s) + ((R * r : ℝ) : ℂ) *
              h.domain.normal (R * s)) / (R * r) - h.normalDerivative (R * s)|
            < R / |α| * (ε * |α| / R) := by
              apply mul_lt_mul_of_pos_left hq (by positivity)
          _ = ε := by
              field_simp
      jump_ae := by
        filter_upwards [ae_comp_mul_left hR.ne' h.jump_ae] with s hs
        have hσ' := hσ.ne'
        have hR' := hR.ne'
        show R * h.curvature (R * s) -
            h.density * α ^ 2 / (h.tension * R) / 2 * (R / α * h.normalDerivative (R * s)) ^ 2 =
          h.pressure * R / h.tension
        field_simp
        linear_combination 2 * hs }
  refine ⟨b, rfl, rfl, rfl, hcurve, fun y => rfl, fun s => rfl, fun s => rfl⟩

/-- The stationary bubble problem, nondimensionalised: a stationary bubble
with surface tension and nonzero circulation has a stream function with
`∇⊥ψ = U`, and the rescaled stream function `ψ(Rx)/α` on the rescaled domain
solves (1.2) with Weber number `ρα²/(σR)`. -/
theorem StationaryBubbleFlow.toBubbleSolution (f : StationaryBubbleFlow)
    (hα : f.circulation ≠ 0) :
    ∃ ψ : ℂ → ℝ, (∀ z ∈ f.domain.exterior, DifferentiableAt ℝ ψ z ∧ skewGradient ψ z = f.U z) ∧
      ∃ b : BubbleSolution,
        b.weber = f.density * f.circulation ^ 2 / (f.tension * f.radius) ∧
        Set.range b.domain.curve = f.radius⁻¹ • Set.range f.domain.curve ∧
        (∀ y, b.ψ y = ψ (f.radius • y) / f.circulation) ∧
        (∀ s, b.normalDerivative s = f.radius / f.circulation *
          planarDot (f.U (f.domain.curve (f.radius * s))) (deriv f.domain.curve (f.radius * s))) := by
  obtain ⟨h, hd, hr, hρ, hσ, hα', -, hn, hgrad⟩ := f.toHollowVortex
  obtain ⟨b, hw, -, -, hcurve, hψ, -, hnd⟩ :=
    h.nondimensionalise (by rw [hσ]; exact f.tension_pos) (by rw [hα']; exact hα)
  refine ⟨h.ψ, hgrad, b, ?_, ?_, ?_, ?_⟩
  · rw [hw, hρ, hα', hσ, hr]
  · have hk : 0 < h.radius⁻¹ := inv_pos.mpr h.radius_pos
    have hrange : Set.range b.domain.curve = Set.range (h.domain.scale hk).curve := by
      congr 1
      funext s
      rw [hcurve, h.domain.scale_curve hk]
      congr 2
      field_simp
    rw [hrange, h.domain.range_scale hk, hd, hr]
  · intro y
    rw [hψ, hr, hα']
  · intro s
    rw [hnd, hr, hα', hn]
    rfl

#print axioms StationaryBubbleFlow.toBubbleSolution

end RigidityBubbles
