module

public import RigidityBubbles.Geometry.Circle
public import Mathlib.Analysis.Complex.AbsMax

/-! # Translated circular bubbles and their radius

For the free-boundary problem `eq:ofbvp` in Theorem 1.1 (`thm:globalWe3`),
`translated_circular_solution_exists` supplies the circular solution at every
centre and nonnegative Weber number. Translation preserves the arclength
parametrisation and normal trace. A two-sided comparison of the radii controls
the logarithmic remainder at infinity.

`translated_unit_disk_admissible` proves admissibility of the translated disks.
For the converse, the maximum modulus principle and connectedness identify
the bounded component of a circle, so the area condition forces radius one
in `BubbleSolution.radius_eq_one`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory InnerProductSpace

namespace RigidityBubbles

/-- Subtracting the centre identifies the translated exterior with the unit exterior. -/
private theorem translated_exterior_iff (c z : ℂ) :
    z ∉ closure (ball c 1) ↔ z - c ∈ unitCircleDomain.exterior := by
  change z ∉ closure (ball c 1) ↔ z - c ∉ closure (ball (0 : ℂ) 1)
  rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  simp [mem_closedBall, dist_eq_norm]

/-- The positively oriented unit disk translated to centre `c`. -/
def translatedCircleDomain (c : ℂ) : JordanInterior where
  interior := ball c 1
  length := 2 * Real.pi
  curve := fun t => unitCircleCurve t + c
  length_pos := Real.two_pi_pos
  curve_C1 := unitCircleCurve_C1.add contDiff_const
  tangent_lipschitz := by
    simpa only [deriv_add_const] using unitCircleCurve_tangent_lipschitz
  unit_speed := by
    intro t
    rw [deriv_add_const]
    exact unitCircleCurve_speed t
  periodic := fun t => congrArg (· + c) (unitCircleCurve_periodic t)
  simple := fun _ hs _ ht he => unitCircleCurve_simple hs ht (add_right_cancel he)
  interior_open := isOpen_ball
  interior_connected := isConnected_ball zero_lt_one
  interior_bounded := isBounded_ball.exists_norm_le
  boundary_eq := by
    change frontier (ball c 1) = range ((IsometryEquiv.addRight c) ∘ unitCircleCurve)
    rw [frontier_ball _ one_ne_zero, range_comp, ← unitCircleCurve_boundary,
      frontier_ball _ one_ne_zero, IsometryEquiv.image_sphere]
    simp
  outward := by
    intro t
    obtain ⟨ε, hε, h⟩ := unitCircleDomain.outward t
    refine ⟨ε, hε, fun r hr hrε => ?_⟩
    rw [deriv_add_const, translated_exterior_iff, add_sub_right_comm, add_sub_cancel_right]
    exact h r hr hrε

/-- The translated logarithm is harmonic throughout the exterior of the disk. -/
private theorem translated_log_harmonic (c : ℂ) {z : ℂ}
    (hz : z ∈ (translatedCircleDomain c).exterior) :
    HarmonicAt (fun w : ℂ => Real.log ‖w - c‖) z := by
  have hn : z - c ≠ 0 :=
    unitCircleDomain_exterior_ne_zero ((translated_exterior_iff c z).mp hz)
  exact (show AnalyticAt ℂ (fun w => w - c) z from
    analyticAt_id.fun_sub analyticAt_const).harmonicAt_log_norm hn

/-- Far from the centre the two radii differ by at most a factor of two. -/
private theorem translated_log_bound (c z : ℂ) (hz : 2 * ‖c‖ + 1 ≤ ‖z‖) :
    |Real.log ‖z - c‖ - Real.log ‖z‖| ≤ Real.log 2 := by
  have hpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hlow : ‖z‖ ≤ 2 * ‖z - c‖ := by linarith [norm_sub_norm_le z c]
  have hupp : ‖z - c‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_le z c]
  have hpos' : 0 < ‖z - c‖ := by linarith
  have h₁ := Real.log_le_log hpos hlow
  have h₂ := Real.log_le_log hpos' hupp
  rw [Real.log_mul (by norm_num) hpos'.ne'] at h₁
  rw [Real.log_mul (by norm_num) hpos.ne'] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Every translated unit circle solves `eq:ofbvp` with the indicated potential,
pressure, curvature and exterior normal derivative for any nonnegative Weber number. -/
theorem translated_circular_solution_exists (c : ℂ) (We : ℝ) (h : 0 ≤ We) :
    ∃ b : BubbleSolution, b.weber = We ∧ b.domain.interior = ball c 1 ∧
      b.domain.curve = (fun t => unitCircleCurve t + c) ∧
      range b.domain.curve = sphere c 1 ∧ b.ψ = (fun z => Real.log ‖z - c‖) ∧
      b.pressure = 1 - We / 2 ∧ b.curvature = (fun _ => 1) ∧
      b.normalDerivative = (fun _ => 1) := by
  let D := translatedCircleDomain c
  have hd : deriv D.curve = deriv unitCircleDomain.curve := by
    funext t
    exact deriv_add_const (f := unitCircleCurve) c
  have hn (t : ℝ) : D.normal t = unitCircleDomain.normal t := by
    rw [JordanInterior.normal, JordanInterior.normal, hd]
  have hrange : range D.curve = sphere c 1 := by
    rw [← D.boundary_eq]
    exact frontier_ball c one_ne_zero
  let b : BubbleSolution :=
    { domain := D
      ψ := fun z => Real.log ‖z - c‖
      weber := We
      pressure := 1 - We / 2
      curvature := fun _ => 1
      normalDerivative := fun _ => 1
      area := by
        change planarArea (ball c 1) = ENNReal.ofReal Real.pi
        simp [planarArea, ← NNReal.coe_real_pi]
      weber_nonneg := h
      ψ_C2 := fun _ hz => (translated_log_harmonic c hz).1.contDiffWithinAt
      harmonic := fun z hz => harmonicAt_coordinate_sum _ z (translated_log_harmonic c hz)
      zero_trace := by
        intro t ε hε
        obtain ⟨δ, hδ, hbound⟩ := unitCirclePotential_zero_trace t ε hε
        refine ⟨δ, hδ, fun z hz hzt => hbound (z - c) ((translated_exterior_iff c z).mp hz) ?_⟩
        change ‖z - (unitCircleCurve t + c)‖ < δ at hzt
        rw [sub_sub, add_comm c]
        exact hzt
      infinity := ⟨Real.log 2, 2 * ‖c‖ + 1, fun z _ hz => translated_log_bound c z hz⟩
      curvature_ae := by
        filter_upwards with t
        rw [hd, hn]
        simpa using unitCircleDomain_curvature t
      normal_trace_ae := by
        filter_upwards with t
        intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := unitCirclePotential_normal_trace t ε hε
        refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
        rw [hn]
        change |Real.log ‖unitCircleCurve t + c + (r : ℂ) * unitCircleDomain.normal t - c‖ /
          r - 1| < ε
        rw [add_sub_right_comm, add_sub_cancel_right]
        exact hbound r hr hrδ
      jump_ae := Filter.Eventually.of_forall (fun _ => by simp) }
  exact ⟨b, rfl, rfl, rfl, hrange, rfl, rfl, rfl, rfl⟩

/-- The closed unit disk at any centre is compact, convex and of area π. -/
theorem translated_unit_disk_admissible (c : ℂ) : ConvexAdmissible (closedBall c 1) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  simp [← NNReal.coe_real_pi]

/-- A bounded Jordan interior with a circular boundary is the open disk. -/
theorem JordanInterior.interior_eq_ball_of_circle (D : JordanInterior) {c : ℂ} {r : ℝ}
    (hs : range D.curve = sphere c r) : D.interior = ball c r := by
  have hfront := D.boundary_eq.trans hs
  have hsub : D.interior ⊆ ball c r := by
    rw [← interior_closedBall' c r, D.interior_open.subset_interior_iff]
    have hb := isBounded_iff_forall_norm_le.mpr D.interior_bounded
    have hf : Differentiable ℂ (fun z => z - c) := differentiable_id.sub_const c
    have hn (z : ℂ) (hz : z ∈ frontier D.interior) : ‖z - c‖ ≤ r := by
      rw [hfront, mem_sphere, dist_eq_norm] at hz
      exact hz.le
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hb hf.diffContOnCl hn
      (subset_closure hz)
  have hcov : ball c r ⊆ D.interior ∪ (closure D.interior)ᶜ := by
    have he : (frontier D.interior)ᶜ = D.interior ∪ (closure D.interior)ᶜ := by
      rw [compl_frontier_eq_union_interior, D.interior_open.interior_eq, interior_compl]
    rw [← he, hfront]
    intro z hz
    exact (mem_ball.mp hz).ne ∘ mem_sphere.mp
  have hdis : Disjoint D.interior (closure D.interior)ᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
  apply Subset.antisymm hsub
  rcases IsPreconnected.subset_or_subset D.interior_open isClosed_closure.isOpen_compl
      hdis hcov isPreconnected_ball with h | h
  · exact h
  · obtain ⟨z, hz⟩ := D.interior_connected.nonempty
    exact False.elim (h (hsub hz) (subset_closure hz))

/-- The area-π normalization forces every circular solution to have radius one. -/
theorem BubbleSolution.radius_eq_one (b : BubbleSolution) {c : ℂ} {r : ℝ}
    (hs : range b.domain.curve = sphere c r) : r = 1 := by
  have hball := b.domain.interior_eq_ball_of_circle hs
  have hr : 0 < r := by
    obtain ⟨z, hz⟩ := b.domain.interior_connected.nonempty
    rw [hball] at hz
    exact dist_nonneg.trans_lt (mem_ball.mp hz)
  have ha := b.area
  rw [hball, planarArea, Complex.volume_ball] at ha
  have he := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_ofReal Real.pi_pos.le] at he
  have hsquare : r^2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (he.trans (one_mul _).symm)
  exact (sq_eq_one_iff.mp hsquare).resolve_right (by linarith)

/-- For normalized solutions circularity is equivalent to being a translated
unit circle. -/
theorem BubbleSolution.isCircle_iff_unit_sphere (b : BubbleSolution) :
    IsCircle (range b.domain.curve) ↔ ∃ c : ℂ, range b.domain.curve = sphere c 1 := by
  constructor
  · rintro ⟨c, r, _, hs⟩
    exact ⟨c, (b.radius_eq_one hs) ▸ hs⟩
  · rintro ⟨c, hs⟩
    exact ⟨c, 1, zero_lt_one, hs⟩

end RigidityBubbles

#print axioms RigidityBubbles.translated_circular_solution_exists
#print axioms RigidityBubbles.translated_unit_disk_admissible
#print axioms RigidityBubbles.JordanInterior.interior_eq_ball_of_circle
#print axioms RigidityBubbles.BubbleSolution.radius_eq_one
#print axioms RigidityBubbles.BubbleSolution.isCircle_iff_unit_sphere
