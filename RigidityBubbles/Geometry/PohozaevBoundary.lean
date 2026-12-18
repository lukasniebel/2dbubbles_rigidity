module

public import RigidityBubbles.Geometry.PohozaevOffsets
public import RigidityBubbles.Geometry.TangentDiskSides
public import RigidityBubbles.Geometry.TangentDiskPoisson
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Normal offsets and the Pohozaev boundary trace

Outward offsets allow contour integration inside the analytic exterior.
Uniform tangent disks and the given normal difference quotient determine
the limit of the stress integral as the offsets approach the boundary.
For Lemma 2.2 (`lem:pohozaev`), `BubbleSolution.pohozaev_offset_partial_trace`
uses the tangent-disk Poisson formula to obtain a gradient limit and identifies
its coefficient by differentiating along the outward normal.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- A compact embedded boundary with a Lipschitz tangent admits uniform tangent
disks on each of its two sides. -/
theorem JordanInterior.pohozaev_tangent_disks (D : JordanInterior) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ t, Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ D.interior) ∧
      (∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ D.exterior) := by
  obtain ⟨ρ, hρ, hinAvoid, houtAvoid⟩ := D.pohozaev_tangent_disks_avoid_frontier
  have hout := D.pohozaev_outer_tangent_disk_subset hρ houtAvoid
  have hmeet := D.pohozaev_interior_meets_inner_tangent_disk hρ hout
  exact ⟨ρ, hρ, D.pohozaev_inner_tangent_disk_subset hρ hinAvoid hmeet, hout⟩

/-- Small positive offsets lie in the exterior tangent disks. -/
theorem JordanInterior.pohozaev_offset_exterior (D : JordanInterior) {ρ : ℝ}
    (hout : ∀ t, Metric.ball (D.curve t + (ρ : ℂ) * D.normal t) ρ ⊆ D.exterior) :
    ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ t, D.pohozaevOffset r t ∈ D.exterior := by
  intro r hr t
  exact hout t (D.pohozaev_normal_point_mem_tangent_disk t hr.1 hr.2).2

/-- A harmonic function attaining a local maximum is locally constant. -/
theorem pohozaev_harmonic_local_max (u : ℂ → ℝ) {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (Metric.ball z R))
    (hmax : IsLocalMax u z) : ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨F, hF, hreal⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hz : z ∈ Metric.ball z R := Metric.mem_ball_self hR
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun x => Complex.exp (F x)) w := by
    filter_upwards [Metric.ball_mem_nhds z hR] with w hw
    exact Complex.differentiableAt_exp.comp w (hF w hw).differentiableAt
  change ∀ᶠ w in 𝓝 z, u w ≤ u z at hmax
  have hm : IsLocalMax (norm ∘ fun x => Complex.exp (F x)) z := by
    change ∀ᶠ w in 𝓝 z, ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
    filter_upwards [hmax, Metric.ball_mem_nhds z hR] with w hw hwb
    simpa only [Complex.norm_exp, hreal hwb, hreal hz, Real.exp_le_exp] using hw
  have he := Complex.norm_eventually_eq_of_isLocalMax hd hm
  filter_upwards [he, Metric.ball_mem_nhds z hR] with w hw hwb
  simpa only [Complex.norm_exp, hreal hwb, hreal hz, Real.exp_eq_exp] using hw

/-- Exterior points lie outside every interior tangent disk. -/
theorem JordanInterior.pohozaev_exterior_tangent_distance (D : JordanInterior) {ρ : ℝ}
    (hin : ∀ t, Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ D.interior)
    (t : ℝ) {z : ℂ} (hz : z ∈ D.exterior) :
    ρ ≤ ‖z - (D.curve t - (ρ : ℂ) * D.normal t)‖ := by
  by_contra h
  have hzball : z ∈ Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using (not_le.mp h)
  change z ∉ closure D.interior at hz
  exact hz (subset_closure (hin t hzball))

/-- A harmonic function on a bounded open planar set is nonpositive if its
continuous values on the frontier are nonpositive. -/
theorem pohozaev_harmonic_nonpos_of_frontier {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (hcontinuous : ContinuousOn u (closure U)) (hharmonic : HarmonicOnNhd u U)
    (hfrontier : ∀ w ∈ frontier U, u w ≤ 0) {z : ℂ} (hz : z ∈ U) : u z ≤ 0 := by
  by_contra hn
  have hzpos : 0 < u z := lt_of_not_ge hn
  obtain ⟨q, hq, hmax⟩ := hbounded.isCompact_closure.exists_isMaxOn
    ⟨z, subset_closure hz⟩ hcontinuous
  have hqpos : 0 < u q := lt_of_lt_of_le hzpos (hmax (subset_closure hz))
  let A : Set ℂ := closure U ∩ u ⁻¹' {u q}
  have hclosed : IsClosed A := by
    apply (isClosed_closure.inter_preimage_val_iff).mp
    exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcontinuous)
  have hsub : A ⊆ U := by
    intro x hx
    have hxcl : x ∈ closure U := hx.1
    have hxeq : u x = u q := hx.2
    rw [closure_eq_self_union_frontier] at hxcl
    rcases hxcl with hxU | hxf
    · exact hxU
    · exact (not_le_of_gt (hxeq.symm ▸ hqpos) (hfrontier x hxf)).elim
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxU : x ∈ U := hsub hx
    have hxmax : IsMaxOn u (closure U) x := by
      intro y hy
      exact (hmax hy).trans_eq hx.2.symm
    have hlocal : IsLocalMax u x := hxmax.isLocalMax
      (Filter.mem_of_superset (hU.mem_nhds hxU) subset_closure)
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    have heq := pohozaev_harmonic_local_max u hR (hharmonic.mono hball) hlocal
    filter_upwards [heq, hU.mem_nhds hxU] with y hy hyU
    exact ⟨subset_closure hyU, hy.trans hx.2⟩
  have hne : A.Nonempty := ⟨q, hq, rfl⟩
  have hall : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  apply hbounded.isCompact_closure.ne_univ
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have hx : x ∈ A := hall ▸ Set.mem_univ x
  exact hx.1

#print axioms pohozaev_harmonic_nonpos_of_frontier

/-- The exterior stream function extended by zero is continuous. -/
theorem BubbleSolution.pohozaev_zero_extension_continuous (b : BubbleSolution) :
    Continuous (b.domain.exterior.indicator b.ψ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ b.domain.exterior
  · apply (b.harmonicAt_exterior hx).1.continuousAt.congr
    filter_upwards [b.domain.exterior_isOpen.mem_nhds hx] with y hy
    exact (Set.indicator_of_mem hy b.ψ).symm
  · by_cases hxc : x ∈ closure b.domain.exterior
    · have hxf : x ∈ frontier b.domain.exterior := by
        rw [b.domain.exterior_isOpen.frontier_eq]
        exact ⟨hxc, hx⟩
      have hxi : x ∈ frontier b.domain.interior := by
        have h : x ∈ frontier (closure b.domain.interior) := by
          simpa only [JordanInterior.exterior, frontier_compl] using hxf
        exact frontier_closure_subset h
      rw [b.domain.boundary_eq] at hxi
      obtain ⟨t, rfl⟩ := hxi
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, htrace⟩ := b.zero_trace t ε hε
      refine ⟨δ, hδ, ?_⟩
      intro y hy
      rw [Set.indicator_of_notMem hx b.ψ]
      by_cases hyext : y ∈ b.domain.exterior
      · rw [Set.indicator_of_mem hyext b.ψ, Real.dist_eq, sub_zero]
        apply htrace y hyext
        simpa only [dist_eq_norm] using hy
      · rw [Set.indicator_of_notMem hyext b.ψ, dist_self]
        exact hε
    · apply continuousAt_const.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      have hye : y ∉ b.domain.exterior := fun h => hy (subset_closure h)
      exact (Set.indicator_of_notMem hye b.ψ).symm

#print axioms BubbleSolution.pohozaev_zero_extension_continuous

/-- The logarithmic barrier is harmonic away from its center. -/
theorem pohozaev_log_tangent_harmonicAt {a w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : w ≠ a) :
    HarmonicAt (fun x : ℂ => 2 * Real.log (‖x - a‖ / ρ)) w := by
  have ha : AnalyticAt ℂ (fun x : ℂ => (x - a) / (ρ : ℂ)) w :=
    (analyticAt_id.sub analyticAt_const).div_const
  have hn : (w - a) / (ρ : ℂ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ))
  have hh := (ha.harmonicAt_log_norm hn).const_smul (c := (2 : ℝ))
  have heq : ((2 : ℝ) • (fun x : ℂ => Real.log ‖(x - a) / (ρ : ℂ)‖)) =
      (fun x : ℂ => 2 * Real.log (‖x - a‖ / ρ)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  rw [← heq]
  with_unfolding_all exact hh

#print axioms pohozaev_log_tangent_harmonicAt

/-- The logarithmic barrier dominates both signs of the potential at large radius. -/
theorem BubbleSolution.pohozaev_log_outer_bound (b : BubbleSolution) {a : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ R : ℝ, ∀ w ∈ b.domain.exterior, R ≤ ‖w‖ →
      |b.ψ w| ≤ 2 * Real.log (‖w - a‖ / ρ) := by
  obtain ⟨C, S, hC, hS, hrem⟩ := b.log_remainder_bounded_at_infinity
  let R : ℝ := max (S + 1) (max 1 (max (2 * ‖a‖)
    (Real.exp (C + 2 * Real.log (2 * ρ)))))
  refine ⟨R, ?_⟩
  intro w hw hR
  have hS' : S < ‖w‖ := by
    have h := (le_max_left (S + 1) (max 1 (max (2 * ‖a‖)
      (Real.exp (C + 2 * Real.log (2 * ρ)))))).trans hR
    linarith
  have hr1 : 1 ≤ ‖w‖ := by
    exact (le_max_left 1 (max (2 * ‖a‖) (Real.exp (C + 2 * Real.log (2 * ρ))))).trans
      ((le_max_right (S + 1) _).trans hR)
  have hra : 2 * ‖a‖ ≤ ‖w‖ := by
    exact (le_max_left (2 * ‖a‖) (Real.exp (C + 2 * Real.log (2 * ρ)))).trans
      ((le_max_right 1 _).trans ((le_max_right (S + 1) _).trans hR))
  have hre : Real.exp (C + 2 * Real.log (2 * ρ)) ≤ ‖w‖ := by
    exact (le_max_right (2 * ‖a‖) (Real.exp (C + 2 * Real.log (2 * ρ)))).trans
      ((le_max_right 1 _).trans ((le_max_right (S + 1) _).trans hR))
  have hrpos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hr1
  have hlog : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hr1
  have hψ : |b.ψ w| ≤ C + Real.log ‖w‖ := by
    have ht := abs_add_le (b.ψ w - Real.log ‖w‖) (Real.log ‖w‖)
    rw [sub_add_cancel, abs_of_nonneg hlog] at ht
    linarith [hrem w hS']
  have hexp : C + 2 * Real.log (2 * ρ) ≤ Real.log ‖w‖ :=
    (Real.le_log_iff_exp_le hrpos).2 hre
  have hdist : ‖w‖ / 2 ≤ ‖w - a‖ := by
    have h := norm_sub_norm_le w a
    linarith
  have hdiv : ‖w‖ / (2 * ρ) ≤ ‖w - a‖ / ρ := by
    rw [show ‖w‖ / (2 * ρ) = (‖w‖ / 2) / ρ by rw [div_div]]
    exact (div_le_div_iff_of_pos_right hρ).2 hdist
  have hlogcomp : Real.log (‖w‖ / (2 * ρ)) ≤ Real.log (‖w - a‖ / ρ) :=
    Real.log_le_log (div_pos hrpos (by positivity)) hdiv
  rw [Real.log_div (ne_of_gt hrpos) (ne_of_gt (by positivity : 0 < 2 * ρ))] at hlogcomp
  linarith

#print axioms BubbleSolution.pohozaev_log_outer_bound

/-- A logarithmic barrier centered at the interior tangent disk bounds the
potential linearly in the distance from that disk. -/
theorem BubbleSolution.pohozaev_log_barrier (b : BubbleSolution) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hin : ∀ t, Metric.ball (b.domain.curve t - (ρ : ℂ) * b.domain.normal t) ρ ⊆
      b.domain.interior) :
    ∀ t z, z ∈ b.domain.exterior →
      |b.ψ z| ≤ 2 * Real.log (‖z - (b.domain.curve t - (ρ : ℂ) * b.domain.normal t)‖ / ρ) := by
  intro t z hz
  let a : ℂ := b.domain.curve t - (ρ : ℂ) * b.domain.normal t
  let u : ℂ → ℝ := b.domain.exterior.indicator b.ψ
  let v : ℂ → ℝ := fun w => 2 * Real.log (‖w - a‖ / ρ)
  obtain ⟨R₀, houter⟩ := b.pohozaev_log_outer_bound (a := a) hρ
  let R : ℝ := max R₀ (‖z‖ + 1)
  let U : Set ℂ := b.domain.exterior ∩ Metric.ball 0 R
  have hopen : IsOpen U := b.domain.exterior_isOpen.inter Metric.isOpen_ball
  have hbounded : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
  have hzU : z ∈ U := by
    refine ⟨hz, Metric.mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    exact lt_of_lt_of_le (by linarith : ‖z‖ < ‖z‖ + 1) (le_max_right R₀ (‖z‖ + 1))
  have hdist : closure U ⊆ {w : ℂ | ρ ≤ ‖w - a‖} := by
    apply closure_minimal
    · intro w hw
      exact b.domain.pohozaev_exterior_tangent_distance hin t hw.1
    · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hvAt : ∀ w ∈ closure U, HarmonicAt v w := by
    intro w hw
    apply pohozaev_log_tangent_harmonicAt hρ
    intro hwa
    have h := hdist hw
    change ρ ≤ ‖w - a‖ at h
    rw [hwa, sub_self, norm_zero] at h
    exact (not_le_of_gt hρ) h
  have hvc : ContinuousOn v (closure U) := fun w hw =>
    (hvAt w hw).1.continuousAt.continuousWithinAt
  have hvh : HarmonicOnNhd v U := fun w hw => hvAt w (subset_closure hw)
  have huc : ContinuousOn u (closure U) := b.pohozaev_zero_extension_continuous.continuousOn
  have huh : HarmonicOnNhd u U := by
    intro w hw
    have hEq : u =ᶠ[𝓝 w] b.ψ := by
      filter_upwards [b.domain.exterior_isOpen.mem_nhds hw.1] with x hx
      exact Set.indicator_of_mem hx b.ψ
    exact (harmonicAt_congr_nhds hEq).2 (b.harmonicAt_exterior hw.1)
  have hfront : ∀ w ∈ frontier U, |u w| ≤ v w := by
    intro w hw
    by_cases hwe : w ∈ b.domain.exterior
    · have hwb : w ∈ frontier (Metric.ball (0 : ℂ) R) := by
        rcases frontier_inter_subset b.domain.exterior (Metric.ball (0 : ℂ) R) hw with hi | ho
        · have hwi : w ∈ interior b.domain.exterior := by
            simpa only [b.domain.exterior_isOpen.interior_eq] using hwe
          exact (Set.disjoint_left.mp disjoint_interior_frontier hwi hi.1).elim
        · exact ho.2
      have hnorm : ‖w‖ = R := by
        simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hwb
      rw [show u w = b.ψ w from Set.indicator_of_mem hwe b.ψ]
      apply houter w hwe
      rw [hnorm]
      exact le_max_left R₀ (‖z‖ + 1)
    · rw [show u w = 0 from Set.indicator_of_notMem hwe b.ψ, abs_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div₀ hρ).2
        (hdist (frontier_subset_closure hw))))
  have hpos : u z - v z ≤ 0 :=
    pohozaev_harmonic_nonpos_of_frontier hopen hbounded (huc.sub hvc) (huh.sub hvh)
      (fun w hw => sub_nonpos.mpr ((le_abs_self (u w)).trans (hfront w hw))) hzU
  have hneg : -u z - v z ≤ 0 :=
    pohozaev_harmonic_nonpos_of_frontier hopen hbounded (huc.neg.sub hvc) (huh.neg.sub hvh)
      (fun w hw => sub_nonpos.mpr ((neg_le_abs (u w)).trans (hfront w hw))) hzU
  have habs : |u z| ≤ v z := abs_le.mpr ⟨neg_le.mp (sub_nonpos.mp hneg), sub_nonpos.mp hpos⟩
  simpa only [u, Set.indicator_of_mem hz, v, a] using habs

#print axioms BubbleSolution.pohozaev_log_barrier

/-- The complex gradients on small outward offsets are uniformly bounded. -/
theorem BubbleSolution.pohozaev_offset_partial_bound (b : BubbleSolution) {ρ : ℝ}
    (hout : ∀ t, Metric.ball (b.domain.curve t + (ρ : ℂ) * b.domain.normal t) ρ ⊆
      b.domain.exterior)
    (hbarrier : ∀ t z, z ∈ b.domain.exterior →
      |b.ψ z| ≤ 2 * Real.log (‖z - (b.domain.curve t - (ρ : ℂ) * b.domain.normal t)‖ / ρ))
    (hdisk : ∀ (u : ℂ → ℝ) {z : ℂ} {R M : ℝ},
      0 < R → 0 ≤ M → HarmonicOnNhd u (Metric.ball z R) →
      (∀ w ∈ Metric.ball z R, |u w| ≤ M) →
      ‖pohozaevComplexPartial u z‖ ≤ (2 * Real.exp 2) * M / R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ t,
      ‖pohozaevComplexPartial b.ψ (b.domain.pohozaevOffset r t)‖ ≤ C := by
  by_cases hρ : 0 < ρ
  · refine ⟨(2 * Real.exp 2) * 6 / ρ, by positivity, ?_⟩
    intro r hr t
    have hrpos : 0 < r := hr.1
    have hrlt : r < ρ := hr.2
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ
    let p := b.domain.curve t
    let n := b.domain.normal t
    let z := b.domain.pohozaevOffset r t
    let a := p - (ρ : ℂ) * n
    let c := p + (ρ : ℂ) * n
    have hn : ‖n‖ = 1 := b.domain.pohozaev_normal_norm t
    have hzc : ‖z - c‖ = ρ - r := by
      have heq : z - c = ((r - ρ : ℝ) : ℂ) * n := by
        dsimp [z, c, p, n, JordanInterior.pohozaevOffset]
        push_cast
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hr.2.le), hn, mul_one]
      ring
    have hza : ‖z - a‖ = ρ + r := by
      have heq : z - a = ((r + ρ : ℝ) : ℂ) * n := by
        dsimp [z, a, p, n, JordanInterior.pohozaevOffset]
        push_cast
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (add_pos hr.1 hρ), hn, mul_one]
      ring
    have hball : Metric.ball z (r / 2) ⊆ b.domain.exterior := by
      intro w hw
      apply hout t
      have h := norm_add_le (w - z) (z - c)
      have hw' : ‖w - z‖ < r / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      have heq : w - c = (w - z) + (z - c) := by ring
      rw [Metric.mem_ball, dist_eq_norm, heq]
      rw [hzc] at h
      linarith
    have hψ : ∀ w ∈ Metric.ball z (r / 2), |b.ψ w| ≤ 3 * r / ρ := by
      intro w hw
      have hwext := hball hw
      have hd : ‖w - a‖ ≤ ρ + 3 * r / 2 := by
        have h := norm_add_le (w - z) (z - a)
        have hw' : ‖w - z‖ < r / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have heq : w - a = (w - z) + (z - a) := by ring
        rw [hza] at h
        rw [heq]
        linarith
      have hb := hbarrier t w hwext
      change |b.ψ w| ≤ 2 * Real.log (‖w - a‖ / ρ) at hb
      by_cases hz : ‖w - a‖ = 0
      · rw [hz, zero_div, Real.log_zero, mul_zero] at hb
        exact hb.trans (by positivity)
      · have hp : 0 < ‖w - a‖ / ρ := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hρ
        have hl := Real.log_le_sub_one_of_pos hp
        have hdiv : ‖w - a‖ / ρ ≤ (ρ + 3 * r / 2) / ρ :=
          (div_le_div_iff_of_pos_right hρ).2 hd
        have heq : (ρ + 3 * r / 2) / ρ - 1 = 3 * r / (2 * ρ) := by
          field_simp
          ring
        have hf : 2 * (3 * r / (2 * ρ)) = 3 * r / ρ := by
          field_simp
        linarith
    have hh : HarmonicOnNhd b.ψ (Metric.ball z (r / 2)) :=
      fun w hw => b.harmonicAt_exterior (hball hw)
    have he := hdisk b.ψ (show 0 < r / 2 by positivity)
      (show 0 ≤ 3 * r / ρ by positivity) hh hψ
    have heq : (2 * Real.exp 2) * (3 * r / ρ) / (r / 2) =
        (2 * Real.exp 2) * 6 / ρ := by
      field_simp
      ring
    rw [heq] at he
    exact he
  · refine ⟨0, le_rfl, ?_⟩
    intro r hr t
    exact (hρ (lt_trans hr.1 hr.2)).elim

#print axioms BubbleSolution.pohozaev_offset_partial_bound

/-- A linear bound for the real part on the right half-plane has nonnegative coefficient. -/
theorem pohozaev_halfPlane_bound_nonneg (F : ℂ → ℂ) {C : ℝ}
    (hbound : ∀ w : ℂ, 0 < w.re → |(F w).re| ≤ C * w.re) : 0 ≤ C := by
  have h := hbound 1 (by norm_num)
  have h' : |(F 1).re| ≤ C := by simpa using h
  exact (abs_nonneg _).trans h'

#print axioms pohozaev_halfPlane_bound_nonneg

/-- The two sharp half-plane derivative bounds determine a real derivative. -/
theorem pohozaev_halfPlane_deriv_of_two_bounds (C a : ℝ) (d : ℂ)
    (hp : ‖(C : ℂ) + d‖ ≤ C + a)
    (hm : ‖(C : ℂ) - d‖ ≤ C - a) : d = (a : ℂ) := by
  have hpre := Complex.re_le_norm ((C : ℂ) + d)
  have hmre := Complex.re_le_norm ((C : ℂ) - d)
  have hdre : d.re = a := by
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hpre hmre
    linarith
  have hnorm : ‖(C : ℂ) + d‖ = C + a := by
    simp only [Complex.add_re, Complex.ofReal_re, hdre] at hpre
    linarith
  have hsq := Complex.sq_norm ((C : ℂ) + d)
  rw [hnorm] at hsq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add, hdre] at hsq
  have hdim : d.im = 0 := by nlinarith [sq_nonneg d.im]
  apply Complex.ext <;> simp [hdre, hdim]

#print axioms pohozaev_halfPlane_deriv_of_two_bounds

/-- The Cayley transform based at a right half-plane point maps that half-plane
into the closed unit disk. -/
theorem pohozaev_halfPlane_cayley_norm (w a : ℂ) (hw : 0 ≤ w.re) (ha : 0 ≤ a.re) :
    ‖w - a‖ ≤ ‖w + star a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hw ha]

#print axioms pohozaev_halfPlane_cayley_norm

/-- The inverse Cayley map sends the open unit disk into the right half-plane. -/
theorem pohozaev_halfPlane_cayley_re_pos (z : ℂ) (hz : ‖z‖ < 1) :
    0 < (((1 : ℂ) + z) / (1 - z)).re := by
  have hn : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    subst z
    norm_num at hz
  have heq : (((1 : ℂ) + z) / (1 - z)).re =
      (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    calc
      (((1 : ℂ).re + z.re) * ((1 : ℂ).re - z.re) +
          ((1 : ℂ).im + z.im) * ((1 : ℂ).im - z.im)) / ‖(1 : ℂ) - z‖ ^ 2 =
          (1 - (z.re * z.re + z.im * z.im)) / ‖(1 : ℂ) - z‖ ^ 2 := by
            congr 1
            simp
            ring
      _ = (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z‖ ^ 2 := by
        simp [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [heq]
  apply div_pos
  · nlinarith [norm_nonneg z]
  · exact sq_pos_of_pos (norm_pos_iff.mpr hn)

/-- A target Cayley transform maps the right half-plane into the closed unit disk. -/
theorem pohozaev_halfPlane_cayley_disk (w a : ℂ) (hw : 0 ≤ w.re) (ha : 0 < a.re) :
    ‖(w - a) / (w + star a)‖ ≤ 1 := by
  rw [norm_div]
  exact div_le_one_of_le₀ (pohozaev_halfPlane_cayley_norm w a hw ha.le)
    (norm_nonneg _)

/-- The inverse Cayley map has derivative two at the origin. -/
theorem pohozaev_halfPlane_cayley_hasDerivAt :
    HasDerivAt (fun z : ℂ => (1 + z) / (1 - z)) 2 0 := by
  convert (((hasDerivAt_id' (0 : ℂ)).const_add 1).fun_div
    ((hasDerivAt_id' (0 : ℂ)).const_sub 1) (by norm_num)) using 1
  norm_num

/-- Derivative at zero of the Cayley-conjugated holomorphic map. -/
theorem pohozaev_halfPlane_cayley_composite_deriv (H : ℂ → ℂ) (d : ℂ)
    (hH : HasDerivAt H d 1) (hn : H 1 + star (H 1) ≠ 0) :
    HasDerivAt (fun z : ℂ =>
      (H ((1 + z) / (1 - z)) - H 1) /
        (H ((1 + z) / (1 - z)) + star (H 1)))
      ((2 * d) / (H 1 + star (H 1))) 0 := by
  have hg : HasDerivAt (fun z : ℂ => H ((1 + z) / (1 - z))) (d * 2) 0 := by
    have hH' : HasDerivAt H d (((1 : ℂ) + 0) / (1 - 0)) := by simpa using hH
    have h := hH'.comp 0 pohozaev_halfPlane_cayley_hasDerivAt
    simpa [Function.comp_def] using h
  convert ((hg.sub_const (H 1)).fun_div (hg.add_const (star (H 1))) (by simpa using hn)) using 1
  simp
  field_simp [hn]

/-- Schwarz's lemma in a form suited to a normalized half-plane derivative. -/
theorem pohozaev_halfPlane_schwarz_bound (G : ℂ → ℂ) (d : ℂ) (a : ℝ)
    (ha : 0 < a) (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hzero : G 0 = 0)
    (hmap : Set.MapsTo G (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hder : HasDerivAt G (d / (a : ℂ)) 0) : ‖d‖ ≤ a := by
  have hs : ‖deriv G 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hG (by simpa [hzero] using hmap) (by norm_num)
  have hd : ‖d‖ / a ≤ 1 := by
    simpa [hder.deriv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using hs
  exact (div_le_one ha).mp hd

/-- The Cayley conjugate of a positive-real-part map is bounded by one on the disk. -/
theorem pohozaev_halfPlane_cayley_composite_norm (H : ℂ → ℂ)
    (hH : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re) (hbase : 0 < (H 1).re)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ‖(H ((1 + z) / (1 - z)) - H 1) /
      (H ((1 + z) / (1 - z)) + star (H 1))‖ ≤ 1 :=
  pohozaev_halfPlane_cayley_disk _ _ (hH _ (pohozaev_halfPlane_cayley_re_pos z hz)) hbase

/-- The Cayley conjugate is differentiable throughout the unit disk. -/
theorem pohozaev_halfPlane_cayley_composite_diff (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H {w : ℂ | 0 < w.re})
    (hpos : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re) (hbase : 0 < (H 1).re) :
    DifferentiableOn ℂ (fun z : ℂ =>
      (H ((1 + z) / (1 - z)) - H 1) /
        (H ((1 + z) / (1 - z)) + star (H 1))) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hn : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    subst z
    norm_num at hz'
  have hc : DifferentiableAt ℂ (fun z : ℂ => (1 + z) / (1 - z)) z := by
    fun_prop
  have hw := pohozaev_halfPlane_cayley_re_pos z hz'
  have hcomp := (hH _ hw).differentiableAt.comp z hc
  have hd : H ((1 + z) / (1 - z)) + star (H 1) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
    have hh := hpos _ hw
    linarith
  exact ((hcomp.sub_const (H 1)).div (hcomp.add_const (star (H 1))) hd).differentiableWithinAt

/-- The sharp derivative estimate for maps with strictly positive real part. -/
theorem pohozaev_halfPlane_positive_deriv (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H {w : ℂ | 0 < w.re})
    (hpos : ∀ w : ℂ, 0 < w.re → 0 < (H w).re) :
    ‖deriv H 1‖ ≤ (H 1).re := by
  let G : ℂ → ℂ := fun z => (H ((1 + z) / (1 - z)) - H 1) /
    (H ((1 + z) / (1 - z)) + star (H 1))
  have hb : 0 < (H 1).re := hpos 1 (by norm_num)
  have hp : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re := fun w hw => (hpos w hw).le
  have hn : H 1 + star (H 1) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
    linarith
  have hd : HasDerivAt G (deriv H 1 / ((H 1).re : ℂ)) 0 := by
    have hc := pohozaev_halfPlane_cayley_composite_deriv H (deriv H 1)
      ((hH 1 (by norm_num)).differentiableAt.hasDerivAt) hn
    convert hc using 1
    rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have ha : ((H 1).re : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [ha]
  apply pohozaev_halfPlane_schwarz_bound G (deriv H 1) (H 1).re hb
  · exact pohozaev_halfPlane_cayley_composite_diff H hH hp hb
  · simp [G]
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simpa [G, Metric.mem_closedBall, dist_zero_right] using
      pohozaev_halfPlane_cayley_composite_norm H hp hb z hz'
  · exact hd

/-- The sharp estimate extends to maps with nonnegative real part by regularization. -/
theorem pohozaev_halfPlane_nonnegative_deriv (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H {w : ℂ | 0 < w.re})
    (hpos : ∀ w : ℂ, 0 < w.re → 0 ≤ (H w).re) :
    ‖deriv H 1‖ ≤ (H 1).re := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let Hε : ℂ → ℂ := fun z => H z + (ε : ℂ)
  have ha : AnalyticOnNhd ℂ Hε {w : ℂ | 0 < w.re} := by
    intro w hw
    exact (hH w hw).add analyticAt_const
  have hp : ∀ w : ℂ, 0 < w.re → 0 < (Hε w).re := by
    intro w hw
    have hh := hpos w hw
    simp only [Hε, Complex.add_re, Complex.ofReal_re]
    linarith
  have hs := pohozaev_halfPlane_positive_deriv Hε ha hp
  simpa [Hε, deriv_add_const, Complex.add_re, Complex.ofReal_re] using hs

/-- An analytic function on the right half-plane whose real part is bounded by
a multiple of the distance to the axis has constant, real derivative. -/
theorem pohozaev_halfPlane_deriv (F : ℂ → ℂ) {C : ℝ}
    (hF : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re})
    (hbound : ∀ w : ℂ, 0 < w.re → |(F w).re| ≤ C * w.re) :
    deriv F 1 = ((F 1).re : ℂ) := by
  let Hp : ℂ → ℂ := fun z => (C : ℂ) * z + F z
  let Hm : ℂ → ℂ := fun z => (C : ℂ) * z - F z
  have hap : AnalyticOnNhd ℂ Hp {w : ℂ | 0 < w.re} := by
    intro w hw
    exact (analyticAt_const.mul analyticAt_id).add (hF w hw)
  have ham : AnalyticOnNhd ℂ Hm {w : ℂ | 0 < w.re} := by
    intro w hw
    exact (analyticAt_const.mul analyticAt_id).sub (hF w hw)
  have hpp : ∀ w : ℂ, 0 < w.re → 0 ≤ (Hp w).re := by
    intro w hw
    have h := (abs_le.mp (hbound w hw)).1
    simp only [Hp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hpm : ∀ w : ℂ, 0 < w.re → 0 ≤ (Hm w).re := by
    intro w hw
    have h := (abs_le.mp (hbound w hw)).2
    simp only [Hm, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hl : DifferentiableAt ℂ (fun z : ℂ => (C : ℂ) * z) 1 := by fun_prop
  have hf : DifferentiableAt ℂ F 1 := (hF 1 (by norm_num)).differentiableAt
  have hp : ‖(C : ℂ) + deriv F 1‖ ≤ C + (F 1).re := by
    have hest := pohozaev_halfPlane_nonnegative_deriv Hp hap hpp
    have hd : deriv Hp 1 = deriv (fun z : ℂ => (C : ℂ) * z) 1 + deriv F 1 := by
      with_unfolding_all exact deriv_add hl hf
    rw [hd, deriv_const_mul_id] at hest
    simpa only [Hp, mul_one, Complex.add_re, Complex.ofReal_re] using hest
  have hm : ‖(C : ℂ) - deriv F 1‖ ≤ C - (F 1).re := by
    have hest := pohozaev_halfPlane_nonnegative_deriv Hm ham hpm
    have hd : deriv Hm 1 = deriv (fun z : ℂ => (C : ℂ) * z) 1 - deriv F 1 := by
      with_unfolding_all exact deriv_sub hl hf
    rw [hd, deriv_const_mul_id] at hest
    simpa only [Hm, mul_one, Complex.sub_re, Complex.ofReal_re] using hest
  exact pohozaev_halfPlane_deriv_of_two_bounds C (F 1).re (deriv F 1) hp hm

/-- When the complex gradient tends to a multiple of the conjugate normal,
that multiple is the right derivative of the potential on the normal ray. -/
private theorem pohozaev_normal_ray_slope (D : JordanInterior) (u : ℂ → ℝ)
    (hu : Continuous u) (hh : HarmonicOnNhd u D.exterior) (t : ℝ) {a ρ : ℝ}
    (hρ : 0 < ρ) (hext : ∀ r ∈ Ioo (0 : ℝ) ρ, D.pohozaevOffset r t ∈ D.exterior)
    (hlim : Tendsto (fun r => pohozaevComplexPartial u (D.pohozaevOffset r t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) * star (D.normal t)))) :
    Tendsto (slope (fun r => u (D.pohozaevOffset r t)) 0) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  let γ : ℝ → ℂ := fun r => D.pohozaevOffset r t
  have hγ : ∀ r, HasDerivAt γ (D.normal t) r := by
    intro r
    simpa [γ, JordanInterior.pohozaevOffset] using
      ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (D.normal t)).const_add (D.curve t)
  have hd : ∀ r ∈ Ioo (0 : ℝ) ρ,
      HasDerivAt (u ∘ γ) ((pohozaevComplexPartial u (γ r) * D.normal t).re) r := by
    intro r hr
    exact pohozaev_complex_partial_hasDerivAt_comp u
      ((hh _ (hext r hr)).1.differentiableAt (by norm_num)) (hγ r)
  have hdlim : Tendsto (fun r => deriv (u ∘ γ) r) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hr := (Complex.continuous_re.tendsto _).comp (hlim.mul_const (D.normal t))
    rw [mul_assoc, Complex.star_def, Complex.conj_mul', D.pohozaev_normal_norm,
      Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re] at hr
    apply hr.congr'
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (hd r hr).deriv.symm
  have hright : HasDerivWithinAt (u ∘ γ) a (Ici 0) 0 := by
    have hc : Continuous γ := by
      simp only [γ, JordanInterior.pohozaevOffset]
      fun_prop
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (hu.comp hc).continuousAt.continuousWithinAt (Ioo_mem_nhdsGT hρ) hdlim
  exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hright.Ioi_of_Ici

/-- The complex gradient on an outward normal ray converges almost everywhere
to the conjugate of the normal vector times the given normal derivative. -/
theorem BubbleSolution.pohozaev_offset_partial_trace (b : BubbleSolution) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hout : ∀ t, Metric.ball (b.domain.curve t + (ρ : ℂ) * b.domain.normal t) ρ ⊆
      b.domain.exterior)
    (_hbarrier : ∀ t z, z ∈ b.domain.exterior →
      |b.ψ z| ≤ 2 * Real.log (‖z - (b.domain.curve t - (ρ : ℂ) * b.domain.normal t)‖ / ρ))
    (_hhalf : ∀ (F : ℂ → ℂ) {C : ℝ}, AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} →
      (∀ w : ℂ, 0 < w.re → |(F w).re| ≤ C * w.re) → deriv F 1 = ((F 1).re : ℂ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r => pohozaevComplexPartial b.ψ (b.domain.pohozaevOffset r t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((b.normalDerivative t : ℂ) * star (b.domain.normal t))) := by
  clear _hbarrier _hhalf
  obtain ⟨T⟩ := rigidity_boundary_normal_on_frontier b.domain
  let u := b.domain.exterior.indicator b.ψ
  have hu : Continuous u := b.pohozaev_zero_extension_continuous
  have hagree : ∀ z ∈ b.domain.exterior, u =ᶠ[𝓝 z] b.ψ := by
    intro z hz
    filter_upwards [b.domain.exterior_isOpen.mem_nhds hz] with w hw
    exact Set.indicator_of_mem hw b.ψ
  have hh : HarmonicOnNhd u b.domain.exterior := by
    intro z hz
    exact (harmonicAt_congr_nhds (hagree z hz)).2 (b.harmonicAt_exterior hz)
  have hzero : ∀ p ∈ range b.domain.curve, u p = 0 := by
    intro p hp
    have hf : p ∈ frontier b.domain.interior := by rwa [b.domain.boundary_eq]
    have hnot : p ∉ b.domain.exterior := fun he => he (frontier_subset_closure hf)
    exact Set.indicator_of_notMem hnot b.ψ
  have hin : ∀ t, Metric.ball (b.domain.curve t - (T.radius : ℂ) * b.domain.normal t)
      T.radius ⊆ b.domain.interior := by
    intro t
    simpa only [T.normal_curve] using T.inner_disk (b.domain.curve t) (mem_range_self t)
  have hlog : ∀ p ∈ range b.domain.curve, ∀ w ∈ closure b.domain.exterior,
      |u w| ≤ 2 * Real.log (‖w - (p - (T.radius : ℂ) * T.normal p)‖ / T.radius) := by
    rintro _ ⟨t, rfl⟩ w hw
    rw [T.normal_curve]
    by_cases hwe : w ∈ b.domain.exterior
    · rw [show u w = b.ψ w from Set.indicator_of_mem hwe b.ψ]
      exact b.pohozaev_log_barrier T.radius_pos hin t w hwe
    · have hd : closure b.domain.exterior ⊆
          {z : ℂ | T.radius ≤ ‖z - (b.domain.curve t - (T.radius : ℂ) * b.domain.normal t)‖} := by
        apply closure_minimal
        · exact fun z hz => b.domain.pohozaev_exterior_tangent_distance hin t hz
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      rw [show u w = 0 from Set.indicator_of_notMem hwe b.ψ, abs_zero]
      exact mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div₀ T.radius_pos).2 (hd hw)))
  obtain ⟨a, P, _, _, _, hP, _, hradial⟩ :=
    rigidity_tangent_disk_gradient_trace b.domain T u hu hh hzero hlog
  filter_upwards [b.normal_trace_ae] with t ht
  have hp : b.domain.curve t ∈ range b.domain.curve := mem_range_self t
  have hext : ∀ r ∈ Ioo (0 : ℝ) ρ, b.domain.pohozaevOffset r t ∈ b.domain.exterior :=
    fun r hr => b.domain.pohozaev_offset_exterior hout r hr t
  have hlim : Tendsto (fun r => pohozaevComplexPartial u (b.domain.pohozaevOffset r t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((a (b.domain.curve t) : ℂ) * star (b.domain.normal t))) := by
    have hmap : Tendsto (fun r : ℝ => (b.domain.curve t, r)) (𝓝[>] (0 : ℝ))
        (𝓝[(range b.domain.curve) ×ˢ Ioc (0 : ℝ) (T.radius / 2)] (b.domain.curve t, 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun r : ℝ => (b.domain.curve t, r)) := by fun_prop
        exact hc.continuousAt.continuousWithinAt
      · filter_upwards [Ioc_mem_nhdsGT (half_pos T.radius_pos)] with r hr
        exact ⟨hp, hr⟩
    simpa only [Function.comp_def, T.normal_curve, hP _ hp, JordanInterior.pohozaevOffset]
      using (hradial _ hp).comp hmap
  have hquot : Tendsto (slope (fun r => u (b.domain.pohozaevOffset r t)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (b.normalDerivative t)) := by
    have hz : u (b.domain.pohozaevOffset 0 t) = 0 := by
      simpa [JordanInterior.pohozaevOffset] using hzero _ hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := ht ε hε
    filter_upwards [Ioo_mem_nhdsGT hρ, Ioo_mem_nhdsGT hδ] with r hr hrδ
    rw [Real.dist_eq, slope_def_field, hz, sub_zero, sub_zero,
      show u (b.domain.pohozaevOffset r t) = b.ψ (b.domain.pohozaevOffset r t)
        from Set.indicator_of_mem (hext r hr) b.ψ]
    exact hbound r hrδ.1 hrδ.2
  have ha := tendsto_nhds_unique
    (pohozaev_normal_ray_slope b.domain u hu hh t hρ hext hlim) hquot
  rw [ha] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  simp only [pohozaevComplexPartial, (hagree _ (hext r hr)).fderiv_eq (𝕜 := ℝ)]

#print axioms BubbleSolution.pohozaev_offset_partial_trace

#print axioms JordanInterior.pohozaev_tangent_disks
#print axioms JordanInterior.pohozaev_offset_exterior

end RigidityBubbles

#print axioms RigidityBubbles.pohozaev_halfPlane_deriv
