module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import RigidityBubbles.Geometry.PohozaevBoundary
public import RigidityBubbles.Geometry.PohozaevAnalytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exterior inverse logarithmic potential

Potential and tangent-ball barrier ingredients for `thm:globalWe3`
(Theorem 1.1). This route replaces the paper's boundary smoothness upgrade
by Poisson estimates. No centering condition is imposed.
-/

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- The analytic inverse and its continuous zero-extended logarithmic
potential for `thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_inverse_log_potential (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) :
    ∃ J : ℂ → ℂ, ∃ u : ℂ → ℝ,
      AnalyticOnNhd ℂ J D.exterior ∧
      (∀ z ∈ exteriorDisk, J (F.φ z) = z) ∧
      (∀ w ∈ D.exterior, F.φ (J w) = w ∧ J w ∈ exteriorDisk) ∧
      Continuous u ∧ HarmonicOnNhd u D.exterior ∧
      (∀ w ∈ D.exterior, u w = Real.log ‖J w‖ ∧ 0 < u w) ∧
      (∀ w ∉ D.exterior, u w = 0) ∧
      (∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ →
        |u w - Real.log ‖w‖| ≤ C) := by
  classical
  have hopen : IsOpen exteriorDisk := by
    simpa [exteriorDisk] using (isOpen_lt continuous_const continuous_norm :
      IsOpen {z : ℂ | (1 : ℝ) < ‖z‖})
  have hb : Set.BijOn F.φ exteriorDisk D.exterior := by
    simpa [JordanInterior.exterior] using F.bijective
  obtain ⟨J, hJa, hJb, hJi⟩ := analytic_inverse_of_bijOn hopen F.analytic hb
    (deriv_ne_zero_of_analyticOnNhd_injOn hopen F.analytic hb.injOn)
  let u : ℂ → ℝ := fun w => if w ∈ D.exterior then Real.log ‖J w‖ else 0
  have hextopen : IsOpen D.exterior := isClosed_closure.isOpen_compl
  have hcont : Continuous u := by
    have hcut : ∀ r : ℝ, 1 < r →
        closure (F.φ '' {z | r < ‖z‖}) = F.φ '' {z | r ≤ ‖z‖} := by
      intro r hr
      exact exteriorMap_closure_exterior_image F hr
    have havoid : ∀ (r : ℝ), 1 < r → ∀ w ∉ D.exterior,
        w ∉ closure (F.φ '' {z | r < ‖z‖}) := by
      intro r hr w hw
      rw [hcut r hr]
      rintro ⟨z, hz, rfl⟩
      apply hw
      apply hb.mapsTo
      change 1 < ‖z‖
      exact lt_of_lt_of_le hr hz
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w ∈ D.exterior
    · have hn : J w ≠ 0 := by
        have hnorm : 1 < ‖J w‖ := hJb.mapsTo hw
        intro hzero
        norm_num [hzero] at hnorm
      have hn' : ‖J w‖ ≠ 0 := norm_ne_zero_iff.mpr hn
      have hlogcont : ContinuousAt (fun z : ℂ => Real.log ‖J z‖) w :=
        (hJa w hw).continuousAt.norm.log hn'
      apply hlogcont.congr
      filter_upwards [hextopen.mem_nhds hw] with z hz
      simp [u, hz]
    · apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hlog⟩ := Metric.continuousAt_iff.mp
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)) ε hε
      let r : ℝ := 1 + δ / 2
      have hr : 1 < r := by dsimp [r]; linarith
      have hnear : (closure (F.φ '' {z | r < ‖z‖}))ᶜ ∈ 𝓝 w :=
        isClosed_closure.isOpen_compl.mem_nhds (havoid r hr w hw)
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
      refine ⟨η, hη, ?_⟩
      intro z hz
      have hznot : z ∉ closure (F.φ '' {z | r < ‖z‖}) := hball hz
      by_cases hzext : z ∈ D.exterior
      · have hzlow : 1 < ‖J z‖ := hJb.mapsTo hzext
        have hzupper : ‖J z‖ ≤ r := by
          by_contra h
          apply hznot
          apply subset_closure
          exact ⟨J z, lt_of_not_ge h, hJi.2 hzext⟩
        have hdist : dist ‖J z‖ 1 < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          dsimp [r] at hzupper
          linarith
        have hbound := hlog hdist
        simp only [Real.log_one, Real.dist_eq, sub_zero] at hbound
        simpa [u, hw, hzext, Real.dist_eq] using hbound
      · simpa [u, hw, hzext] using hε
  have hharm : HarmonicOnNhd u D.exterior := by
    intro w hw
    have hn : J w ≠ 0 := by
      have hnorm : 1 < ‖J w‖ := hJb.mapsTo hw
      intro hzero
      norm_num [hzero] at hnorm
    have heq : u =ᶠ[𝓝 w] (fun z => Real.log ‖J z‖) := by
      filter_upwards [hextopen.mem_nhds hw] with z hz
      simp [u, hz]
    exact (harmonicAt_congr_nhds heq).2 ((hJa w hw).harmonicAt_log_norm hn)
  have hgrowth : ∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ →
      |u w - Real.log ‖w‖| ≤ C := by
    obtain ⟨Q, hQa, hQs, hQ⟩ := F.exists_analytic_laurent_regular_part
    have hsub : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ unitDisk := by
      intro z hz
      have hz' : ‖z‖ ≤ (1 / 2 : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt hz' (by norm_num)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2 : ℝ)).exists_bound_of_continuousOn
      (hQa.continuousOn.mono hsub)
    have hMpos : 0 ≤ M := (norm_nonneg (Q 0)).trans (hM 0 (by simp))
    have hcorrection : ∀ z : ℂ, 2 ≤ ‖z‖ →
        ‖F.φ z / (F.c : ℂ) - z‖ ≤ M := by
      intro z hz
      have hzext : z ∈ exteriorDisk := lt_of_lt_of_le (by norm_num) hz
      have hzinv : z⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) := by
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hz
        simpa [Metric.mem_closedBall, dist_zero_right, norm_inv, one_div] using h
      have heq : F.φ z / (F.c : ℂ) - z = Q z⁻¹ := (hQ z hzext).symm
      rw [heq]
      exact hM _ hzinv
    obtain ⟨R₁, hR₁⟩ := exteriorMap_image_contains_exterior F
      (r := max 2 (2 * (M + 1))) (by have := le_max_left (2 : ℝ) (2 * (M + 1)); linarith)
    have hcompare : ∀ w ∈ D.exterior, R₁ < ‖w‖ →
        ‖J w‖ ≤ 2 * (‖w‖ / F.c) ∧ ‖w‖ / F.c ≤ 2 * ‖J w‖ := by
      intro w hw hwR
      obtain ⟨z, hz, hzw⟩ := hR₁ hwR
      change max 2 (2 * (M + 1)) < ‖z‖ at hz
      have hzext : z ∈ exteriorDisk := by
        change 1 < ‖z‖
        have := le_max_left (2 : ℝ) (2 * (M + 1))
        linarith
      have hJw : J w = z := by rw [← hzw]; exact hJi.1 hzext
      have hz2 : 2 ≤ ‖z‖ := le_trans (le_max_left _ _) (le_of_lt hz)
      have hzM : 2 * (M + 1) ≤ ‖z‖ := le_trans (le_max_right _ _) (le_of_lt hz)
      have hc := hcorrection z hz2
      rw [hzw] at hc
      have hnorm := abs_norm_sub_norm_le (F.φ z / (F.c : ℂ)) z
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg F.positive.le, hzw] at hnorm
      rw [hJw]
      have := abs_le.mp (hnorm.trans hc)
      constructor <;> linarith
    refine ⟨|Real.log 2 - Real.log F.c| + |Real.log 2 + Real.log F.c|,
      max (R₁ + 1) 1, ?_⟩
    intro w hw hwR
    have hwlarge : R₁ < ‖w‖ := by
      have := le_max_left (R₁ + 1) (1 : ℝ)
      linarith
    have hwpos : 0 < ‖w‖ := by
      have := le_max_right (R₁ + 1) (1 : ℝ)
      linarith
    have hjpos : 0 < ‖J w‖ := lt_trans zero_lt_one (hJb.mapsTo hw)
    obtain ⟨hleft, hright⟩ := hcompare w hw hwlarge
    have hl := Real.log_le_log hjpos hleft
    have hr := Real.log_le_log (div_pos hwpos F.positive) hright
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (div_pos hwpos F.positive)),
      Real.log_div hwpos.ne' F.positive.ne'] at hl
    rw [Real.log_div hwpos.ne' F.positive.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hjpos.ne'] at hr
    have ha := le_abs_self (Real.log 2 - Real.log F.c)
    have hb' := le_abs_self (Real.log 2 + Real.log F.c)
    rw [show u w = Real.log ‖J w‖ by simp [u, hw]]
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg (Real.log 2 - Real.log F.c),
      abs_nonneg (Real.log 2 + Real.log F.c)]
  refine ⟨J, u, hJa, ?_, ?_, hcont, hharm, ?_, ?_, hgrowth⟩
  · intro z hz
    exact hJi.1 hz
  · intro w hw
    exact ⟨hJi.2 hw, hJb.mapsTo hw⟩
  · intro w hw
    have hz : 1 < ‖J w‖ := hJb.mapsTo hw
    exact ⟨by simp [u, hw], by simpa [u, hw] using Real.log_pos hz⟩
  · intro w hw
    simp [u, hw]

#print axioms rigidity_exterior_inverse_log_potential

/-- Logarithmic complex partial and inverse derivative identity for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_inverse_log_complex_partial (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (J : ℂ → ℂ) (u : ℂ → ℝ)
    (hJ : AnalyticOnNhd ℂ J D.exterior)
    (hinv : ∀ z ∈ exteriorDisk, J (F.φ z) = z)
    (hJext : ∀ w ∈ D.exterior, J w ∈ exteriorDisk)
    (hu : ∀ w ∈ D.exterior, u w = Real.log ‖J w‖) :
    (∀ w ∈ D.exterior, pohozaevComplexPartial u w = deriv J w / J w) ∧
    (∀ z ∈ exteriorDisk,
      pohozaevComplexPartial u (F.φ z) * z * deriv F.φ z = 1) := by
  have hpartial : ∀ w ∈ D.exterior,
      pohozaevComplexPartial u w = deriv J w / J w := by
    intro w hw
    have hn : J w ≠ 0 := by
      have hnorm : 1 < ‖J w‖ := hJext w hw
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hnorm))
    let A : ℂ → ℂ := fun z =>
      Complex.log ((J w)⁻¹ * J z) + (Real.log ‖J w‖ : ℂ)
    have hA : HasDerivAt A (deriv J w / J w) w := by
      have hj := (hJ w hw).differentiableAt.hasDerivAt
      have hs : (J w)⁻¹ * J w ∈ Complex.slitPlane := by
        simp [hn]
      have hd := (hj.const_mul (J w)⁻¹).clog hs
      have hd' := hd.add_const (Real.log ‖J w‖ : ℂ)
      simpa [A, hn, div_eq_mul_inv, mul_comm] using hd'
    have he : u =ᶠ[𝓝 w] fun z => (A z).re := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hw] with z hz
      have hnz : J z ≠ 0 := by
        have hnorm : 1 < ‖J z‖ := hJext z hz
        exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hnorm))
      rw [hu z hz]
      simp only [A, Complex.add_re, Complex.ofReal_re, Complex.log_re,
        norm_mul, norm_inv]
      rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hn))
        (norm_ne_zero_iff.mpr hnz), Real.log_inv]
      ring
    rw [rigidity_complex_partial_of_analytic_real_part u A w hA.differentiableAt he,
      hA.deriv]
  refine ⟨hpartial, ?_⟩
  intro z hz
  have hopen : IsOpen exteriorDisk := by
    simpa [exteriorDisk] using (isOpen_lt continuous_const continuous_norm :
      IsOpen {z : ℂ | (1 : ℝ) < ‖z‖})
  have hFz : F.φ z ∈ D.exterior := by
    simpa [JordanInterior.exterior] using F.bijective.mapsTo hz
  have hderiv : deriv J (F.φ z) * deriv F.φ z = 1 := by
    have hFd := (F.analytic z hz).differentiableAt.hasDerivAt
    have hJd := (hJ (F.φ z) hFz).differentiableAt.hasDerivAt
    have hcomp := hJd.comp z hFd
    have heq : (fun x => J (F.φ x)) =ᶠ[𝓝 z] id := by
      filter_upwards [hopen.mem_nhds hz] with x hx
      exact hinv x hx
    exact hcomp.unique ((hasDerivAt_id z).congr_of_eventuallyEq heq)
  have hz0 : z ≠ 0 := by
    have hz' : 1 < ‖z‖ := hz
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz'))
  rw [hpartial _ hFz, hinv z hz]
  field_simp
  exact hderiv

#print axioms rigidity_inverse_log_complex_partial

/-- Upper logarithmic barrier from an interior tangent disk for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_inner_disk_log_barrier (D : JordanInterior)
    (u : ℂ → ℝ) (ρ : ℝ) (t : ℝ)
    (hρ : 0 < ρ)
    (hball : Metric.ball (D.curve t - (ρ : ℂ) * D.normal t) ρ ⊆ D.interior)
    (hcont : Continuous u) (hharm : HarmonicOnNhd u D.exterior)
    (_hnonneg : ∀ w ∈ D.exterior, 0 ≤ u w)
    (hzero : ∀ w ∈ range D.curve, u w = 0)
    (hinfty : ∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ →
      |u w - Real.log ‖w‖| ≤ C) :
    ∀ w ∈ closure D.exterior,
      u w ≤ 2 * Real.log (‖w - (D.curve t - (ρ : ℂ) * D.normal t)‖ / ρ) := by
  let a : ℂ := D.curve t - (ρ : ℂ) * D.normal t
  let v : ℂ → ℝ := fun w => 2 * Real.log (‖w - a‖ / ρ)
  obtain ⟨C, S, hrem⟩ := hinfty
  have houter : ∃ R₀ : ℝ, ∀ w ∈ D.exterior, R₀ ≤ ‖w‖ → u w ≤ v w := by
    have habs : ∃ R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ →
        |u w| ≤ 2 * Real.log (‖w - a‖ / ρ) := by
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
      have hψ : |u w| ≤ C + Real.log ‖w‖ := by
        have ht := abs_add_le (u w - Real.log ‖w‖) (Real.log ‖w‖)
        rw [sub_add_cancel, abs_of_nonneg hlog] at ht
        linarith [hrem w hw (le_of_lt hS')]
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
    obtain ⟨R, hR⟩ := habs
    exact ⟨R, fun w hw hRw => (le_abs_self (u w)).trans (hR w hw hRw)⟩
  have hdist : ∀ w ∈ closure D.exterior, ρ ≤ ‖w - a‖ := by
    change closure D.exterior ⊆ {w : ℂ | ρ ≤ ‖w - a‖}
    apply closure_minimal
    · intro w hw
      change ρ ≤ ‖w - a‖
      by_contra h
      have hwball : w ∈ Metric.ball a ρ := by
        simpa only [Metric.mem_ball, dist_eq_norm] using (not_le.mp h)
      change w ∉ closure D.interior at hw
      exact hw (subset_closure (hball hwball))
    · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hvAt : ∀ w ∈ closure D.exterior, HarmonicAt v w := by
    intro w hw
    apply pohozaev_log_tangent_harmonicAt hρ
    intro hwa
    have h := hdist w hw
    rw [hwa, sub_self, norm_zero] at h
    exact (not_le_of_gt hρ) h
  have hmain : ∀ z ∈ D.exterior, u z ≤ v z := by
    intro z hz
    obtain ⟨R₀, hR₀⟩ := houter
    let R : ℝ := max R₀ (‖z‖ + 1)
    let U : Set ℂ := D.exterior ∩ Metric.ball 0 R
    have hopen : IsOpen U := D.exterior_isOpen.inter Metric.isOpen_ball
    have hbounded : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
    have hzU : z ∈ U := by
      refine ⟨hz, Metric.mem_ball.mpr ?_⟩
      rw [dist_zero_right]
      exact lt_of_lt_of_le (by linarith : ‖z‖ < ‖z‖ + 1) (le_max_right R₀ _)
    have hsub : closure U ⊆ closure D.exterior := closure_mono inter_subset_left
    have hvc : ContinuousOn v (closure U) := fun w hw =>
      (hvAt w (hsub hw)).1.continuousAt.continuousWithinAt
    have hvh : HarmonicOnNhd v U := fun w hw => hvAt w (hsub (subset_closure hw))
    have hfront : ∀ w ∈ frontier U, u w ≤ v w := by
      intro w hw
      by_cases hwe : w ∈ D.exterior
      · have hwb : w ∈ frontier (Metric.ball (0 : ℂ) R) := by
          rcases frontier_inter_subset D.exterior (Metric.ball (0 : ℂ) R) hw with hi | ho
          · have hwi : w ∈ interior D.exterior := by
              simpa only [D.exterior_isOpen.interior_eq] using hwe
            exact (Set.disjoint_left.mp disjoint_interior_frontier hwi hi.1).elim
          · exact ho.2
        have hnorm : ‖w‖ = R := by
          simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hwb
        apply hR₀ w hwe
        rw [hnorm]
        exact le_max_left R₀ _
      · have hwc : w ∈ closure D.exterior := hsub (frontier_subset_closure hw)
        have hwf : w ∈ frontier D.exterior := by
          rw [D.exterior_isOpen.frontier_eq]
          exact ⟨hwc, hwe⟩
        have hwi : w ∈ frontier D.interior := by
          have h : w ∈ frontier (closure D.interior) := by
            simpa only [JordanInterior.exterior, frontier_compl] using hwf
          exact frontier_closure_subset h
        rw [D.boundary_eq] at hwi
        rw [hzero w hwi]
        exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div₀ hρ).2 (hdist w hwc)))
    have huh : HarmonicOnNhd u U := fun w hw => hharm w hw.1
    have h := pohozaev_harmonic_nonpos_of_frontier hopen hbounded
      (hcont.continuousOn.sub hvc) (huh.sub hvh)
      (fun w hw => sub_nonpos.mpr (hfront w hw)) hzU
    exact sub_nonpos.mp h
  intro w hw
  exact le_on_closure hmain hcont.continuousOn
    (fun x hx => (hvAt x hx).1.continuousAt.continuousWithinAt) hw

#print axioms rigidity_exterior_inner_disk_log_barrier

end RigidityBubbles
