module

public import RigidityBubbles.Conformal.ExteriorBoundaryPotential
public import RigidityBubbles.Geometry.TangentDiskPoisson
public import RigidityBubbles.Geometry.CollarLimit
public import RigidityBubbles.Geometry.FilledClosure
public import Mathlib.Topology.UniformSpace.HeineCantor
public import RigidityBubbles.Conformal.ExteriorLevelSets

/-!
# Collar extensions of exterior conformal maps

Collar contracts for `thm:globalWe3` (Theorem 1.1). The construction
uses uniform normal limits and inverse identities in place of the paper's
free-boundary smoothness upgrade.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RigidityBubbles

/-- Uniform upper and positive lower bounds in a boundary collar for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_boundary_gradient_collar_bounds (D : JordanInterior)
    (P : ℂ → ℂ) (hcont : ContinuousOn P (closure D.exterior))
    (hne : ∀ p ∈ range D.curve, P p ≠ 0) :
    ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧
      ∀ w ∈ closure D.exterior,
        (∃ p ∈ range D.curve, dist w p < δ) → m ≤ ‖P w‖ ∧ ‖P w‖ ≤ M := by
  have hcompact : IsCompact (range D.curve) := by
    rw [← D.boundary_eq]
    have hb : Bornology.IsBounded D.interior :=
      isBounded_iff_forall_norm_le.mpr D.interior_bounded
    exact hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hsub : range D.curve ⊆ closure D.exterior := by
    intro p hp
    have hp' : p ∈ frontier D.interior := D.boundary_eq ▸ hp
    change p ∈ closure (closure D.interior)ᶜ
    rw [closure_compl]
    exact D.frontier_not_mem_interior_closure hp'
  have hc : ContinuousOn (fun p => ‖P p‖) (range D.curve) :=
    (hcont.mono hsub).norm
  have hnonempty : (range D.curve).Nonempty := ⟨D.curve 0, mem_range_self 0⟩
  obtain ⟨pmin, hpmin, hmin⟩ := hcompact.exists_isMinOn hnonempty hc
  obtain ⟨pmax, hpmax, hmax⟩ := hcompact.exists_isMaxOn hnonempty hc
  have hpos : 0 < ‖P pmin‖ := norm_pos_iff.mpr (hne pmin hpmin)
  have hnear : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ closure D.exterior,
      ∀ p ∈ range D.curve, dist w p < δ →
        |‖P w‖ - ‖P p‖| < ‖P pmin‖ / 2 := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcompact.isBounded
    let K : Set ℂ := closure D.exterior ∩ Metric.closedBall 0 (R + 1)
    have hK : IsCompact K := by
      apply (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset
      · exact isClosed_closure.inter Metric.isClosed_closedBall
      · exact inter_subset_right
    have huc : UniformContinuousOn (fun z => ‖P z‖) K :=
      hK.uniformContinuousOn_of_continuous ((hcont.mono inter_subset_left).norm)
    obtain ⟨ε, hε, hεprop⟩ := Metric.uniformContinuousOn_iff.mp huc
      (‖P pmin‖ / 2) (by linarith)
    refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
    intro w hw p hp hwp
    have hwp1 : dist w p < 1 := lt_of_lt_of_le hwp (min_le_right _ _)
    have hpnorm : ‖p‖ ≤ R := hR p hp
    have hwnorm : ‖w‖ ≤ R + 1 := by
      have htriangle := norm_add_le (w - p) p
      have hdist : ‖w - p‖ < 1 := by simpa [dist_eq_norm] using hwp1
      simp only [sub_add_cancel] at htriangle
      linarith
    have hpK : p ∈ K := ⟨hsub hp, by simpa [Metric.mem_closedBall, dist_zero_right] using
      (show ‖p‖ ≤ R + 1 by linarith)⟩
    have hwK : w ∈ K := ⟨hw, by simpa [Metric.mem_closedBall, dist_zero_right] using hwnorm⟩
    have h := hεprop w hwK p hpK (lt_of_lt_of_le hwp (min_le_left _ _))
    simpa [Real.dist_eq] using h
  obtain ⟨δ, hδ, hnear⟩ := hnear
  refine ⟨δ, ‖P pmin‖ / 2, ‖P pmax‖ + ‖P pmin‖ / 2,
    hδ, by linarith, ?_⟩
  intro w hw ⟨p, hp, hwp⟩
  have hd := hnear w hw p hp hwp
  have hlow : ‖P pmin‖ ≤ ‖P p‖ := hmin hp
  have hupp : ‖P p‖ ≤ ‖P pmax‖ := hmax hp
  have hd' := abs_lt.mp hd
  constructor <;> linarith

#print axioms rigidity_boundary_gradient_collar_bounds

/-- Extend the inverse map to the closed exterior using bounded normal-path
derivatives, for `thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_inverse_position_extension (D : JordanInterior)
    (T : RigidityTangentGeometry D) (J : ℂ → ℂ) (u : ℂ → ℝ) (P : ℂ → ℂ)
    (hJ : AnalyticOnNhd ℂ J D.exterior)
    (hu : Continuous u) (hzero : ∀ p ∈ range D.curve, u p = 0)
    (hlog : ∀ w ∈ D.exterior, u w = Real.log ‖J w‖ ∧ J w ≠ 0)
    (hP : ContinuousOn P (closure D.exterior))
    (hderiv : ∀ w ∈ D.exterior, deriv J w = J w * P w) :
    ∃ Jbar : ℂ → ℂ, ContinuousOn Jbar (closure D.exterior) ∧
      EqOn Jbar J D.exterior ∧
      (∀ p ∈ range D.curve, ‖Jbar p‖ = 1) := by
  classical
  let X : ℂ → ℝ → ℂ := fun p r => p + (r : ℂ) * T.normal p
  let V : ℂ → ℝ → ℂ := fun p r => J (X p r)
  have hrad : ∀ p ∈ range D.curve, ∀ r ∈ Ioo (0 : ℝ) T.radius,
      X p r ∈ D.exterior := by
    intro p hp r hr
    apply T.outer_disk p hp
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : X p r - (p + (T.radius : ℂ) * T.normal p) =
          ((r - T.radius : ℝ) : ℂ) * T.normal p := by
        rw [Complex.ofReal_sub]
        dsimp only [X]
        ring
      rw [hsub, norm_mul, T.normal_unit p hp, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2.le)]
      linarith [hr.1]
    · have hdist : dist (X p r) p = r := by
        simp only [X, dist_eq_norm, add_sub_cancel_left, norm_mul, T.normal_unit p hp,
          mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      intro he
      rw [he, dist_self] at hdist
      exact hr.1.ne hdist
  have hnorm : ∀ z ∈ D.exterior, ‖J z‖ = Real.exp (u z) := by
    intro z hz
    rw [(hlog z hz).1, Real.exp_log (norm_pos_iff.mpr (hlog z hz).2)]
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ range D.curve,
      ∀ r ∈ Ioo (0 : ℝ) T.radius, ‖deriv J (X p r)‖ ≤ M := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_iff_forall_norm_le.mpr D.interior_bounded).closure
    let K : Set ℂ := closure D.exterior ∩ Metric.closedBall 0 (R + T.radius)
    have hK : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) (R + T.radius)).inter_left isClosed_closure
    have hfun : ContinuousOn (fun z => Real.exp (u z) * ‖P z‖) K :=
      hu.rexp.continuousOn.mul (hP.norm.mono inter_subset_left)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfun
    refine ⟨|M|, abs_nonneg _, ?_⟩
    intro p hp r hr
    have hx := hrad p hp r hr
    have hp' : p ∈ frontier D.interior := D.boundary_eq ▸ hp
    have hxK : X p r ∈ K := by
      refine ⟨subset_closure hx, mem_closedBall_zero_iff.mpr ?_⟩
      apply (norm_add_le p ((r : ℂ) * T.normal p)).trans
      rw [norm_mul, T.normal_unit p hp, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact add_le_add (hR p (frontier_subset_closure hp')) hr.2.le
    rw [hderiv _ hx, norm_mul, hnorm _ hx]
    have h := hM (X p r) hxK
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_abs_self _))
  obtain ⟨M, hM, hbound⟩ := hbound
  have hcont : ∀ r ∈ Ioo (0 : ℝ) T.radius,
      ContinuousOn (fun p => V p r) (range D.curve) := by
    intro r hr
    have hc : ContinuousOn (fun p => X p r) (range D.curve) :=
      continuousOn_id.add (T.normal_continuous.const_mul (r : ℂ))
    exact hJ.continuousOn.comp' hc (fun p hp => hrad p hp r hr)
  have hd : ∀ p ∈ range D.curve, ∀ r ∈ Ioo (0 : ℝ) T.radius,
      DifferentiableAt ℝ (V p) r ∧ ‖deriv (V p) r‖ ≤ M := by
    intro p hp r hr
    have hx : HasDerivAt (X p) (T.normal p) r := by
      simpa only [X, id, one_mul] using
        (((hasDerivAt_id (r : ℂ)).comp_ofReal.mul_const (T.normal p)).const_add p)
    have hv : HasDerivAt (V p) (deriv J (X p r) * T.normal p) r :=
      (hJ _ (hrad p hp r hr)).differentiableAt.hasDerivAt.comp r hx
    refine ⟨hv.differentiableAt, ?_⟩
    rw [hv.deriv, norm_mul, T.normal_unit p hp, mul_one]
    exact hbound p hp r hr
  obtain ⟨B, hB, herr, _⟩ := rigidity_bounded_collar_paths_have_continuous_limits
    (range D.curve) V T.radius M T.radius_pos hM hcont hd
  let Jbar : ℂ → ℂ := fun z => if z ∈ D.exterior then J z else B z
  have heq : EqOn Jbar J D.exterior := by
    intro z hz
    exact ite_eq_left hz
  have hJbar : ContinuousOn Jbar (closure D.exterior) := by
    have hboundary : ∀ z ∈ closure D.exterior, z ∉ D.exterior → z ∈ range D.curve := by
      intro z hz hnot
      rw [← D.boundary_eq, D.interior_open.frontier_eq]
      rw [JordanInterior.exterior, closure_compl, D.interior_closure_eq] at hz
      exact ⟨by_contra fun hc => hnot hc, hz⟩
    intro z hz
    by_cases hext : z ∈ D.exterior
    · have hloc : Jbar =ᶠ[𝓝 z] J := by
        filter_upwards [D.exterior_isOpen.mem_nhds hext] with w hw
        exact heq hw
      exact ((hJ z hext).continuousAt.congr_of_eventuallyEq hloc).continuousWithinAt
    have hzbd := hboundary z hz hext
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hB z hzbd) _ hhalf
    obtain ⟨η, hη, hηM⟩ := exists_pos_mul_lt hhalf M
    have hR := T.radius_pos
    refine ⟨min T.radius (min (δ / 2) η), by positivity, ?_⟩
    intro w hw hwz
    rw [lt_min_iff, lt_min_iff] at hwz
    have hzeq : Jbar z = B z := ite_eq_right hext
    rw [hzeq]
    by_cases hwext : w ∈ D.exterior
    · obtain ⟨p, hp, r, hr, hrR, hwp, hdwp, hmin⟩ :=
        T.nearest w hwext ⟨z, hzbd, hwz.1⟩
      have hrle : r ≤ dist w z := hdwp ▸ hmin z hzbd
      have hpz : dist p z < δ := by
        have htri := dist_triangle p w z
        rw [dist_comm p w, hdwp] at htri
        linarith [hwz.2.1]
      have hwr : dist (Jbar w) (B p) ≤ M * r := by
        rw [heq hwext, hwp, dist_eq_norm]
        exact herr p hp r ⟨hr, hrR⟩
      have hrη : r ≤ η := hrle.trans hwz.2.2.le
      have hsmall := (hwr.trans (mul_le_mul_of_nonneg_left hrη hM)).trans_lt hηM
      have htri := dist_triangle (Jbar w) (B p) (B z)
      linarith [hclose hp hpz]
    · have hweq : Jbar w = B w := ite_eq_right hwext
      rw [hweq]
      have hdw : dist w z < δ := by linarith [hwz.2.1]
      exact (hclose (hboundary w hw hwext) hdw).trans (by linarith)
  refine ⟨Jbar, hJbar, heq, ?_⟩
  have hnormeq : EqOn (fun z => ‖Jbar z‖) (fun z => Real.exp (u z)) D.exterior := by
    intro z hz
    exact (congrArg norm (heq hz)).trans (hnorm z hz)
  have hclosed := hnormeq.of_subset_closure hJbar.norm hu.rexp.continuousOn
    subset_closure (by intro z hz; exact hz)
  intro p hp
  have hpcl : p ∈ closure D.exterior := by
    rw [JordanInterior.exterior, closure_compl]
    exact D.frontier_not_mem_interior_closure (D.boundary_eq ▸ hp)
  simpa only [hzero p hp, Real.exp_zero] using hclosed hpcl

#print axioms rigidity_exterior_inverse_position_extension

/-- Source points near the unit circle map into any prescribed exterior
boundary collar, for `thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_map_source_collar (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (u : ℂ → ℝ)
    (_hcont : Continuous u)
    (_hpos : ∀ w ∈ D.exterior, 0 < u w)
    (_hzero : ∀ p ∈ range D.curve, u p = 0)
    (_hmap : ∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 1 + δ →
      ∃ p ∈ range D.curve, dist (F.φ z) p < ε := by
  let V : Set ℂ := ⋃ p ∈ range D.curve, Metric.ball p ε
  let U : Set ℂ := D.interior ∪ V
  have hVopen : IsOpen V := by
    dsimp [V]
    exact isOpen_iUnion fun p => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUopen : IsOpen U := D.interior_open.union hVopen
  have hcover : closure D.interior ⊆ U := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · right
      have hxcurve : x ∈ range D.curve := D.boundary_eq ▸ hx
      dsimp [V]
      apply mem_iUnion.mpr
      refine ⟨x, mem_iUnion.mpr ⟨hxcurve, ?_⟩⟩
      simpa [Metric.mem_ball] using hε
  have hEcompact : IsCompact (closure D.interior) := by
    exact (isBounded_iff_forall_norm_le.mpr D.interior_bounded).isCompact_closure
  let K : ℕ → Set ℂ := fun n => exteriorLevel F (exteriorLevelRadius n) ∩ Uᶜ
  have hKclosed : ∀ n, IsClosed (K n) := by
    intro n
    exact (exteriorLevel_isCompact hEcompact F (exteriorLevelRadius_one_lt n)).isClosed.inter
      hUopen.isClosed_compl
  have hKmono : ∀ n, K (n + 1) ⊆ K n := by
    intro n x hx
    exact ⟨exteriorLevel_antitone_radius_sequence F (Nat.le_succ n) hx.1, hx.2⟩
  have hexists : ∃ n, exteriorLevel F (exteriorLevelRadius n) ⊆ U := by
    by_contra h
    have hn : ∀ n, (K n).Nonempty := by
      intro n
      have hnot : ¬ exteriorLevel F (exteriorLevelRadius n) ⊆ U := by
        intro hs
        exact h ⟨n, hs⟩
      obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hnot
      exact ⟨x, hx, hxU⟩
    have hk0 : IsCompact (K 0) :=
      (exteriorLevel_isCompact hEcompact F (exteriorLevelRadius_one_lt 0)).inter_right
        hUopen.isClosed_compl
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hKmono hn hk0 hKclosed
    have hxE : x ∈ closure D.interior := by
      rw [← exteriorLevel_iInter_eq F]
      exact mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)
    exact (mem_iInter.mp hx 0).2 (hcover hxE)
  obtain ⟨n, hn⟩ := hexists
  refine ⟨exteriorLevelRadius n - 1, by have := exteriorLevelRadius_one_lt n; linarith, ?_⟩
  intro z hz1 hzupper
  have hzext : z ∈ exteriorDisk := hz1
  have hzlevel : F.φ z ∈ exteriorLevel F (exteriorLevelRadius n) := by
    change F.φ z ∉ F.φ '' {w | exteriorLevelRadius n < ‖w‖}
    rintro ⟨w, hw, heq⟩
    have hwext : w ∈ exteriorDisk := lt_trans (exteriorLevelRadius_one_lt n) hw
    have hwz : w = z := F.bijective.injOn hwext hzext heq
    rw [hwz] at hw
    change exteriorLevelRadius n < ‖z‖ at hw
    linarith
  have hzU := hn hzlevel
  rcases hzU with hzin | hzV
  · exact (F.bijective.1 hzext) (subset_closure hzin) |>.elim
  · dsimp [V] at hzV
    obtain ⟨p, hp⟩ := mem_iUnion.mp hzV
    obtain ⟨hpcurve, hpball⟩ := mem_iUnion.mp hp
    exact ⟨p, hpcurve, by simpa [Metric.mem_ball] using hpball⟩

#print axioms rigidity_exterior_map_source_collar

/-- The exterior map derivative is bounded in a source collar, for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_map_source_collar_derivative_bound (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (P : ℂ → ℂ) (u : ℂ → ℝ)
    (hu : Continuous u) (hpos : ∀ w ∈ D.exterior, 0 < u w)
    (hzero : ∀ p ∈ range D.curve, u p = 0)
    (hmap : ∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖)
    (hP : ContinuousOn P (closure D.exterior))
    (hne : ∀ p ∈ range D.curve, P p ≠ 0)
    (hproduct : ∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 1 + δ →
      ‖deriv F.φ z‖ ≤ M := by
  obtain ⟨η, m, M, hη, hm, hbounds⟩ :=
    rigidity_boundary_gradient_collar_bounds D P hP hne
  obtain ⟨δ, hδ, hsource⟩ :=
    rigidity_exterior_map_source_collar D F u hu hpos hzero hmap η hη
  refine ⟨δ, 1 / m, hδ, ?_⟩
  intro z hz1 hzδ
  have hzext : z ∈ exteriorDisk := hz1
  have hwext : F.φ z ∈ D.exterior := F.bijective.1 hzext
  have hwcl : F.φ z ∈ closure D.exterior := subset_closure hwext
  have hnear := hsource z hz1 hzδ
  have hlower : m ≤ ‖P (F.φ z)‖ := (hbounds (F.φ z) hwcl hnear).1
  have hnorm : ‖P (F.φ z)‖ * ‖z‖ * ‖deriv F.φ z‖ = 1 := by
    have h := congrArg norm (hproduct z hzext)
    simpa only [norm_mul, norm_one] using h
  have hfactor : ‖P (F.φ z)‖ ≤ ‖P (F.φ z)‖ * ‖z‖ := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hz1.le (norm_nonneg (P (F.φ z))))
  have hmul : m * ‖deriv F.φ z‖ ≤ 1 := by
    calc
      m * ‖deriv F.φ z‖ ≤ ‖P (F.φ z)‖ * ‖deriv F.φ z‖ :=
        mul_le_mul_of_nonneg_right hlower (norm_nonneg _)
      _ ≤ (‖P (F.φ z)‖ * ‖z‖) * ‖deriv F.φ z‖ :=
        mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ = 1 := hnorm
  apply (le_div_iff₀ hm).2
  simpa only [mul_comm] using hmul

#print axioms rigidity_exterior_map_source_collar_derivative_bound

/-- Construct the position trace in `thm:globalWe3` (Theorem 1.1) by taking
uniform limits along rays and projecting onto the unit circle. -/
private theorem rigidity_radial_position_extension {E : Set ℂ} (F : ExteriorMap E)
    (hbound : ∃ δ M : ℝ, 0 < δ ∧ ∀ z : ℂ,
      1 < ‖z‖ → ‖z‖ < 1 + δ → ‖deriv F.φ z‖ ≤ M) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖} ∧ EqOn Φ F.φ exteriorDisk := by
  classical
  obtain ⟨δ, M, hδ, hbound⟩ := hbound
  let S := Metric.sphere (0 : ℂ) 1
  let X : ℂ → ℝ → ℂ := fun p r => (1 + r) • p
  let V : ℂ → ℝ → ℂ := fun p r => F.φ (X p r)
  have hrad : ∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ, 1 < ‖X p r‖ ∧ ‖X p r‖ < 1 + δ := by
    intro p hp r hr
    have hr' : 0 ≤ 1 + r := by linarith [hr.1]
    have hnorm : ‖X p r‖ = 1 + r := by
      simp only [X, norm_smul, Real.norm_of_nonneg hr', mem_sphere_zero_iff_norm.mp hp, mul_one]
    rw [hnorm]
    constructor <;> linarith [hr.1, hr.2]
  have hc : ∀ r ∈ Ioo (0 : ℝ) δ, ContinuousOn (fun p => V p r) S := by
    intro r hr
    have hx : ContinuousOn (fun p => X p r) S :=
      (continuousOn_const (c := 1 + r)).smul continuousOn_id
    exact F.analytic.continuousOn.comp' hx (fun p hp => (hrad p hp r hr).1)
  have hd : ∀ p ∈ S, ∀ r ∈ Ioo (0 : ℝ) δ,
      DifferentiableAt ℝ (V p) r ∧ ‖deriv (V p) r‖ ≤ |M| := by
    intro p hp r hr
    have hx : HasDerivAt (X p) p r := by
      simpa only [X, one_smul] using (((hasDerivAt_id' r).const_add 1).smul_const p)
    obtain ⟨hlo, hhi⟩ := hrad p hp r hr
    have hv : HasDerivAt (V p) (deriv F.φ (X p r) * p) r :=
      (F.analytic (X p r) hlo).differentiableAt.hasDerivAt.comp r hx
    refine ⟨hv.differentiableAt, ?_⟩
    rw [hv.deriv, norm_mul, mem_sphere_zero_iff_norm.mp hp, mul_one]
    exact (hbound _ hlo hhi).trans (le_abs_self _)
  obtain ⟨B, hB, _, hlim⟩ := rigidity_bounded_collar_paths_have_continuous_limits
    S V δ |M| hδ (abs_nonneg _) hc hd
  let Φ : ℂ → ℂ := fun z => if z ∈ exteriorDisk then F.φ z else B z
  have heq : EqOn Φ F.φ exteriorDisk := fun _ hz => ite_eq_left hz
  have hbd : EqOn Φ B S := by
    intro p hp
    have hnot : p ∉ exteriorDisk := by
      change ¬ 1 < ‖p‖
      rw [mem_sphere_zero_iff_norm.mp hp]
      exact lt_irrefl _
    exact ite_eq_right hnot
  let Q : ℂ → ℂ × ℝ := fun z => (‖z‖⁻¹ • z, ‖z‖ - 1)
  have hQ : ∀ p ∈ S, Tendsto Q (𝓝[exteriorDisk] p)
      (𝓝[S ×ˢ Ioo (0 : ℝ) δ] (p, 0)) := by
    intro p hp
    have hn := mem_sphere_zero_iff_norm.mp hp
    have hp0 : ‖p‖ ≠ 0 := by rw [hn]; exact one_ne_zero
    have hq : ContinuousAt Q p := by
      have h₁ : ContinuousAt (fun z : ℂ => ‖z‖⁻¹ • z) p :=
        (continuous_norm.continuousAt.inv₀ hp0).smul continuousAt_id
      have h₂ : ContinuousAt (fun z : ℂ => ‖z‖ - 1) p :=
        continuous_norm.continuousAt.sub continuousAt_const
      exact h₁.prodMk h₂
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hqp : Q p = (p, 0) := by simp [Q, hn]
      rw [← hqp]
      exact hq.tendsto.mono_left nhdsWithin_le_nhds
    · have hnear : {z : ℂ | ‖z‖ < 1 + δ} ∈ 𝓝 p :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by
          change ‖p‖ < 1 + δ
          linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with z hz hzδ
      change 1 < ‖z‖ at hz
      change ‖z‖ < 1 + δ at hzδ
      have hz0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
      change ‖z‖⁻¹ • z ∈ S ∧ ‖z‖ - 1 ∈ Ioo (0 : ℝ) δ
      exact ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz0), by constructor <;> linarith⟩
  refine ⟨Φ, ?_, heq⟩
  have hunion : {z : ℂ | 1 ≤ ‖z‖} = exteriorDisk ∪ S := by
    ext z
    change 1 ≤ ‖z‖ ↔ 1 < ‖z‖ ∨ z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, le_iff_lt_or_eq, eq_comm]
  rw [hunion]
  intro p hp
  rcases hp with hp | hp
  · have hopen : IsOpen exteriorDisk := isOpen_lt continuous_const continuous_norm
    exact ((F.analytic.continuousOn.congr heq).continuousAt
      (hopen.mem_nhds hp)).continuousWithinAt
  refine continuousWithinAt_union.mpr ⟨?_, (hB.congr hbd) p hp⟩
  change Tendsto Φ (𝓝[exteriorDisk] p) (𝓝 (Φ p))
  rw [hbd hp]
  apply ((hlim p hp).comp (hQ p hp)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : ‖z‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz)
  change F.φ ((1 + (‖z‖ - 1)) • ‖z‖⁻¹ • z) = Φ z
  rw [add_sub_cancel, smul_inv_smul₀ hz0, heq hz]

/-- Extend the position and both inverse identities to the boundaries, for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_exterior_position_boundary_bijection (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (J Jbar : ℂ → ℂ) (u : ℂ → ℝ)
    (hJ : ∀ z ∈ exteriorDisk, J (F.φ z) = z)
    (hJinv : ∀ w ∈ D.exterior, F.φ (J w) = w ∧ J w ∈ exteriorDisk)
    (hJbar : ContinuousOn Jbar (closure D.exterior))
    (hJbareq : EqOn Jbar J D.exterior)
    (hJbarunit : ∀ p ∈ range D.curve, ‖Jbar p‖ = 1)
    (_hu : Continuous u) (_hpos : ∀ w ∈ D.exterior, 0 < u w)
    (_hzero : ∀ p ∈ range D.curve, u p = 0)
    (_hmap : ∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖)
    (hbound : ∃ δ M : ℝ, 0 < δ ∧ ∀ z : ℂ,
      1 < ‖z‖ → ‖z‖ < 1 + δ → ‖deriv F.φ z‖ ≤ M) :
    ∃ Φ : ℂ → ℂ,
      ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖} ∧ EqOn Φ F.φ exteriorDisk ∧
      BijOn Φ (Metric.sphere (0 : ℂ) 1) (range D.curve) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, Jbar (Φ z) = z) ∧
      (∀ p ∈ range D.curve, Φ (Jbar p) = p) := by
  obtain ⟨Φ, hc, heq⟩ := rigidity_radial_position_extension F hbound
  have hcl : closure exteriorDisk = {z : ℂ | 1 ≤ ‖z‖} := by
    have hs : exteriorDisk = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z
      simp [exteriorDisk]
    rw [hs, closure_compl, interior_closedBall']
    ext z
    simp
  have hΦ : ContinuousOn Φ (closure exteriorDisk) := hcl.symm ▸ hc
  have hΦmap : MapsTo Φ exteriorDisk D.exterior := by
    intro z hz
    rw [heq hz]
    exact F.bijective.mapsTo hz
  have hJmap : MapsTo Jbar D.exterior exteriorDisk := by
    intro p hp
    rw [hJbareq hp]
    exact (hJinv p hp).2
  have hΦcl := hΦmap.closure_of_continuousOn hΦ
  have hJcl := hJmap.closure_of_continuousOn hJbar
  have hleft : EqOn (Jbar ∘ Φ) id (closure exteriorDisk) := by
    have h : EqOn (Jbar ∘ Φ) id exteriorDisk := by
      intro z hz
      change Jbar (Φ z) = z
      rw [hJbareq (hΦmap hz), heq hz, hJ z hz]
    exact h.of_subset_closure (hJbar.comp hΦ hΦcl) continuousOn_id
      subset_closure Set.Subset.rfl
  have hright : EqOn (Φ ∘ Jbar) id (closure D.exterior) := by
    have h : EqOn (Φ ∘ Jbar) id D.exterior := by
      intro p hp
      change Φ (Jbar p) = p
      rw [heq (hJmap hp), hJbareq hp, (hJinv p hp).1]
    exact h.of_subset_closure (hΦ.comp hJbar hJcl) continuousOn_id
      subset_closure Set.Subset.rfl
  have hs : Metric.sphere (0 : ℂ) 1 ⊆ closure exteriorDisk := by
    rw [hcl]
    intro z hz
    exact (mem_sphere_zero_iff_norm.mp hz).ge
  have hp : range D.curve ⊆ closure D.exterior := by
    intro p hp
    rw [JordanInterior.exterior, closure_compl]
    exact D.frontier_not_mem_interior_closure (D.boundary_eq ▸ hp)
  have hbd : MapsTo Φ (Metric.sphere (0 : ℂ) 1) (range D.curve) := by
    intro z hz
    have hwcl := hΦcl (hs hz)
    have hwnot : Φ z ∉ D.exterior := by
      intro hw
      have hj : Jbar (Φ z) = z := hleft (hs hz)
      have hext : 1 < ‖Jbar (Φ z)‖ := hJmap hw
      rw [hj, mem_sphere_zero_iff_norm.mp hz] at hext
      exact lt_irrefl _ hext
    rw [← D.boundary_eq, D.interior_open.frontier_eq]
    rw [JordanInterior.exterior, closure_compl, D.interior_closure_eq] at hwcl
    exact ⟨by_contra fun hc => hwnot hc, hwcl⟩
  have hinv : InvOn Jbar Φ (Metric.sphere (0 : ℂ) 1) (range D.curve) :=
    ⟨fun _ hz => hleft (hs hz), fun _ hz => hright (hp hz)⟩
  exact ⟨Φ, hc, heq, hinv.bijOn hbd (fun p h => mem_sphere_zero_iff_norm.mpr
    (hJbarunit p h)), fun _ hz => hinv.1 hz, fun _ hz => hinv.2 hz⟩

#print axioms rigidity_exterior_position_boundary_bijection

/-- Extend the reciprocal derivative from the boundary gradient, for
`thm:globalWe3` (Theorem 1.1). -/
theorem rigidity_reciprocal_boundary_gradient_assembly (D : JordanInterior)
    (F : ExteriorMap (closure D.interior)) (H Φ P : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H unitDisk)
    (hHeq : ∀ z ∈ exteriorDisk, H z⁻¹ = deriv F.φ z)
    (hΦ : ContinuousOn Φ {z : ℂ | 1 ≤ ‖z‖})
    (hΦeq : EqOn Φ F.φ exteriorDisk)
    (hΦboundary : MapsTo Φ (Metric.sphere (0 : ℂ) 1) (range D.curve))
    (hP : ContinuousOn P (closure D.exterior))
    (hPne : ∀ p ∈ range D.curve, P p ≠ 0)
    (hproduct : ∀ z ∈ exteriorDisk, P (F.φ z) * z * deriv F.φ z = 1) :
    ∃ G : ℂ → ℂ, ContinuousOn G (Metric.closedBall (0 : ℂ) 1) ∧
      EqOn G H unitDisk ∧ (∀ z ∈ Metric.sphere (0 : ℂ) 1, G z ≠ 0) := by
  classical
  let G : ℂ → ℂ := fun z => if z = 0 then H z else (P (Φ z⁻¹) * z⁻¹)⁻¹
  have heq : EqOn G H unitDisk := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [G, hz0]
    have hi : z⁻¹ ∈ exteriorDisk := by
      change 1 < ‖z⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).2 hz
    have hder := hHeq z⁻¹ hi
    rw [inv_inv] at hder
    simp only [G, ite_eq_right hz0, hΦeq hi, hder]
    exact inv_eq_of_mul_eq_one_right (hproduct z⁻¹ hi)
  have hclosed : ∀ w : ℂ, 1 ≤ ‖w‖ → Φ w ∈ closure D.exterior ∧ P (Φ w) ≠ 0 := by
    intro w hw
    rcases lt_or_eq_of_le hw with hw | hw
    · have hext : w ∈ exteriorDisk := hw
      rw [hΦeq hext]
      exact ⟨subset_closure (F.bijective.mapsTo hext),
        left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one (hproduct w hext))⟩
    · have hp := hΦboundary (mem_sphere_zero_iff_norm.mpr hw.symm)
      refine ⟨?_, hPne _ hp⟩
      change Φ w ∈ closure (closure D.interior)ᶜ
      rw [closure_compl]
      exact D.frontier_not_mem_interior_closure (D.boundary_eq ▸ hp)
  let K : Set ℂ := Metric.closedBall 0 1 ∩ {z : ℂ | z ≠ 0}
  have hmap : MapsTo (fun z : ℂ => z⁻¹) K {w | 1 ≤ ‖w‖} := by
    intro z hz
    change 1 ≤ ‖z⁻¹‖
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz.2)).2 (mem_closedBall_zero_iff.mp hz.1)
  have hfactor : ∀ z ∈ K, P (Φ z⁻¹) * z⁻¹ ≠ 0 := by
    intro z hz
    exact mul_ne_zero (hclosed z⁻¹ (hmap hz)).2 (inv_ne_zero hz.2)
  have hK : ContinuousOn G K := by
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) K :=
      continuousOn_id.inv₀ (fun _ hz => hz.2)
    have hcomp : ContinuousOn (fun z : ℂ => P (Φ z⁻¹)) K :=
      hP.comp' (hΦ.comp' hi hmap) (fun z hz => (hclosed z⁻¹ (hmap hz)).1)
    apply ((hcomp.mul hi).inv₀ hfactor).congr
    intro z hz
    exact ite_eq_right hz.2
  refine ⟨G, ?_, heq, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · have hopen : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const
      have hmem : z ∈ unitDisk := by simp [unitDisk, hz0]
      exact ((hH.continuousOn.congr heq).continuousAt
        (hopen.mem_nhds hmem)).continuousWithinAt
    · exact (continuousWithinAt_inter (isOpen_ne.mem_nhds hz0)).mp (hK z ⟨hz, hz0⟩)
  · intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
    have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr hn.le, hz0⟩
    simp only [G, ite_eq_right hz0]
    exact inv_ne_zero (hfactor z hzK)

#print axioms rigidity_reciprocal_boundary_gradient_assembly

end RigidityBubbles
