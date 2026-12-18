module

public import RigidityBubbles.Conformal.ExteriorAreaProof
public import RigidityBubbles.Conformal.ExteriorAnalytic
public import RigidityBubbles.Analytic.Series
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Compact level sets for the exterior map. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

/-- The compact region omitted by the part of the exterior map beyond radius `r`. -/
def exteriorLevel {E : Set ℂ} (F : ExteriorMap E) (r : ℝ) : Set ℂ :=
  (F.φ '' {z | r < ‖z‖})ᶜ

/-- A prescribed sequence of radii decreasing to one. -/
def exteriorLevelRadius (n : ℕ) : ℝ :=
  1 + 1 / ((n : ℝ) + 1)

/-- The restriction of the exterior map to its analytic domain is open. -/
theorem exteriorMap_isOpenMap {E : Set ℂ} (F : ExteriorMap E) :
    IsOpenMap (fun z : exteriorDisk => F.φ z) := by
  have hopen : IsOpen exteriorDisk := by
    simpa [exteriorDisk] using (isOpen_lt continuous_const continuous_norm :
      IsOpen {z : ℂ | (1 : ℝ) < ‖z‖})
  have hd := deriv_ne_zero_of_analyticOnNhd_injOn hopen F.analytic F.bijective.injOn
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨z, hz, rfl⟩
  have hzS : Subtype.val '' S ∈ nhds (z : ℂ) :=
    (hopen.isOpenMap_subtype_val S hS).mem_nhds ⟨z, hz, rfl⟩
  have hi : F.φ '' (Subtype.val '' S) ∈ nhds (F.φ z) := by
    rw [← (F.analytic z z.property).hasStrictDerivAt.map_nhds_eq (hd z z.property)]
    exact Filter.image_mem_map hzS
  simpa [Set.image_image, Function.comp_def] using hi


/-- The Laurent tail after the first inverse power is quadratically small at infinity. -/
theorem exteriorMap_laurent_tail_bound {E : Set ℂ} (F : ExteriorMap E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨Q, hQa, hQs, hQ⟩ := F.exists_analytic_laurent_regular_part
  obtain ⟨v, hv, hfac⟩ := diskSeries_tail_two hQs
  have hsum : Summable (fun n : ℕ => ‖F.β (n + 2)‖ * (1 / 2 : ℝ) ^ n) :=
    summable_of_diskSeries_radius hv (by norm_num) (by norm_num)
  let C : ℝ := ∑' n : ℕ, ‖F.β (n + 2)‖ * (1 / 2 : ℝ) ^ n
  have hC : 0 ≤ C := tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (by positivity))
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have hwle : ‖z⁻¹‖ ≤ (1 / 2 : ℝ) := by
    simpa [norm_inv, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hz
  have hw1 : ‖z⁻¹‖ < 1 := lt_of_le_of_lt hwle (by norm_num)
  have hw : z⁻¹ ∈ unitDisk := hw1
  have hzext : z ∈ exteriorDisk := lt_of_lt_of_le (by norm_num) hz
  have hnormsum : Summable (fun n : ℕ => ‖F.β (n + 2) * (z⁻¹) ^ n‖) := by
    simpa only [norm_mul, norm_pow] using
      (summable_of_diskSeries_radius hv (norm_nonneg (z⁻¹)) hw1)
  have hvbound : ‖v z⁻¹‖ ≤ C := by
    rw [← (hv z⁻¹ hw).tsum_eq]
    calc
      ‖∑' n : ℕ, F.β (n + 2) * (z⁻¹) ^ n‖ ≤
          ∑' n : ℕ, ‖F.β (n + 2) * (z⁻¹) ^ n‖ := norm_tsum_le_tsum_norm hnormsum
      _ ≤ C := by
        apply hnormsum.tsum_le_tsum _ hsum
        intro n
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwle n) (norm_nonneg _)
  have heq : F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹ = (z⁻¹) ^ 2 * v z⁻¹ := by
    rw [← hQ z hzext, hfac hw]
    ring
  calc
    ‖F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹‖ = ‖z⁻¹‖ ^ 2 * ‖v z⁻¹‖ := by
      rw [heq, norm_mul, norm_pow]
    _ ≤ ‖z⁻¹‖ ^ 2 * C := mul_le_mul_of_nonneg_left hvbound (sq_nonneg _)
    _ = C / ‖z‖ ^ 2 := by rw [norm_inv, inv_pow, div_eq_mul_inv, mul_comm]


theorem exteriorMap_image_contains_exterior {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    ∃ R : ℝ, {z : ℂ | R < ‖z‖} ⊆ F.φ '' {z | r < ‖z‖} := by
  obtain ⟨Q, hQa, hQs, hQ⟩ := F.exists_analytic_laurent_regular_part
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  let K : ℂ → ℂ := fun w => (F.c : ℂ) * (1 + w * Q w)
  let H : ℂ → ℂ := fun w => w * (K w)⁻¹
  have hKa : AnalyticAt ℂ K 0 := by
    dsimp [K]
    exact analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul (hQa 0 h0)))
  have hK0 : K 0 ≠ 0 := by simpa [K] using hc
  have hHa : AnalyticAt ℂ H 0 := by
    dsimp [H]
    exact analyticAt_id.mul (hKa.inv hK0)
  have hder : deriv H 0 = (F.c : ℂ)⁻¹ := by
    have hh : HasDerivAt H (1 * (K 0)⁻¹ + 0 * deriv (K⁻¹) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul ((hKa.inv hK0).differentiableAt.hasDerivAt)
    simpa only [one_mul, mul_one, zero_mul, add_zero, K] using hh.deriv
  have hderne : deriv H 0 ≠ 0 := by rw [hder]; exact inv_ne_zero hc
  let S : Set ℂ := {w | ‖w‖ < r⁻¹ ∧ K w ≠ 0}
  have hS : S ∈ nhds (0 : ℂ) := by
    change ({w : ℂ | ‖w‖ < r⁻¹} ∩ {w : ℂ | K w ≠ 0}) ∈ nhds (0 : ℂ)
    apply Filter.inter_mem
    · exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [hr0])
    · exact hKa.continuousAt (isOpen_ne.mem_nhds hK0)
  have himage : H '' S ∈ nhds (0 : ℂ) := by
    have hi : H '' S ∈ nhds (H 0) := by
      rw [← hHa.hasStrictDerivAt.map_nhds_eq hderne]
      exact Filter.image_mem_map hS
    simpa [H] using hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himage
  refine ⟨max 0 ε⁻¹, ?_⟩
  intro x hx
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hxpos)
  have hxlarge : ε⁻¹ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
  have hxsmall : ‖x⁻¹‖ < ε := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hxpos hε).2 hxlarge
  have hxmem : x⁻¹ ∈ H '' S := hball (by simpa [Metric.mem_ball, dist_zero_right] using hxsmall)
  obtain ⟨w, hwS, hwH⟩ := hxmem
  have hw0 : w ≠ 0 := by
    intro hw
    apply inv_ne_zero hx0
    simpa [hw, H] using hwH.symm
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwlarge : r < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hr0 hwpos).2 hwS.1
  have hwext : w⁻¹ ∈ exteriorDisk := lt_trans hr hwlarge
  have hreg := hQ w⁻¹ hwext
  simp only [inv_inv] at hreg
  have hprod : w * F.φ w⁻¹ = K w := by
    dsimp [K]
    field_simp [hw0, hc] at hreg ⊢
    linear_combination -hreg
  have hphi : F.φ w⁻¹ ≠ 0 := by
    intro hp
    have := hprod
    rw [hp, mul_zero] at this
    exact hwS.2 this.symm
  have heq : H w = (F.φ w⁻¹)⁻¹ := by
    dsimp [H]
    rw [← hprod]
    field_simp [hw0, hphi]
  have hout : F.φ w⁻¹ = x := by
    apply inv_injective
    exact heq.symm.trans hwH
  exact ⟨w⁻¹, hwlarge, hout⟩


theorem exteriorLevel_isCompact {E : Set ℂ} (_hE : IsCompact E) (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) : IsCompact (exteriorLevel F r) := by
  obtain ⟨R, hR⟩ := exteriorMap_image_contains_exterior F hr
  let S : Set exteriorDisk := {z | r < ‖(z : ℂ)‖}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have himage : (fun z : exteriorDisk => F.φ z) '' S = F.φ '' {z | r < ‖z‖} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ exteriorDisk := lt_trans hr hz
      exact ⟨⟨z, hz'⟩, hz, rfl⟩
  have hopen : IsOpen (F.φ '' {z | r < ‖z‖}) := by
    rw [← himage]
    exact exteriorMap_isOpenMap F S hS
  have hclosed : IsClosed (exteriorLevel F r) := hopen.isClosed_compl
  apply (isCompact_closedBall (0 : ℂ) (max R 0)).of_isClosed_subset hclosed
  intro z hz
  have hle : ‖z‖ ≤ R := by
    apply le_of_not_gt
    intro h
    exact hz (hR h)
  apply Metric.mem_closedBall.mpr
  simpa [dist_zero_right] using le_trans hle (le_max_left R 0)


/-- Far from the origin, bounded exterior-map values have bounded preimages. -/
theorem exteriorMap_large_preimage_bound {E : Set ℂ} (F : ExteriorMap E) :
    ∃ M : ℝ, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ ‖F.φ z‖ / F.c + M := by
  obtain ⟨Q, hQa, hQs, hQ⟩ := F.exists_analytic_laurent_regular_part
  have hsub : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ unitDisk := by
    intro w hw
    have hw' : ‖w‖ ≤ (1 / 2 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact lt_of_le_of_lt hw' (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2 : ℝ)).exists_bound_of_continuousOn
    (hQa.continuousOn.mono hsub)
  refine ⟨M, ?_⟩
  intro z hz
  have hzext : z ∈ exteriorDisk := lt_of_lt_of_le (by norm_num) hz
  have hw : z⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) := by
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hz
    simpa [Metric.mem_closedBall, dist_zero_right, norm_inv, one_div] using h
  have hreg := hQ z hzext
  have heq : z = F.φ z / (F.c : ℂ) - Q z⁻¹ := by linear_combination hreg
  calc
    ‖z‖ = ‖F.φ z / (F.c : ℂ) - Q z⁻¹‖ := congrArg norm heq
    _ ≤ ‖F.φ z / (F.c : ℂ)‖ + ‖Q z⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖F.φ z‖ / F.c + M := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg F.positive.le]
      exact add_le_add le_rfl (hM _ hw)

#print axioms exteriorMap_large_preimage_bound

/-- Boundary-radius images are limits of images from strictly larger radii. -/
theorem exteriorMap_closed_radius_image_subset_closure {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    F.φ '' {z | r ≤ ‖z‖} ⊆ closure (F.φ '' {z | r < ‖z‖}) := by
  have hs : {z : ℂ | r < ‖z‖} = (Metric.closedBall 0 r)ᶜ := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right, not_le]
  have hc : closure {z : ℂ | r < ‖z‖} = {z | r ≤ ‖z‖} := by
    rw [hs, closure_compl, interior_closedBall']
    ext z
    simp [Metric.mem_ball, dist_zero_right, not_lt]
  rintro x ⟨z, hz, rfl⟩
  have hzext : z ∈ exteriorDisk := lt_of_lt_of_le hr hz
  apply mem_closure_image (F.analytic z hzext).continuousAt
  rw [hc]
  exact hz

theorem exteriorMap_closure_exterior_image {E : Set ℂ} (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    closure (F.φ '' {z | r < ‖z‖}) = F.φ '' {z | r ≤ ‖z‖} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.mp hx
    choose u hu huv using hvS
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
    obtain ⟨M, hM⟩ := exteriorMap_large_preimage_bound F
    let A : ℝ := max 2 (B / F.c + M)
    have huA : ∀ n, u n ∈ Metric.closedBall (0 : ℂ) A := by
      intro n
      have hb : ‖F.φ (u n)‖ ≤ B := by
        rw [huv n]
        exact hB (v n) (Set.mem_range_self n)
      have hbound : ‖u n‖ ≤ A := by
        by_cases hn : 2 ≤ ‖u n‖
        · have := hM (u n) hn
          have hb' : ‖F.φ (u n)‖ / F.c ≤ B / F.c :=
            div_le_div_of_nonneg_right hb F.positive.le
          exact le_trans (le_trans this (add_le_add hb' le_rfl)) (le_max_right _ _)
        · exact le_trans (le_of_not_ge hn) (le_max_left _ _)
      simpa [Metric.mem_closedBall, dist_zero_right] using hbound
    obtain ⟨a, ha, k, hk, hka⟩ := (isCompact_closedBall (0 : ℂ) A).tendsto_subseq huA
    have har : r ≤ ‖a‖ := by
      apply (isClosed_le continuous_const continuous_norm).mem_of_tendsto hka
      exact Filter.Eventually.of_forall (fun n => (hu (k n)).le)
    have haext : a ∈ exteriorDisk := lt_of_lt_of_le hr har
    have hφ : Tendsto (fun n => F.φ (u (k n))) atTop (nhds (F.φ a)) :=
      (F.analytic a haext).continuousAt.tendsto.comp hka
    have hvk : Tendsto (fun n => F.φ (u (k n))) atTop (nhds x) := by
      simpa only [Function.comp_def, huv] using hv.comp hk.tendsto_atTop
    have hax : F.φ a = x := tendsto_nhds_unique hφ hvk
    exact ⟨a, har, hax⟩
  · exact exteriorMap_closed_radius_image_subset_closure F hr


theorem exteriorLevel_frontier {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E)
    {r : ℝ} (hr : 1 < r) :
    frontier (exteriorLevel F r) = F.φ '' Metric.sphere (0 : ℂ) r := by
  have hopen : IsOpen (F.φ '' {z | r < ‖z‖}) := by
    have h := (exteriorLevel_isCompact hE F hr).isClosed.isOpen_compl
    simpa [exteriorLevel] using h
  rw [exteriorLevel, frontier_compl, frontier, hopen.interior_eq,
    exteriorMap_closure_exterior_image F hr]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    have hzr : ‖z‖ = r := by
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        exact hnot ⟨z, h, rfl⟩
      · exact hz
    exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hzr, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    refine ⟨⟨z, hzr.ge, rfl⟩, ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwext : w ∈ exteriorDisk := lt_trans hr hw
    have hzext : z ∈ exteriorDisk := by change 1 < ‖z‖; rw [hzr]; exact hr
    have hwz : w = z := F.bijective.injOn hwext hzext heq
    change r < ‖w‖ at hw
    rw [hwz, hzr] at hw
    exact (lt_irrefl r) hw


theorem exteriorLevelRadius_one_lt (n : ℕ) : 1 < exteriorLevelRadius n := by
  unfold exteriorLevelRadius
  have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem exteriorLevelRadius_decreases :
    Antitone exteriorLevelRadius ∧ Tendsto exteriorLevelRadius atTop (𝓝 1) := by
  constructor
  · intro m n hmn
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv := one_div_le_one_div_of_le hm hcast
    dsimp [exteriorLevelRadius]
    linarith
  · have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have h := hc.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using h

theorem exteriorLevel_antitone_radius_sequence {E : Set ℂ} (F : ExteriorMap E) :
    Antitone (fun n : ℕ => exteriorLevel F (exteriorLevelRadius n)) := by
  intro m n hmn x hx
  change x ∉ F.φ '' {z | exteriorLevelRadius m < ‖z‖}
  change x ∉ F.φ '' {z | exteriorLevelRadius n < ‖z‖} at hx
  intro h
  apply hx
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, lt_of_le_of_lt (exteriorLevelRadius_decreases.1 hmn) hz, rfl⟩

theorem exteriorLevel_iInter_eq {E : Set ℂ} (F : ExteriorMap E) :
    (⋂ n : ℕ, exteriorLevel F (exteriorLevelRadius n)) = E := by
  ext x
  constructor
  · intro hx
    by_contra hxE
    have hxout : x ∈ Eᶜ := hxE
    obtain ⟨z, hz, hzmap⟩ := F.bijective.2.2 hxout
    have hz1 : 1 < ‖z‖ := hz
    have hevent : ∀ᶠ n : ℕ in atTop, exteriorLevelRadius n < ‖z‖ :=
      (tendsto_order.1 exteriorLevelRadius_decreases.2).2 ‖z‖ hz1
    obtain ⟨n, hn⟩ := hevent.exists
    have hlevel : x ∈ exteriorLevel F (exteriorLevelRadius n) := Set.mem_iInter.mp hx n
    change x ∉ F.φ '' {z | exteriorLevelRadius n < ‖z‖} at hlevel
    exact hlevel ⟨z, hn, hzmap⟩
  · intro hx
    apply Set.mem_iInter.mpr
    intro n
    change x ∉ F.φ '' {z | exteriorLevelRadius n < ‖z‖}
    rintro ⟨z, hz, hzmap⟩
    have hzext : z ∈ exteriorDisk := lt_trans (exteriorLevelRadius_one_lt n) hz
    have hxout : F.φ z ∈ Eᶜ := F.bijective.1 hzext
    apply hxout
    simpa only [hzmap] using hx

theorem exteriorLevel_area_tendsto {E : Set ℂ} (hE : IsCompact E) (F : ExteriorMap E) :
    Tendsto (fun n : ℕ => (volume (exteriorLevel F (exteriorLevelRadius n))).toReal)
      atTop (𝓝 (volume E).toReal) := by
  have hlevels : ∀ n : ℕ, IsCompact (exteriorLevel F (exteriorLevelRadius n)) :=
    fun n => exteriorLevel_isCompact hE F (exteriorLevelRadius_one_lt n)
  have hlim : Tendsto (fun n : ℕ => volume (exteriorLevel F (exteriorLevelRadius n)))
      atTop (𝓝 (volume E)) := by
    have ht := tendsto_measure_iInter_atTop (μ := volume)
      (s := fun n : ℕ => exteriorLevel F (exteriorLevelRadius n))
      (fun n => (hlevels n).isClosed.measurableSet.nullMeasurableSet)
      (exteriorLevel_antitone_radius_sequence F)
      ⟨0, (hlevels 0).measure_ne_top⟩
    simpa only [Function.comp_def, exteriorLevel_iInter_eq] using ht
  exact (ENNReal.tendsto_toReal (hE.measure_ne_top (μ := volume))).comp hlim


end RigidityBubbles

#print axioms RigidityBubbles.exteriorLevelRadius_one_lt

#print axioms RigidityBubbles.exteriorLevelRadius_decreases

#print axioms RigidityBubbles.exteriorLevel_antitone_radius_sequence

#print axioms RigidityBubbles.exteriorLevel_iInter_eq

#print axioms RigidityBubbles.exteriorMap_image_contains_exterior

#print axioms RigidityBubbles.exteriorMap_isOpenMap
#print axioms RigidityBubbles.exteriorLevel_isCompact

#print axioms RigidityBubbles.exteriorLevel_area_tendsto

#print axioms RigidityBubbles.exteriorMap_laurent_tail_bound

#print axioms RigidityBubbles.exteriorMap_closed_radius_image_subset_closure

#print axioms RigidityBubbles.exteriorMap_closure_exterior_image

#print axioms RigidityBubbles.exteriorLevel_frontier
