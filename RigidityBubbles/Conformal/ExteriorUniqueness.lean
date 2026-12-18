module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import RigidityBubbles.Conformal.ExteriorAreaProof
public import RigidityBubbles.Conformal.AnalyticInverse
public import RigidityBubbles.Conformal.RigidityGap
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Uniqueness of the normalised exterior map

Section 3 of the manuscript speaks of *the* normalised exterior conformal map
(3.1) `eq:exterior-conformal-map`: the conformal map of the exterior of the
unit disc onto the complement of `E` fixing infinity with positive leading
coefficient is unique. `exteriorMap_unique` proves this for any set `E`
carrying two such maps, in the form of the structure `ExteriorMap`: the maps
agree on the exterior of the unit disc, and the leading coefficients and all
Laurent coefficients coincide.

The proof is the classical one. For two maps `F` and `G` the function
`k(w) = 1 / G⁻¹(F(1/w))` maps the unit disc into itself, fixes zero and has
derivative `c_G / c_F` there. The Schwarz lemma gives `c_G ≤ c_F`, and by
symmetry the two coefficients agree. Then `k(w)/w` has modulus at most one
and the value one at the centre, so it is constant by the maximum modulus
principle, and `k` is the identity.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RigidityBubbles

private theorem exteriorDisk_isOpen : IsOpen exteriorDisk := by
  simpa [exteriorDisk] using
    (isOpen_lt continuous_const continuous_norm : IsOpen {z : ℂ | (1 : ℝ) < ‖z‖})

/-- An exterior map has an analytic inverse on the complement of the set. -/
theorem ExteriorMap.exists_inverse {E : Set ℂ} (G : ExteriorMap E) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Eᶜ ∧ BijOn g Eᶜ exteriorDisk ∧ InvOn g G.φ exteriorDisk Eᶜ :=
  analytic_inverse_of_bijOn exteriorDisk_isOpen G.analytic G.bijective
    (deriv_ne_zero_of_analyticOnNhd_injOn exteriorDisk_isOpen G.analytic G.bijective.injOn)

/-- Values of an exterior map tend to infinity at infinity. -/
theorem ExteriorMap.tendsto_cobounded {E : Set ℂ} (F : ExteriorMap E) :
    ∀ R : ℝ, ∃ S : ℝ, ∀ z : ℂ, S < ‖z‖ → R < ‖F.φ z‖ := by
  intro R
  obtain ⟨M, hM⟩ := exteriorMap_large_preimage_bound F
  refine ⟨max 2 (|R| / F.c + M), fun z hz => ?_⟩
  have h2 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz.le
  have h := hM z h2
  have hc := F.positive
  have : |R| / F.c < ‖F.φ z‖ / F.c := by linarith [lt_of_le_of_lt (le_max_right _ _) hz]
  rw [div_lt_div_iff_of_pos_right hc] at this
  exact lt_of_le_of_lt (le_abs_self R) this

/-- The comparison of two exterior maps of the same set: the leading
coefficients are ordered, and equal coefficients force equal maps. -/
theorem ExteriorMap.compare {E : Set ℂ} (F G : ExteriorMap E) :
    G.c ≤ F.c ∧ (G.c = F.c → EqOn F.φ G.φ exteriorDisk) := by
  obtain ⟨g, hga, hgb, hgi⟩ := G.exists_inverse
  obtain ⟨RF, hRFa, -, hRF⟩ := F.exists_analytic_laurent_regular_part
  obtain ⟨RG, hRGa, -, hRG⟩ := G.exists_analytic_laurent_regular_part
  have hcF := F.positive
  have hcG := G.positive
  -- the composed map in exterior coordinates
  let h : ℂ → ℂ := fun ζ => g (F.φ ζ)
  have hmaps : ∀ ζ ∈ exteriorDisk, h ζ ∈ exteriorDisk :=
    fun ζ hζ => hgb.mapsTo (F.bijective.mapsTo hζ)
  have hGh : ∀ ζ ∈ exteriorDisk, G.φ (h ζ) = F.φ ζ :=
    fun ζ hζ => hgi.2 (F.bijective.mapsTo hζ)
  -- `h` tends to infinity
  have hbig : ∀ r : ℝ, 1 < r → ∃ S : ℝ, ∀ ζ : ℂ, S < ‖ζ‖ → ζ ∈ exteriorDisk → r < ‖h ζ‖ := by
    intro r hr
    obtain ⟨R', hR'⟩ := exteriorMap_image_contains_exterior G hr
    obtain ⟨S, hS⟩ := F.tendsto_cobounded R'
    refine ⟨S, fun ζ hζ he => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hR' (hS ζ hζ)
    have hw1 : w ∈ exteriorDisk := lt_trans hr hw
    have : h ζ = w := by
      simp only [h, ← hwe]
      exact hgi.1 hw1
    rw [this]
    exact hw
  -- the inverted map
  let k : ℂ → ℂ := fun w => if w = 0 then 0 else (h w⁻¹)⁻¹
  have hinv : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → w⁻¹ ∈ exteriorDisk := by
    intro w hw hw0
    simp only [exteriorDisk, mem_ofPred_eq, norm_inv]
    rw [mem_ball_zero_iff] at hw
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw⟩
  have hk_maps : MapsTo k (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [k, hw0]
    · simp only [k, hw0, ite_false, mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ (hmaps _ (hinv w hw hw0))
  -- `k` tends to zero at zero
  have hk0 : Tendsto k (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := hbig (max 2 (2 / ε)) (lt_of_lt_of_le one_lt_two (le_max_left _ _))
    have hS1 : (0 : ℝ) < |S| + 1 := by positivity
    refine ⟨min 1 (1 / (|S| + 1)), by positivity, fun w hw => ?_⟩
    rw [dist_zero_right] at hw ⊢
    by_cases hw0 : w = 0
    · simp [k, hw0, hε]
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hwe := hinv w (mem_ball_zero_iff.mpr hw1) hw0
    have hwS : S < ‖w⁻¹‖ := by
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : ‖w‖ < 1 / (|S| + 1) := lt_of_lt_of_le hw (min_le_right _ _)
      rw [one_div] at h1
      have : |S| + 1 < ‖w‖⁻¹ := (lt_inv_comm₀ hpos hS1).mp h1
      rw [norm_inv]
      linarith [le_abs_self S]
    have hr := hS _ hwS hwe
    simp only [k, hw0, ite_false, norm_inv]
    have h2 : 2 / ε < ‖h w⁻¹‖ := lt_of_le_of_lt (le_max_right _ _) hr
    have hpos : 0 < ‖h w⁻¹‖ := lt_of_lt_of_le (by positivity) h2.le
    rw [inv_lt_comm₀ hpos hε]
    calc ε⁻¹ < 2 / ε := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right one_lt_two hε
      _ < ‖h w⁻¹‖ := h2
  -- the key identity in inverted coordinates
  have hkey : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 →
      (G.c : ℂ) * w * (1 + k w * RG (k w)) = (F.c : ℂ) * k w * (1 + w * RF w) := by
    intro w hw hw0
    have hwe := hinv w hw hw0
    have hhe := hmaps _ hwe
    have hh0 : h w⁻¹ ≠ 0 := by
      intro h0
      have := hhe
      rw [h0] at this
      norm_num [exteriorDisk] at this
    have hkw : k w = (h w⁻¹)⁻¹ := by simp [k, hw0]
    have e1 := hRG _ hhe
    have e2 := hRF _ hwe
    rw [inv_inv] at e2
    rw [hGh _ hwe] at e1
    have hcF' : (F.c : ℂ) ≠ 0 := by exact_mod_cast hcF.ne'
    have hcG' : (G.c : ℂ) ≠ 0 := by exact_mod_cast hcG.ne'
    rw [hkw, e1, e2]
    generalize h w⁻¹ = H at hh0 ⊢
    generalize F.φ w⁻¹ = Φ
    field_simp
    ring
  -- derivative of `k` at zero
  have hderiv : HasDerivAt k ((G.c : ℂ) / F.c) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hRFc : ContinuousAt RF 0 := (hRFa 0 (by simp [unitDisk])).continuousAt
    have hRGc : ContinuousAt RG 0 := (hRGa 0 (by simp [unitDisk])).continuousAt
    have hlim : Tendsto (fun w => (G.c : ℂ) * (1 + k w * RG (k w)) / ((F.c : ℂ) * (1 + w * RF w)))
        (𝓝[≠] 0) (𝓝 ((G.c : ℂ) * (1 + 0 * RG 0) / ((F.c : ℂ) * (1 + 0 * RF 0)))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Tendsto.div
      · exact tendsto_const_nhds.mul (tendsto_const_nhds.add
          (hk0.mul ((hRGc.tendsto).comp (by simpa [k] using hk0))))
      · exact tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_id.mul hRFc.tendsto))
      · simp [hcF.ne']
    simp only [zero_mul, add_zero, mul_one] at hlim
    apply hlim.congr'
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) 1 ∧ w ≠ 0 ∧ 1 + w * RF w ≠ 0 := by
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w * RF w ≠ 0 := by
        have hc : ContinuousAt (fun w => 1 + w * RF w) 0 :=
          continuousAt_const.add (continuousAt_id.mul hRFc)
        exact hc.eventually_ne (by simp)
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w hw hw0 h1w
      exact ⟨hw, hw0, h1w⟩
    filter_upwards [hev] with w ⟨hw, hw0, h1w⟩
    have hk := hkey w hw hw0
    have hk0' : k 0 = 0 := by simp [k]
    rw [slope_def_field, hk0', sub_zero, sub_zero]
    have hcF' : (F.c : ℂ) ≠ 0 := by exact_mod_cast hcF.ne'
    field_simp
    linear_combination hk
  -- differentiability of `k` on the disc
  have hkd : DifferentiableOn ℂ k (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact hderiv.differentiableAt.differentiableWithinAt
    apply DifferentiableAt.differentiableWithinAt
    have hwe := hinv w hw hw0
    have hFe := F.bijective.mapsTo hwe
    have hd1 : DifferentiableAt ℂ (fun v : ℂ => v⁻¹) w := differentiableAt_inv hw0
    have hd2 : DifferentiableAt ℂ F.φ w⁻¹ := (F.analytic _ hwe).differentiableAt
    have hd3 : DifferentiableAt ℂ g (F.φ w⁻¹) := (hga _ hFe).differentiableAt
    have hh0 : h w⁻¹ ≠ 0 := by
      intro h0
      have := hmaps _ hwe
      rw [h0] at this
      norm_num [exteriorDisk] at this
    have hd : DifferentiableAt ℂ (fun v => (g (F.φ v⁻¹))⁻¹) w :=
      ((hd3.comp w (hd2.comp w hd1))).inv hh0
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
    simp [k, h, hv]
  have hkm : MapsTo k (ball (0 : ℂ) 1) (closedBall (k 0) 1) := by
    intro w hw
    have := hk_maps hw
    simp only [k, ↓reduceIte, mem_closedBall, dist_zero_right]
    rw [mem_ball_zero_iff] at this
    exact this.le
  have hle : ‖deriv k 0‖ ≤ 1 / 1 :=
    Complex.norm_deriv_le_div_of_mapsTo_ball hkd hkm one_pos
  rw [hderiv.deriv, div_one, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hcG.le, Real.norm_of_nonneg hcF.le, div_le_one hcF] at hle
  refine ⟨hle, fun hc => ?_⟩
  -- equality case: `k w / w` is constant
  have hD : DifferentiableOn ℂ (dslope k 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hkd
  have hD0 : dslope k 0 0 = 1 := by
    rw [dslope_same, hderiv.deriv, hc]
    exact div_self (by exact_mod_cast hcF.ne')
  have hDle : ∀ w ∈ ball (0 : ℂ) 1, ‖dslope k 0 w‖ ≤ 1 := by
    intro w hw
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hkd hkm hw
    simpa using this
  have hmax : IsMaxOn (norm ∘ dslope k 0) (ball (0 : ℂ) 1) 0 := by
    intro w hw
    simp only [mem_ofPred_eq, Function.comp_apply, hD0, norm_one]
    exact hDle w hw
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hD (mem_ball_self one_pos) hmax
  intro ζ hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ
    norm_num [exteriorDisk] at hζ
  have hw : ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have h1 := hconst hw
  simp only [Function.const_apply, hD0] at h1
  rw [dslope_of_ne _ (inv_ne_zero hζ0), slope_def_field] at h1
  have hkζ : k ζ⁻¹ = (h ζ)⁻¹ := by simp [k, hζ0]
  have hk00 : k 0 = 0 := by simp [k]
  rw [hkζ, hk00, sub_zero, sub_zero, div_eq_one_iff_eq (inv_ne_zero hζ0), inv_inj] at h1
  rw [← hGh ζ hζ, h1]

/-- Uniqueness of the normalised exterior map: two exterior maps of the same
set have the same leading coefficient, agree on the exterior of the unit disc
and have the same Laurent coefficients. -/
theorem exteriorMap_unique {E : Set ℂ} (F G : ExteriorMap E) :
    F.c = G.c ∧ EqOn F.φ G.φ exteriorDisk ∧ F.β = G.β := by
  have h1 := F.compare G
  have h2 := G.compare F
  have hc : G.c = F.c := le_antisymm h1.1 h2.1
  have heq := h1.2 hc
  refine ⟨hc.symm, heq, ?_⟩
  obtain ⟨RF, hRFa, hRFs, hRF⟩ := F.exists_analytic_laurent_regular_part
  obtain ⟨RG, hRGa, hRGs, hRG⟩ := G.exists_analytic_laurent_regular_part
  have hpunct : ∀ w ∈ unitDisk, w ≠ 0 → RF w = RG w := by
    intro w hw hw0
    have hwe : w⁻¹ ∈ exteriorDisk := by
      simp only [exteriorDisk, mem_ofPred_eq, norm_inv]
      exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw⟩
    have e1 := hRF _ hwe
    have e2 := hRG _ hwe
    rw [inv_inv] at e1 e2
    rw [e1, e2, heq hwe, hc]
  have hzero : RF 0 = RG 0 := by
    have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
    have hF := (hRFa 0 h0).continuousAt
    have hG := (hRGa 0 h0).continuousAt
    apply tendsto_nhds_unique (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))
    apply (hG.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).congr'
    have hopen : IsOpen unitDisk := by
      simpa [unitDisk] using (isOpen_lt continuous_norm continuous_const :
        IsOpen {z : ℂ | ‖z‖ < 1})
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0), self_mem_nhdsWithin] with w hw hw0
    exact (hpunct w hw hw0).symm
  have hs : DiskSeries RF G.β := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, hzero]
      exact hRGs 0 (by simp [unitDisk])
    · rw [hpunct w hw hw0]
      exact hRGs w hw
  funext n
  exact rigidity_diskSeries_unique hRFs hs n

#print axioms exteriorMap_unique

end RigidityBubbles
