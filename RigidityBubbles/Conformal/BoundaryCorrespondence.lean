module

public import RigidityBubbles.Analytic.ArgumentPrinciple
public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Topology.JordanRegions
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Univalence of an exterior map from its boundary values

Let `Φ (ζ) = ζ q (1 / ζ)` with `q` analytic on the closed unit disk and `q 0 = 1`, and
suppose that `Φ` is injective on the unit circle. The equation `Φ (ζ) = w` in the
exterior disk becomes the equation `q (z) - w z = 0` in the unit disk. By the argument
principle the number of its solutions is constant on each component of the complement
of the Jordan curve `Γ = Φ (∂𝔻)`. It is one on the unbounded component. If `Φ` omits
some value, it is zero on the bounded component. Then `Φ` maps the exterior disk
bijectively onto the unbounded component. This is the argument at the end of the proof
of Lemma 4.1.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace RigidityBubbles

namespace BoundaryCorrespondence

variable {Φ q : ℂ → ℂ}

/-- The contour integral which counts the solutions of `q (z) = w z` in the unit disk. -/
def count (q : ℂ → ℂ) (w : ℂ) : ℂ := ∮ z in C(0, 1), logDeriv (fun z => q z - w * z) z

theorem equation_analytic (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) (w : ℂ) :
    AnalyticOnNhd ℂ (fun z => q z - w * z) (closedBall 0 1) := fun z hz =>
  (hq z hz).sub (analyticAt_const.mul analyticAt_id)

/-- Solutions of the equation in the disk are the solutions of `Φ (ζ) = w`. -/
theorem equation_eq_zero_iff (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hz0 : z ≠ 0) : q z - w * z = 0 ↔ Φ z⁻¹ = w := by
  have h : 1 ≤ ‖z⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 hz0)).2 (mem_closedBall_zero_iff.1 hz)
  rw [hΦ _ h, inv_inv, sub_eq_zero, inv_mul_eq_iff_eq_mul₀ hz0, mul_comm w]

theorem sphere_ne_zero (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) {w : ℂ}
    (hw : w ∉ Φ '' sphere 0 1) : ∀ z ∈ sphere (0 : ℂ) 1, q z - w * z ≠ 0 := by
  intro z hz h
  have hn := mem_sphere_zero_iff_norm.1 hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  exact hw ⟨z⁻¹, by simp [hn],
    (equation_eq_zero_iff hΦ (sphere_subset_closedBall hz) hz0).1 h⟩

/-- The count is a natural number, and it is constant on connected sets which do not
meet the curve. -/
theorem count_constant (hq : AnalyticOnNhd ℂ q (closedBall 0 1))
    (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) {S : Set ℂ} (hS : IsPreconnected S)
    (hSΓ : S ⊆ (Φ '' sphere 0 1)ᶜ) {v w : ℂ} (hv : v ∈ S) (hw : w ∈ S) :
    count q v = count q w := by
  have hint (w : ℂ) (hw : w ∈ S) :
      ∃ n : ℕ, count q w = 2 * Real.pi * Complex.I * n := by
    obtain ⟨Z, -, -, h⟩ := argument_principle one_pos (equation_analytic hq w)
      (sphere_ne_zero hΦ (hSΓ hw))
    exact ⟨_, h⟩
  have hcont : ContinuousOn (count q) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun w : S => ∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 1) θ • logDeriv (fun z => q z - w * z) (circleMap 0 1 θ)
    have hmem (θ : ℝ) : circleMap (0 : ℂ) 1 θ ∈ closedBall (0 : ℂ) 1 :=
      circleMap_mem_closedBall 0 zero_le_one θ
    have hlog (w : ℂ) (θ : ℝ) : logDeriv (fun z => q z - w * z) (circleMap 0 1 θ) =
        (deriv q (circleMap 0 1 θ) - w) / (q (circleMap 0 1 θ) - w * circleMap 0 1 θ) := by
      have hd : HasDerivAt (fun z => q z - w * z) (deriv q (circleMap 0 1 θ) - w * 1)
          (circleMap 0 1 θ) :=
        (hq _ (hmem θ)).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' _).const_mul w)
      rw [logDeriv_apply, hd.deriv, mul_one]
    simp only [hlog, deriv_circleMap, smul_eq_mul]
    have hq' : Continuous fun θ : ℝ => q (circleMap 0 1 θ) :=
      hq.continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
    have hdq : Continuous fun θ : ℝ => deriv q (circleMap 0 1 θ) :=
      hq.deriv.continuousOn.comp_continuous (continuous_circleMap 0 1) hmem
    have hc : Continuous fun p : S × ℝ => (p.1 : ℂ) := continuous_subtype_val.comp continuous_fst
    have hm : Continuous fun p : S × ℝ => circleMap (0 : ℂ) 1 p.2 :=
      (continuous_circleMap 0 1).comp continuous_snd
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine (hm.mul continuous_const).mul (((hdq.comp continuous_snd).sub hc).div₀
      ((hq'.comp continuous_snd).sub (hc.mul hm)) fun p => ?_)
    exact sphere_ne_zero hΦ (hSΓ p.1.2) _ (circleMap_mem_sphere 0 zero_le_one _)
  -- The normalised count is a continuous function with natural values.
  let N : ℂ → ℝ := fun w => (count q w / (2 * Real.pi * Complex.I)).re
  have hN : ContinuousOn N S :=
    Complex.continuous_re.comp_continuousOn (hcont.div_const _)
  have hNn : ∀ w ∈ S, ∃ n : ℕ, N w = n ∧ count q w = 2 * Real.pi * Complex.I * n := by
    intro w hw
    obtain ⟨n, hn⟩ := hint w hw
    refine ⟨n, ?_, hn⟩
    simp only [N, hn]
    rw [mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero, Complex.natCast_re]
  have hd : IsDiscrete (range ((↑) : ℕ → ℝ)) :=
    ⟨Nat.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology⟩
  have he : N v = N w := by
    exact hS.constant_of_mapsTo hd hN
      (fun x hx => by obtain ⟨n, hn, -⟩ := hNn x hx; exact ⟨n, hn.symm⟩) hv hw
  obtain ⟨n, hn, hvn⟩ := hNn v hv
  obtain ⟨k, hk, hwk⟩ := hNn w hw
  rw [hn, hk, Nat.cast_inj] at he
  rw [hvn, hwk, he]

/-- For large `w` the equation has exactly one solution. -/
theorem count_large (hq : AnalyticOnNhd ℂ q (closedBall 0 1))
    (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) :
    ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ → w ∉ Φ '' sphere 0 1 →
      count q w = 2 * Real.pi * Complex.I := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hq.deriv.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  refine ⟨3 * A + 2 * B + 1, fun w hw hwΓ => ?_⟩
  have h0 := sphere_ne_zero hΦ hwΓ
  have hzc (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) := sphere_subset_closedBall hz
  have ha := equation_analytic hq w
  obtain ⟨Z, -, -, hZ⟩ := argument_principle one_pos ha h0
  set n := ∑ z ∈ Z, analyticOrderNatAt (fun z => q z - w * z) z
  have hci : CircleIntegrable (logDeriv fun z => q z - w * z) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      ((ha z (hzc z hz)).deriv.continuousAt.div (ha z (hzc z hz)).continuousAt
        (h0 z hz)).continuousWithinAt
  have hinv : CircleIntegrable (fun z : ℂ => (z - 0)⁻¹) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.inv₀ (by fun_prop) fun z hz => by
      rw [sub_zero]
      exact norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; exact one_ne_zero))
  -- Compare with the contour integral of `1 / z`.
  have hbound : ‖∮ z in C(0, 1), (logDeriv (fun z => q z - w * z) z - (z - 0)⁻¹)‖ ≤
      2 * Real.pi * 1 * (1 / 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz => ?_
    have hn := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    have hd : deriv (fun z => q z - w * z) z = deriv q z - w := by
      have h : HasDerivAt (fun z => q z - w * z) (deriv q z - w * 1) z :=
        (hq z (hzc z hz)).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' z).const_mul w)
      rw [h.deriv, mul_one]
    have he : logDeriv (fun z => q z - w * z) z - (z - 0)⁻¹ =
        (z * deriv q z - q z) / (z * (q z - w * z)) := by
      rw [logDeriv_apply, hd, sub_zero]
      have := h0 z hz
      field_simp
      ring
    have h₁ : ‖z * deriv q z - q z‖ ≤ B + A := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hA z (hzc z hz)))
      rw [norm_mul, hn, one_mul]
      exact hB z (hzc z hz)
    have h₂ : ‖w‖ - A ≤ ‖z * (q z - w * z)‖ := by
      rw [norm_mul, hn, one_mul, norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_mul, hn, mul_one]
      exact sub_le_sub_left (hA z (hzc z hz)) _
    have h₃ : 0 < ‖w‖ - A := by linarith
    rw [he, norm_div, div_le_iff₀ (h₃.trans_le h₂)]
    linarith
  rw [circleIntegral.integral_sub hci hinv,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self one_pos), hZ,
    show 2 * Real.pi * Complex.I * (n : ℂ) - 2 * Real.pi * Complex.I =
      2 * Real.pi * Complex.I * ((n - 1 : ℝ) : ℂ) by push_cast; ring,
    norm_mul, Complex.norm_real, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
    Complex.norm_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one,
    mul_le_mul_iff_of_pos_left Real.two_pi_pos] at hbound
  have hn1 : n = 1 := by
    rw [abs_le] at hbound
    have h₁ : (n : ℝ) < 2 := by linarith
    have h₂ : (0 : ℝ) < n := by linarith
    have h₁' : n < 2 := by exact_mod_cast h₁
    have h₂' : 0 < n := by exact_mod_cast h₂
    omega
  rw [count, hZ, hn1, Nat.cast_one, mul_one]

end BoundaryCorrespondence

open BoundaryCorrespondence in
/-- Univalence from the boundary values. If `Φ (ζ) = ζ q (1 / ζ)` is injective on the
unit circle and omits a value, then it maps the exterior disk bijectively onto the
unbounded component of the complement of its boundary curve. -/
theorem exterior_univalent_of_boundary {Φ q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) (hq0 : q 0 = 1)
    (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) (hinj : InjOn Φ (sphere 0 1))
    {w₀ : ℂ} (hw₀ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ ≠ w₀) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsConnected A ∧ ¬ Bornology.IsBounded A ∧
      IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ Disjoint A B ∧
      A ∪ B = (Φ '' sphere 0 1)ᶜ ∧ BijOn Φ exteriorDisk A := by
  let γ : ℝ → ℂ := fun t => Φ (circleMap 0 1 (2 * Real.pi * t))
  have hΦc : ContinuousOn Φ {ζ | 1 ≤ ‖ζ‖} := by
    have hi : ContinuousOn (fun ζ : ℂ => ζ⁻¹) {ζ | 1 ≤ ‖ζ‖} :=
      continuousOn_id.inv₀ fun ζ hζ => norm_pos_iff.1 (one_pos.trans_le hζ)
    refine (continuousOn_id.mul (hq.continuousOn.comp hi fun ζ hζ => ?_)).congr hΦ
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hζ
  have hsphere (t : ℝ) : circleMap (0 : ℂ) 1 (2 * Real.pi * t) ∈ sphere (0 : ℂ) 1 :=
    circleMap_mem_sphere 0 zero_le_one _
  have hγ : Continuous γ := hΦc.comp_continuous
    ((continuous_circleMap 0 1).comp (continuous_const.mul continuous_id)) fun t =>
      (mem_sphere_zero_iff_norm.1 (hsphere t)).ge
  have hperiod : ∀ t, γ (t + 1) = γ t := fun t => by
    simp only [γ, mul_add, mul_one, periodic_circleMap (0 : ℂ) 1 _]
  have hγi : InjOn γ (Ico 0 1) := by
    intro s hs t ht h
    have hm (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : 2 * Real.pi * x ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le hx.1, by
        simpa using mul_lt_mul_of_pos_left hx.2 Real.two_pi_pos⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (injOn_circleMap_of_abs_sub_le' one_ne_zero
      (by rw [sub_zero]) (hm s hs) (hm t ht)
      (hinj (hsphere s) (hsphere t) h))
  have hrange : range γ = Φ '' sphere 0 1 := by
    have h : range (fun t : ℝ => circleMap (0 : ℂ) 1 (2 * Real.pi * t)) = sphere 0 1 := by
      have hs : Function.Surjective fun t : ℝ => 2 * Real.pi * t := fun t =>
        ⟨t / (2 * Real.pi), mul_div_cancel₀ t Real.two_pi_pos.ne'⟩
      rw [show (fun t : ℝ => circleMap (0 : ℂ) 1 (2 * Real.pi * t)) =
        circleMap 0 1 ∘ fun t : ℝ => 2 * Real.pi * t from rfl, hs.range_comp, range_circleMap,
        abs_one]
    rw [← h, ← range_comp]
    rfl
  obtain ⟨A, B, hA, hAc, hB, hBc, hd, hu, ⟨R, hR, hRA⟩, hBb, -, hfB⟩ :=
    jordan_curve_bounded_unbounded hγ hperiod hγi
  rw [hrange] at hu hfB
  have hAΓ : A ⊆ (Φ '' sphere 0 1)ᶜ := hu ▸ subset_union_left
  have hBΓ : B ⊆ (Φ '' sphere 0 1)ᶜ := hu ▸ subset_union_right
  -- The count is one on the unbounded component.
  obtain ⟨M, hM⟩ := count_large hq hΦ
  let v : ℂ := ((max R |M| + 1 : ℝ) : ℂ)
  have hvn : ‖v‖ = max R |M| + 1 := by
    have : 0 < max R |M| + 1 := by linarith [le_max_left R |M|]
    simp only [v, Complex.norm_real, Real.norm_eq_abs, abs_of_pos this]
  have hvA : v ∈ A := hRA (by
    change R < ‖v‖
    linarith [le_max_left R |M|])
  have hA1 (w : ℂ) (hw : w ∈ A) : count q w = 2 * Real.pi * Complex.I := by
    rw [count_constant hq hΦ hAc.isPreconnected hAΓ hw hvA]
    exact hM v (by linarith [le_max_right R |M|, le_abs_self M]) (hAΓ hvA)
  have hz0 (z w : ℂ) (h : q z - w * z = 0) : z ≠ 0 := by
    rintro rfl
    simp [hq0] at h
  have hAuniq (w : ℂ) (hw : w ∈ A) : ∃! z, z ∈ ball (0 : ℂ) 1 ∧ q z - w * z = 0 :=
    existsUnique_zero_of_integral_logDeriv_eq one_pos (equation_analytic hq w)
      (sphere_ne_zero hΦ (hAΓ hw)) (hA1 w hw)
  -- The omitted value lies in the bounded component, where the count is zero.
  have hw₀Γ : w₀ ∉ Φ '' sphere 0 1 := by
    rintro ⟨ζ, hζ, h⟩
    exact hw₀ ζ (mem_sphere_zero_iff_norm.1 hζ).ge h
  have hw₀z (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : q z - w₀ * z ≠ 0 := by
    intro h
    have hne := hz0 z w₀ h
    refine hw₀ z⁻¹ ?_ ((equation_eq_zero_iff hΦ (ball_subset_closedBall hz) hne).1 h)
    rw [norm_inv]
    exact ((one_lt_inv₀ (norm_pos_iff.2 hne)).2 (mem_ball_zero_iff.1 hz)).le
  have hw₀B : w₀ ∈ B := by
    have h : w₀ ∈ A ∪ B := hu ▸ hw₀Γ
    refine h.resolve_left fun h => ?_
    obtain ⟨z, ⟨hz, hzw⟩, -⟩ := hAuniq w₀ h
    exact hw₀z z hz hzw
  have hB0 (w : ℂ) (hw : w ∈ B) : ∀ z ∈ ball (0 : ℂ) 1, q z - w * z ≠ 0 := by
    refine no_zeros_of_integral_logDeriv_eq_zero one_pos (equation_analytic hq w)
      (sphere_ne_zero hΦ (hBΓ hw)) ?_
    change count q w = 0
    rw [count_constant hq hΦ hBc.isPreconnected hBΓ hw hw₀B]
    obtain ⟨Z, hZ, -, h⟩ := argument_principle one_pos (equation_analytic hq w₀)
      (sphere_ne_zero hΦ hw₀Γ)
    have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      hw₀z z ((hZ z).1 hz).1 ((hZ z).1 hz).2
    rw [count, h, hZe]
    simp
  have hinball {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have heq {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : q ζ⁻¹ - Φ ζ * ζ⁻¹ = 0 := by
    have hne : ζ⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 (one_pos.trans hζ))
    exact (equation_eq_zero_iff hΦ (ball_subset_closedBall (hinball hζ)) hne).2
      (by rw [inv_inv])
  have hopen : IsOpen exteriorDisk := isOpen_lt continuous_const continuous_norm
  have hBout {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : Φ ζ ∉ B := fun h =>
    hB0 _ h _ (hinball hζ) (heq hζ)
  -- By the open mapping theorem the exterior disk is not mapped to the curve.
  have hΓout {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : Φ ζ ∉ Φ '' sphere 0 1 := by
    intro hΓ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans hζ)
    have hΦa : AnalyticAt ℂ Φ ζ := by
      have h : AnalyticAt ℂ (fun ζ => ζ * q ζ⁻¹) ζ :=
        analyticAt_id.mul ((hq _ (ball_subset_closedBall (hinball hζ))).comp
          (f := fun ζ : ℂ => ζ⁻¹) (analyticAt_inv hζ0))
      refine h.congr ?_
      filter_upwards [hopen.mem_nhds hζ] with x hx using (hΦ x (le_of_lt hx)).symm
    rcases hΦa.eventually_constant_or_nhds_le_map_nhds with hc | hm
    · -- A constant would contradict `q 0 = 1`.
      have hz : ∀ᶠ z in 𝓝 ζ⁻¹, q z - Φ ζ * z = 0 := by
        have ht : Tendsto (fun z : ℂ => z⁻¹) (𝓝 ζ⁻¹) (𝓝 ζ) := by
          simpa using (continuousAt_inv₀ (inv_ne_zero hζ0)).tendsto
        filter_upwards [ht.eventually hc, isOpen_ball.mem_nhds (hinball hζ),
          eventually_ne_nhds (inv_ne_zero hζ0)] with z hz hzb hzne
        exact (equation_eq_zero_iff hΦ (ball_subset_closedBall hzb) hzne).2 hz
      have h := (equation_analytic hq (Φ ζ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall 0 1).isPreconnected (ball_subset_closedBall (hinball hζ)) hz
        (mem_closedBall_self zero_le_one)
      simp [hq0] at h
    · have hnear : Φ '' exteriorDisk ∈ 𝓝 (Φ ζ) := hm (image_mem_map (hopen.mem_nhds hζ))
      have hcl : Φ ζ ∈ closure B := by
        rw [← hfB] at hΓ
        exact frontier_subset_closure hΓ
      obtain ⟨-, ⟨x, hx, rfl⟩, hxB⟩ := mem_closure_iff_nhds.1 hcl _ hnear
      exact hBout hx hxB
  refine ⟨A, B, hA, hAc, fun hb => ?_, hB, hBc, hBb, hd, hu, fun ζ hζ => ?_,
    fun x hx y hy h => ?_, fun w hw => ?_⟩
  · obtain ⟨C, hC⟩ := hb.exists_norm_le
    have hC0 : ((max R C + 1 : ℝ) : ℂ) ∈ A := hRA (by
      change R < ‖((max R C + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (lt_of_le_of_lt (le_max_left R C) (lt_add_one _)).trans_le (le_abs_self _))
    have h := hC _ hC0
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_max_right R C, le_abs_self (max R C + 1)]
  · have h : Φ ζ ∈ A ∪ B := hu ▸ hΓout hζ
    exact h.resolve_right (hBout hζ)
  · have hxA : Φ x ∈ A := (hu ▸ hΓout hx : Φ x ∈ A ∪ B).resolve_right (hBout hx)
    exact inv_injective ((hAuniq _ hxA).unique ⟨hinball hx, heq hx⟩
      ⟨hinball hy, h ▸ heq hy⟩)
  · obtain ⟨z, ⟨hz, hzw⟩, -⟩ := hAuniq w hw
    have hne := hz0 z w hzw
    refine ⟨z⁻¹, ?_, (equation_eq_zero_iff hΦ (ball_subset_closedBall hz) hne).1 hzw⟩
    change 1 < ‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hne)).2 (mem_ball_zero_iff.1 hz)

/-- Under the same hypotheses `Φ` is injective on the closed exterior disk. -/
theorem closed_exterior_injOn_of_boundary {Φ q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) (hq0 : q 0 = 1)
    (hΦ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ = ζ * q ζ⁻¹) (hinj : InjOn Φ (sphere 0 1))
    {w₀ : ℂ} (hw₀ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → Φ ζ ≠ w₀) : InjOn Φ {ζ | 1 ≤ ‖ζ‖} := by
  obtain ⟨A, B, -, -, -, -, -, -, -, hu, hbij⟩ :=
    exterior_univalent_of_boundary hq hq0 hΦ hinj hw₀
  have hout {ζ : ℂ} (hζ : ζ ∈ exteriorDisk) : Φ ζ ∉ Φ '' sphere 0 1 := by
    have h : Φ ζ ∈ A ∪ B := Or.inl (hbij.mapsTo hζ)
    rw [hu] at h
    exact h
  intro x hx y hy h
  rcases (show 1 ≤ ‖x‖ from hx).eq_or_lt with hx1 | hx1 <;>
    rcases (show 1 ≤ ‖y‖ from hy).eq_or_lt with hy1 | hy1
  · exact hinj (mem_sphere_zero_iff_norm.2 hx1.symm) (mem_sphere_zero_iff_norm.2 hy1.symm) h
  · exact absurd ⟨x, mem_sphere_zero_iff_norm.2 hx1.symm, h⟩ (hout hy1)
  · exact absurd ⟨y, mem_sphere_zero_iff_norm.2 hy1.symm, h.symm⟩ (hout hx1)
  · exact hbij.injOn hx1 hy1 h

end RigidityBubbles
