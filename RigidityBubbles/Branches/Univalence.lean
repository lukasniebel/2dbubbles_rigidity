module

public import RigidityBubbles.Branches.Basic
public import RigidityBubbles.Branches.Threshold
public import RigidityBubbles.Branches.BoundaryCollision
public import RigidityBubbles.Conformal.BoundaryCorrespondence

/-!
# Crowdy–Wegmann univalence

Lemma 4.1 (`lem:CW-univalence`). `Branches.BoundaryCollision` shows that the boundary
trace is injective below the threshold and that two boundary points collide at the
threshold. The argument principle then gives univalence in the exterior disk. It is
stated in `Conformal.BoundaryCorrespondence` for maps which omit a value. Here this
value is zero: at the parameter `(m - 1) / (m + 1)^2`, where zeros of the map reach the
unit circle, the `m` roots of `ζ^m = -1` all have the image zero, so this parameter is
not below the threshold.
-/

@[expose] public section

noncomputable section

open Metric Set

namespace RigidityBubbles

/-- The factor `q` in `Φ (ζ) = ζ q (1 / ζ)` for the Crowdy–Wegmann map. -/
def crowdyWegmannFactor (m : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  1 + 4 * (m : ℂ) * b * z ^ m / (((m : ℂ) - 1) * (1 + ((m : ℂ) - 1) * b * z ^ m))

/-- The factor is analytic on the closed unit disk. -/
theorem crowdyWegmannFactor_analyticOnNhd (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : ((m : ℝ) - 1) * b < 1) :
    AnalyticOnNhd ℂ (crowdyWegmannFactor m b) (closedBall 0 1) := by
  intro z hz
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmne : (m : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hm'.ne')
  have hden : 1 + ((m : ℂ) - 1) * b * z ^ m ≠ 0 := by
    intro h
    have hn : ‖((m : ℂ) - 1) * b * z ^ m‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    have hc : ((m : ℂ) - 1) * b = (((m : ℝ) - 1) * b : ℝ) := by push_cast; ring
    have h0 : 0 ≤ ((m : ℝ) - 1) * b := mul_nonneg (by linarith) hb
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_pow] at hn
    have hz' : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
    nlinarith [mul_le_mul_of_nonneg_left hz' h0]
  unfold crowdyWegmannFactor
  exact analyticAt_const.add (AnalyticAt.fun_div (by fun_prop) (by fun_prop)
    (mul_ne_zero hmne hden))

/-- The Crowdy–Wegmann map in terms of its factor. -/
theorem crowdyWegmannMap_eq_factor (m : ℕ) (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    crowdyWegmannMap m b z = z * crowdyWegmannFactor m b z⁻¹ := by
  have hzm : z ^ m ≠ 0 := pow_ne_zero m hz
  have h : ((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * b) =
      z ^ m * (((m : ℂ) - 1) * (1 + ((m : ℂ) - 1) * b * (z ^ m)⁻¹)) := by
    field_simp
  rw [crowdyWegmannMap, crowdyWegmannFactor, inv_pow, h, mul_add z, mul_one, ← mul_div_assoc,
    ← mul_div_mul_left (z * _) _ hzm]
  congr 2
  field_simp

/-- The Crowdy–Wegmann map vanishes exactly where `ζ^m = -b (m + 1)^2 / (m - 1)`. -/
theorem crowdyWegmannMap_eq_zero_iff (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : ((m : ℝ) - 1) * b < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    crowdyWegmannMap m b z = 0 ↔ z ^ m = ((-(b * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) - 1)) : ℝ) : ℂ) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmne : (m : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hm'.ne')
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have hden := crowdyWegmann_denominator_ne_zero m b hm hb hsmall z hz
  have h : crowdyWegmannMap m b z = z * (((m : ℂ) - 1) * z ^ m + b * ((m : ℂ) + 1) ^ 2) /
      (((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * b)) := by
    rw [crowdyWegmannMap, eq_div_iff (mul_ne_zero hmne hden), add_mul,
      div_mul_cancel₀ _ (mul_ne_zero hmne hden)]
    ring
  rw [h, div_eq_zero_iff, or_iff_left (mul_ne_zero hmne hden), mul_eq_zero, or_iff_right hz0]
  push_cast
  rw [← neg_div, eq_div_iff hmne]
  constructor <;> intro he <;> linear_combination he

/-- The threshold is at most `(m - 1) / (m + 1)^2`, since at this parameter distinct
points of the unit circle are mapped to zero. -/
theorem branchThreshold_le (m : ℕ) (hm : 2 ≤ m) :
    branchThreshold m ≤ ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hb : 0 ≤ ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by positivity
  have hinj := crowdyWegmann_circle_inj_of_lt_threshold m hm hb hlt
  have hsmall := branch_small m hm _ hb hlt
  let t : ℝ := Real.pi / m
  have ht : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos hm')
  have hroot (s : ℝ) (hs : s = t ∨ s = -t) : ‖Complex.exp (s * Complex.I)‖ = 1 ∧
      crowdyWegmannMap m (((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2) (Complex.exp (s * Complex.I)) = 0 := by
    have hn := Complex.norm_exp_ofReal_mul_I s
    refine ⟨hn, (crowdyWegmannMap_eq_zero_iff m hm hb hsmall hn.ge).2 ?_⟩
    have h1 : -(((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) - 1)) = -1 := by
      field_simp
    have hmt : (m : ℂ) * (t : ℂ) = Real.pi := by
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [t]
      push_cast
      exact mul_div_cancel₀ _ hm0
    rw [h1, ← Complex.exp_nat_mul]
    push_cast
    rcases hs with rfl | rfl
    · rw [← mul_assoc, hmt, Complex.exp_pi_mul_I]
    · rw [Complex.ofReal_neg, ← mul_assoc, mul_neg, hmt, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
  obtain ⟨h₁, h₂⟩ := hroot t (Or.inl rfl)
  obtain ⟨h₃, h₄⟩ := hroot (-t) (Or.inr rfl)
  have h := congrArg Complex.im (hinj h₁ h₃ (h₂.trans h₄.symm))
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h
  linarith

/-- Below the threshold the map omits the value zero in the closed exterior. -/
theorem crowdyWegmannMap_ne_zero_of_lt_threshold (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hbt : b < branchThreshold m) {z : ℂ} (hz : 1 ≤ ‖z‖) : crowdyWegmannMap m b z ≠ 0 := by
  intro h
  rw [crowdyWegmannMap_eq_zero_iff m hm hb (branch_small m hm b hb hbt) hz] at h
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hn := congrArg norm h
  rw [norm_pow, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)] at hn
  have h1 : 1 ≤ b * ((m : ℝ) + 1) ^ 2 / ((m : ℝ) - 1) := hn ▸ one_le_pow₀ hz
  rw [one_le_div hm1] at h1
  have h2 := hbt.trans_le (branchThreshold_le m hm)
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

/-- The hypotheses of the argument principle for the Crowdy–Wegmann map. -/
private theorem crowdyWegmann_boundary_data (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hbt : b < branchThreshold m) :
    AnalyticOnNhd ℂ (crowdyWegmannFactor m b) (closedBall 0 1) ∧
      crowdyWegmannFactor m b 0 = 1 ∧
      (∀ ζ : ℂ, 1 ≤ ‖ζ‖ → crowdyWegmannMap m b ζ = ζ * crowdyWegmannFactor m b ζ⁻¹) ∧
      InjOn (crowdyWegmannMap m b) (sphere 0 1) := by
  refine ⟨crowdyWegmannFactor_analyticOnNhd m hm hb (branch_small m hm b hb hbt), ?_,
    fun ζ hζ => crowdyWegmannMap_eq_factor m b (norm_pos_iff.1 (one_pos.trans_le hζ)),
    fun z hz w hw h => crowdyWegmann_circle_inj_of_lt_threshold m hm hb hbt
      (mem_sphere_zero_iff_norm.1 hz) (mem_sphere_zero_iff_norm.1 hw) h⟩
  simp [crowdyWegmannFactor, show m ≠ 0 by omega]

/-- Below the threshold the map takes the exterior disk bijectively onto the unbounded
component of the complement of its boundary curve. -/
theorem crowdyWegmann_bijOn_unbounded_component (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hbt : b < branchThreshold m) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsConnected A ∧ ¬ Bornology.IsBounded A ∧
      IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ Disjoint A B ∧
      A ∪ B = (crowdyWegmannMap m b '' sphere 0 1)ᶜ ∧
      BijOn (crowdyWegmannMap m b) exteriorDisk A := by
  obtain ⟨hq, hq0, hΦ, hinj⟩ := crowdyWegmann_boundary_data m hm hb hbt
  exact exterior_univalent_of_boundary hq hq0 hΦ hinj
    fun ζ hζ => crowdyWegmannMap_ne_zero_of_lt_threshold m hm hb hbt hζ

/-- Below the threshold the map is injective on the closed exterior disk. -/
theorem crowdyWegmann_injOn_closed_exterior (m : ℕ) (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (hbt : b < branchThreshold m) : InjOn (crowdyWegmannMap m b) {z | 1 ≤ ‖z‖} := by
  obtain ⟨hq, hq0, hΦ, hinj⟩ := crowdyWegmann_boundary_data m hm hb hbt
  exact closed_exterior_injOn_of_boundary hq hq0 hΦ hinj
    fun ζ hζ => crowdyWegmannMap_ne_zero_of_lt_threshold m hm hb hbt hζ

/-- Lemma 4.1 (`lem:CW-univalence`): before the threshold the map is
holomorphic and injective on the exterior and injective on the unit circle;
at the threshold two distinct unit-circle points collide. -/
theorem crowdy_wegmann_univalent (m : ℕ) (hm : 2 ≤ m) :
    (∀ b : ℝ, 0 ≤ b → b < branchThreshold m →
      DifferentiableOn ℂ (crowdyWegmannMap m b) {z | 1 < ‖z‖} ∧
      Set.InjOn (crowdyWegmannMap m b) {z | 1 < ‖z‖} ∧
      Set.InjOn (crowdyWegmannMap m b) {z | ‖z‖ = 1}) ∧
    (∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧
      crowdyWegmannMap m (branchThreshold m) z =
        crowdyWegmannMap m (branchThreshold m) w) := by
  refine ⟨fun b hb hbt => ⟨crowdyWegmann_differentiableOn_of_small m b hm hb
    (branch_small m hm b hb hbt), ?_, crowdyWegmann_circle_inj_of_lt_threshold m hm hb hbt⟩,
    crowdyWegmann_circle_collision_at_threshold m hm⟩
  obtain ⟨A, B, -, -, -, -, -, -, -, -, hbij⟩ :=
    crowdyWegmann_bijOn_unbounded_component m hm hb hbt
  exact hbij.injOn

end RigidityBubbles
