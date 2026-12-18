module

public import RigidityBubbles.Branches.Univalence
public import RigidityBubbles.Conformal.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exterior map of a normalised Crowdy–Wegmann branch

The Laurent tail is supported at powers `z^(-(m*(k+1)-1))`. We first
construct the exterior map for the complement of its open image. The
Jordan geometry of this complement is established separately.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Regularity needed up to and across the unit circle for the boundary construction. -/
structure CWRegular (f : ℂ → ℂ) : Prop where
  /-- The map extends analytically at every point of the closed exterior. -/
  analytic : ∀ z : ℂ, 1 ≤ ‖z‖ → AnalyticAt ℂ f z
  /-- Its complex derivative is nowhere zero there. -/
  regular : ∀ z : ℂ, 1 ≤ ‖z‖ → deriv f z ≠ 0
  /-- Exterior points and boundary points have distinct images. -/
  injective : Set.InjOn f {z | 1 ≤ ‖z‖}

/-- Analyticity of the rational expression at closed exterior points. -/
theorem normalisedBranchMap_analytic (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    AnalyticAt ℂ (normalisedBranchMap m b) z := by
  have hden : ((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * b) ≠ 0 := by
    refine mul_ne_zero ?_ (crowdyWegmann_denominator_ne_zero m b hm hb
      (branch_small m hm b hb ht) z hz)
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
  have hf : AnalyticAt ℂ (crowdyWegmannMap m b) z := by
    unfold crowdyWegmannMap
    apply AnalyticAt.fun_add analyticAt_id
    apply AnalyticAt.fun_div
    · fun_prop
    · fun_prop
    · exact hden
  exact hf.const_smul (c := (Real.sqrt (branchArea m b))⁻¹)

/-- Scaling by a positive constant preserves the noncritical derivative. -/
theorem normalisedBranchMap_regular (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : deriv (normalisedBranchMap m b) z ≠ 0 := by
  have h := crowdyWegmann_deriv_ne_zero_of_lt_reciprocal m hm hb
    (ht.trans (branchThreshold_bounds m hm).2) hz
  change deriv ((Real.sqrt (branchArea m b))⁻¹ • crowdyWegmannMap m b) z ≠ 0
  rw [deriv_const_smul _ (differentiableAt_of_deriv_ne_zero h)]
  exact smul_ne_zero (by positivity) h

/-- The closed-exterior form of Lemma 4.1 survives area normalisation. -/
theorem normalisedBranchMap_injOn (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b) :
    Set.InjOn (normalisedBranchMap m b) {z | 1 ≤ ‖z‖} := by
  have hc := crowdyWegmann_closedExterior_inj_of_circle_inj m hm hb
    (ht.trans (branchThreshold_bounds m hm).2) (fun b' hb' =>
      crowdyWegmann_circle_inj_of_lt_threshold m hm hb'.1 (hb'.2.trans_lt ht))
  intro z hz w hw heq
  have hn : (Real.sqrt (branchArea m b))⁻¹ ≠ 0 := by positivity
  exact hc hz hw (smul_right_injective ℂ hn heq)

/-- The normalised branch fulfils all three closed-exterior conditions. -/
theorem normalisedBranchMap_cwRegular (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b) :
    CWRegular (normalisedBranchMap m b) :=
  ⟨normalisedBranchMap_analytic m hm b hb ht, normalisedBranchMap_regular m hm b hb ht ha,
    normalisedBranchMap_injOn m hm b hb ht ha⟩

/-- Index of the `k`-th potentially nonzero term in the tail starting with the inverse power. -/
def cwIndex (m k : ℕ) := m * (k + 1) - 2

/-- Real coefficient on the sparse sequence of Laurent powers. -/
def cwCoefficient (m : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  4 * m * b / ((m : ℝ) - 1) * (-(((m : ℝ) - 1) * b)) ^ k

/-- The complete coefficient sequence, including the zero constant term. -/
def cwBeta (m : ℕ) (b : ℝ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => Function.extend (cwIndex m) (fun k => (cwCoefficient m b k : ℂ)) 0 n

/-- The shifted sparse index is the corresponding positive multiple of the mode. -/
theorem cwIndex_add_two (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    cwIndex m k + 2 = m * (k + 1) := by
  apply Nat.sub_add_cancel
  exact hm.trans (by simpa using Nat.mul_le_mul_left m (show 1 ≤ k + 1 by omega))

/-- Reindex any zero-preserving weighted sum along the sparse sequence. -/
theorem cwBeta_hasSum_iff {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (g : ℕ → ℂ → 𝕜) (hg : ∀ n, g n 0 = 0) (x : 𝕜) :
    HasSum (fun n => g n (cwBeta m b (n + 1))) x ↔
      HasSum (fun k => g (cwIndex m k) (cwCoefficient m b k)) x := by
  have hi : Function.Injective (cwIndex m) := by
    intro i j heq
    have he : m * (i + 1) = m * (j + 1) := by
      rw [← cwIndex_add_two m hm, ← cwIndex_add_two m hm, heq]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
  have hzero : ∀ n ∉ Set.range (cwIndex m), g n (cwBeta m b (n + 1)) = 0 := by
    intro n hn
    rw [cwBeta, Function.extend_apply' _ _ _ hn]
    exact hg n
  rw [← hi.hasSum_iff hzero]
  simp only [Function.comp_def, cwBeta, hi.extend_apply]

/-- Sum the geometric series in `-((m-1)b) z⁻ᵐ` before inserting zeros. -/
theorem cwCoefficient_laurent (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (z : ℂ) (hz : z ∈ exteriorDisk) :
    HasSum (fun k => (cwCoefficient m b k : ℂ) * z⁻¹ ^ (cwIndex m k + 1))
      (crowdyWegmannMap m b z - z) := by
  let c : ℂ := ((m : ℂ) - 1) * b
  let p : ℂ := 4 * m * b / ((m : ℂ) - 1)
  let q := -c / z ^ m
  have hz₁ : 1 < ‖z‖ := hz
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz₁)
  have hq : ‖q‖ < 1 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hc : 0 ≤ ((m : ℝ) - 1) * b := mul_nonneg (by linarith) hb
    have hn : ‖c‖ = ((m : ℝ) - 1) * b := by
      unfold c
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    unfold q
    rw [norm_div, norm_neg, hn, norm_pow, div_lt_one (pow_pos (zero_lt_one.trans hz₁) _)]
    exact (branch_small m hm b hb ht).trans_le (one_le_pow₀ hz₁.le)
  have hsum := (hasSum_geometric_of_norm_lt_one hq).mul_left (p * z / z ^ m)
  have heq : p * z / z ^ m * (1 - q)⁻¹ = crowdyWegmannMap m b z - z := by
    have hdiv : 1 - q = (z ^ m + c) / z ^ m := by
      unfold q
      field_simp
      ring
    rw [hdiv, inv_div, crowdyWegmannMap, add_sub_cancel_left]
    unfold p c
    field_simp
  rw [heq] at hsum
  apply hsum.congr_fun
  intro k
  have hpow : z⁻¹ ^ (cwIndex m k + 1) = z / z ^ m * ((z ^ m)⁻¹) ^ k := by
    have h := congrArg (fun n : ℕ => z⁻¹ ^ n) (cwIndex_add_two m hm k)
    change z⁻¹ ^ (cwIndex m k + 1 + 1) = z⁻¹ ^ (m * (k + 1)) at h
    rw [pow_succ, pow_mul, pow_succ (z⁻¹ ^ m), inv_pow z m] at h
    calc
      _ = z * (z⁻¹ ^ (cwIndex m k + 1) * z⁻¹) := by field_simp
      _ = _ := by rw [h, div_eq_mul_inv]; ring
  have hc : (cwCoefficient m b k : ℂ) = p * (-c) ^ k := by
    simp [cwCoefficient, p, c]
  rw [hc, hpow]
  unfold q
  simp only [div_eq_mul_inv, mul_pow]
  ring

/-- Inserting the zero coefficients and cancelling the positive scale gives the required tail. -/
theorem cwBeta_laurent (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b)
    (z : ℂ) (hz : z ∈ exteriorDisk) :
    HasSum (fun n => cwBeta m b (n + 1) * z⁻¹ ^ (n + 1))
      (normalisedBranchMap m b z / ↑(Real.sqrt (branchArea m b))⁻¹ - z - cwBeta m b 0) := by
  have hsum := (cwBeta_hasSum_iff m hm b (fun n w => w * z⁻¹ ^ (n + 1))
    (by simp) _).mpr (cwCoefficient_laurent m hm b hb ht z hz)
  have hn : ((Real.sqrt (branchArea m b))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')
  rw [normalisedBranchMap, Complex.real_smul, cwBeta, sub_zero, Complex.ofReal_inv,
    mul_comm, mul_div_cancel_right₀ _ hn]
  exact hsum

/-- The closed set cut out by the open exterior image. -/
def cwFilled (f : ℂ → ℂ) : Set ℂ := (f '' exteriorDisk)ᶜ

/-- Construct the exterior map before identifying its omitted set with a closed Jordan domain. -/
def cwExteriorMap (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b) :
    ExteriorMap (cwFilled (normalisedBranchMap m b)) where
  φ := normalisedBranchMap m b
  c := (Real.sqrt (branchArea m b))⁻¹
  β := cwBeta m b
  analytic := fun z hz => normalisedBranchMap_analytic m hm b hb ht z (le_of_lt hz)
  bijective := by
    rw [cwFilled, compl_compl]
    exact ⟨fun _ hz => Set.mem_image_of_mem _ hz,
      (normalisedBranchMap_injOn m hm b hb ht ha).mono
        (fun z hz => show 1 ≤ ‖z‖ from le_of_lt hz), fun _ hz => hz⟩
  positive := by positivity
  laurent := cwBeta_laurent m hm b hb ht ha

end RigidityBubbles

#print axioms RigidityBubbles.cwExteriorMap
#print axioms RigidityBubbles.normalisedBranchMap_cwRegular
