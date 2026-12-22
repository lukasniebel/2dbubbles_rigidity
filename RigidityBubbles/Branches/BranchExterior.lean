module

public import RigidityBubbles.Branches.Univalence
public import RigidityBubbles.Conformal.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The Crowdy–Wegmann map as an exterior map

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

/-- A nonzero dilation preserves the three conditions. -/
theorem CWRegular.const_smul {f : ℂ → ℂ} (hf : CWRegular f) {r : ℝ} (hr : r ≠ 0) :
    CWRegular (r • f) where
  analytic := fun z hz => (hf.analytic z hz).const_smul
  regular := fun z hz => by
    rw [deriv_const_smul _ (hf.analytic z hz).differentiableAt]
    exact smul_ne_zero hr (hf.regular z hz)
  injective := fun _ hz _ hw h => hf.injective hz hw (smul_right_injective ℂ hr h)

/-- Before the threshold the Crowdy–Wegmann map is analytic and has no critical point on
the closed exterior, and it is injective there. -/
theorem crowdyWegmann_cwRegular (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) : CWRegular (crowdyWegmannMap m b) where
  analytic := by
    intro z hz
    have hden : ((m : ℂ) - 1) * (z ^ m + ((m : ℂ) - 1) * b) ≠ 0 := by
      refine mul_ne_zero ?_ (crowdyWegmann_denominator_ne_zero m b hm hb
        (branch_small m hm b hb ht) z hz)
      have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
    unfold crowdyWegmannMap
    exact analyticAt_id.fun_add (AnalyticAt.fun_div (by fun_prop) (by fun_prop) hden)
  regular := fun _ hz => crowdyWegmann_deriv_ne_zero_of_lt_reciprocal m hm hb
    (ht.trans (branchThreshold_bounds m hm).2) hz
  injective := crowdyWegmann_injOn_closed_exterior m hm hb ht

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

/-- Inserting the zero coefficients gives the full tail. -/
theorem cwBeta_laurent (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (z : ℂ) (hz : z ∈ exteriorDisk) :
    HasSum (fun n => cwBeta m b (n + 1) * z⁻¹ ^ (n + 1))
      (crowdyWegmannMap m b z - z - cwBeta m b 0) := by
  rw [cwBeta, sub_zero]
  exact (cwBeta_hasSum_iff m hm b (fun n w => w * z⁻¹ ^ (n + 1))
    (by simp) _).mpr (cwCoefficient_laurent m hm b hb ht z hz)

/-- The closed set cut out by the open exterior image. -/
def cwFilled (f : ℂ → ℂ) : Set ℂ := (f '' exteriorDisk)ᶜ

/-- The Crowdy–Wegmann map as the normalised exterior map of the set which it omits. This
set is identified with a closed Jordan domain in `Branches.BranchRegion`. -/
def crowdyWegmannExteriorMap (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) :
    ExteriorMap (cwFilled (crowdyWegmannMap m b)) where
  φ := crowdyWegmannMap m b
  c := 1
  β := cwBeta m b
  analytic := fun z hz => (crowdyWegmann_cwRegular m hm b hb ht).analytic z (le_of_lt hz)
  bijective := by
    rw [cwFilled, compl_compl]
    exact ((crowdyWegmann_injOn_closed_exterior m hm hb ht).mono
      fun z hz => show 1 ≤ ‖z‖ from le_of_lt hz).bijOn_image
  positive := one_pos
  laurent := fun z hz => by
    simpa using cwBeta_laurent m hm b hb ht z hz

end RigidityBubbles
