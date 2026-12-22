module

public import RigidityBubbles.Branches.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Expansion of the branch Weber number at the bifurcation point

The discussion after (4.5) `eq:CW-normalised-Weber-number` in Section 4:
expanding the normalised Weber number gives

`Weₘ(b) = (m + 1) + sₘ b² + O(b⁴)`,  `sₘ = 2m(m + 1)(4m − m² + 1)/(m − 1)`,

so `We₂(b) = 3 + 60 b² + O(b⁴)`. The branches with `m = 2, 3, 4` initially
move towards larger Weber numbers and those with `m ≥ 5` towards smaller ones.

The Weber number is an analytic function of `u = b²` near `u = 0`. The expansion is its
Taylor expansion of first order in `u`.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace RigidityBubbles

/-- The second-order coefficient in the expansion of the branch Weber number. -/
def branchSlope (m : ℕ) : ℝ :=
  2 * (m : ℝ) * ((m : ℝ) + 1) * (4 * (m : ℝ) - (m : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)

/-- The area factor as a function of `u = b²`. -/
def branchAreaSq (m : ℕ) (u : ℝ) : ℝ :=
  1 - (16 * (m : ℝ) ^ 2 * u / ((m : ℝ) - 1)) *
    ((1 + ((m : ℝ) - 1) * u) / (1 - ((m : ℝ) - 1) ^ 2 * u) ^ 2)

/-- The branch Weber number as a function of `u = b²`. -/
def branchWeberSq (m : ℕ) (u : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((1 - ((m : ℝ) + 1) ^ 2 * u) / (1 + ((m : ℝ) - 1) * ((m : ℝ) + 1) * u)) /
    Real.sqrt (branchAreaSq m u)

theorem branchWeber_eq_sq (m : ℕ) (b : ℝ) : branchWeber m b = branchWeberSq m (b ^ 2) := rfl

private theorem branchAreaSq_zero (m : ℕ) : branchAreaSq m 0 = 1 := by simp [branchAreaSq]

private theorem branchWeberSq_zero (m : ℕ) : branchWeberSq m 0 = (m : ℝ) + 1 := by
  simp [branchWeberSq, branchAreaSq_zero]

/-- The Weber number is analytic in `u = b²` at the bifurcation point. -/
theorem branchWeberSq_analyticAt (m : ℕ) : AnalyticAt ℝ (branchWeberSq m) 0 := by
  have hA : AnalyticAt ℝ (branchAreaSq m) 0 := by
    unfold branchAreaSq
    refine analyticAt_const.fun_sub (AnalyticAt.fun_mul ?_ (AnalyticAt.fun_div ?_ ?_ ?_))
    · simp only [div_eq_mul_inv]
      fun_prop
    · fun_prop
    · fun_prop
    · simp
  have hs : AnalyticAt ℝ (fun u => Real.sqrt (branchAreaSq m u)) 0 := by
    have h : AnalyticAt ℝ Real.sqrt (branchAreaSq m 0) := by
      rw [← analyticWithinAt_univ, ← contDiffWithinAt_omega_iff_analyticWithinAt,
        contDiffWithinAt_univ]
      exact Real.contDiffAt_sqrt (by rw [branchAreaSq_zero]; exact one_ne_zero)
    exact h.comp hA
  unfold branchWeberSq
  refine AnalyticAt.fun_div (analyticAt_const.fun_mul
    (AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by simp))) hs ?_
  rw [branchAreaSq_zero]
  simp

/-- The derivative of the Weber number in `u = b²` at the bifurcation point. -/
theorem branchWeberSq_hasDerivAt (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (branchWeberSq m) (branchSlope m) 0 := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hlin (c d : ℝ) : HasDerivAt (fun u : ℝ => c + d * u) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul d).const_add c
  have hA : HasDerivAt (branchAreaSq m) (-(16 * (m : ℝ) ^ 2 / ((m : ℝ) - 1))) 0 := by
    have h1 := (hlin 1 ((m : ℝ) - 1)).fun_div ((hlin 1 (-((m : ℝ) - 1) ^ 2)).fun_pow 2)
      (by simp)
    have h2 := ((hlin 0 (16 * (m : ℝ) ^ 2 / ((m : ℝ) - 1))).fun_mul h1).const_sub 1
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [branchAreaSq]
    congr 1
    ring
  have hs := hA.sqrt (by rw [branchAreaSq_zero]; exact one_ne_zero)
  have hN := ((hlin 1 (-((m : ℝ) + 1) ^ 2)).fun_div
    (hlin 1 (((m : ℝ) - 1) * ((m : ℝ) + 1))) (by simp)).const_mul ((m : ℝ) + 1)
  have h := hN.fun_div hs (by rw [branchAreaSq_zero]; simp)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  · rw [branchAreaSq_zero, Real.sqrt_one, branchSlope]
    field_simp
    ring
  · simp only [branchWeberSq]
    congr 3
    ring

/-- The Taylor expansion of first order for an analytic function. -/
private theorem analytic_first_order {f : ℝ → ℝ} {d : ℝ} (hf : AnalyticAt ℝ f 0)
    (hd : HasDerivAt f d 0) : (fun u => f u - f 0 - d * u) =O[𝓝 0] fun u => u ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have h := hp.isBigO_sub_partialSum_pow 2
  have hp0 : (p 0 fun _ => 0) = f 0 := hp.coeff_zero _
  have hp1 : (p 1 fun _ => (1 : ℝ)) = d := hp.hasDerivAt.unique hd
  refine (h.congr (fun u => ?_) fun u => ?_)
  · have h1 : (p 1 fun _ => u) = d * u := by
      have := (p 1).map_smul_univ (fun _ => u) (fun _ => (1 : ℝ))
      simp only [smul_eq_mul, mul_one, Finset.univ_unique, Finset.prod_singleton] at this
      rw [this, hp1, mul_comm]
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one, h1,
      hp.coeff_zero, zero_add]
    ring
  · rw [Real.norm_eq_abs, sq_abs]

/-- The expansion `Weₘ(b) = (m + 1) + sₘ b² + O(b⁴)` as `b → 0`. -/
theorem branchWeber_expansion (m : ℕ) (hm : 2 ≤ m) :
    (fun b => branchWeber m b - ((m : ℝ) + 1) - branchSlope m * b ^ 2) =O[𝓝 0]
      fun b => b ^ 4 := by
  have h := analytic_first_order (branchWeberSq_analyticAt m) (branchWeberSq_hasDerivAt m hm)
  have hsq : Tendsto (fun b : ℝ => b ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  refine (h.comp_tendsto hsq).congr (fun b => ?_) fun b => ?_
  · simp only [Function.comp_apply, branchWeber_eq_sq, branchWeberSq_zero]
  · simp only [Function.comp_apply]
    ring

/-- `We₂(b) = 3 + 60 b² + O(b⁴)` as `b → 0`. -/
theorem branchWeber_two_expansion :
    (fun b => branchWeber 2 b - 3 - 60 * b ^ 2) =O[𝓝 0] fun b => b ^ 4 := by
  have h := branchWeber_expansion 2 le_rfl
  have hs : branchSlope 2 = 60 := by norm_num [branchSlope]
  simp only [hs] at h
  convert h using 2
  norm_num

/-- The slope is positive for `m = 2, 3, 4`. -/
theorem branchSlope_pos (m : ℕ) (hm : 2 ≤ m) (hm4 : m ≤ 4) : 0 < branchSlope m := by
  interval_cases m <;> norm_num [branchSlope]

/-- The slope is negative for `m ≥ 5`. -/
theorem branchSlope_neg (m : ℕ) (hm : 5 ≤ m) : branchSlope m < 0 := by
  have hx : (5 : ℝ) ≤ m := by exact_mod_cast hm
  unfold branchSlope
  apply div_neg_of_neg_of_pos _ (by linarith)
  apply mul_neg_of_pos_of_neg (by positivity)
  nlinarith

/-- Near the bifurcation point the sign of `Weₘ(b) − (m + 1)` is that of the slope. -/
theorem branchWeber_sub_bifurcation_near (m : ℕ) (hm : 2 ≤ m) :
    ∃ δ > 0, ∀ b : ℝ, b ≠ 0 → |b| < δ →
      |branchWeber m b - ((m : ℝ) + 1) - branchSlope m * b ^ 2| < |branchSlope m| * b ^ 2 := by
  have hs : branchSlope m ≠ 0 := by
    rcases le_or_gt m 4 with h | h
    · exact (branchSlope_pos m hm h).ne'
    · exact (branchSlope_neg m h).ne
  obtain ⟨K, hK⟩ := (branchWeber_expansion m hm).bound
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.mp hK
  set K' := |K| + 1
  have hK' : 0 < K' := by positivity
  have hsa : 0 < |branchSlope m| := abs_pos.mpr hs
  refine ⟨min δ₁ (Real.sqrt (|branchSlope m| / K')), lt_min hδ₁ (by positivity), ?_⟩
  intro b hb0 hbδ
  have hb1 : dist b 0 < δ₁ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hbδ (min_le_left _ _)
  have hb2 : |b| < Real.sqrt (|branchSlope m| / K') := lt_of_lt_of_le hbδ (min_le_right _ _)
  have hbsq : b ^ 2 < |branchSlope m| / K' := by
    have := (Real.lt_sqrt (abs_nonneg b)).mp hb2
    rwa [sq_abs] at this
  have hpos : 0 < b ^ 2 := by positivity
  have h := hb hb1
  simp only [Real.norm_eq_abs] at h
  have hb4 : |b ^ 4| = b ^ 2 * b ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [hb4] at h
  have hKle : K * (b ^ 2 * b ^ 2) ≤ K' * (b ^ 2 * b ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [le_abs_self K]
  have hlt : K' * (b ^ 2 * b ^ 2) < |branchSlope m| * b ^ 2 := by
    have : K' * b ^ 2 < |branchSlope m| := by
      rwa [lt_div_iff₀ hK', mul_comm] at hbsq
    nlinarith
  linarith

/-- For `m = 2, 3, 4` the branch initially moves towards larger Weber numbers. -/
theorem branchWeber_initially_increases (m : ℕ) (hm : 2 ≤ m) (hm4 : m ≤ 4) :
    ∃ δ > 0, ∀ b : ℝ, b ≠ 0 → |b| < δ → (m : ℝ) + 1 < branchWeber m b := by
  obtain ⟨δ, hδ, h⟩ := branchWeber_sub_bifurcation_near m hm
  refine ⟨δ, hδ, fun b hb hbδ => ?_⟩
  have h' := h b hb hbδ
  have hs := branchSlope_pos m hm hm4
  rw [abs_of_pos hs] at h'
  have := (abs_lt.mp h').1
  have : 0 < b ^ 2 := by positivity
  nlinarith

/-- For `m ≥ 5` the branch initially moves towards smaller Weber numbers. -/
theorem branchWeber_initially_decreases (m : ℕ) (hm : 5 ≤ m) :
    ∃ δ > 0, ∀ b : ℝ, b ≠ 0 → |b| < δ → branchWeber m b < (m : ℝ) + 1 := by
  obtain ⟨δ, hδ, h⟩ := branchWeber_sub_bifurcation_near m (by omega)
  refine ⟨δ, hδ, fun b hb hbδ => ?_⟩
  have h' := h b hb hbδ
  have hs := branchSlope_neg m hm
  rw [abs_of_neg hs] at h'
  have := (abs_lt.mp h').2
  have : 0 < b ^ 2 := by positivity
  nlinarith

end RigidityBubbles
