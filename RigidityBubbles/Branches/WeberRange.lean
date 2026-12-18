module

public import RigidityBubbles.Branches.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The Weber number on the test interval in Proposition 4.2

The upper endpoint is `1 / (3 * (m + 1))`. This module uses only the real
rational formulas. The separate pinching estimate justifies the geometry.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The polynomial in the test-point estimate is positive for every real
argument at least ten; this is the coefficient argument in Proposition 4.2. -/
theorem branch_test_polynomial_pos (x : ℝ) (hx : 10 ≤ x) :
    0 < 36*x^7 - 249*x^6 - 960*x^5 - 900*x^4 +
      176*x^3 + 720*x^2 + 384*x + 64 := by
  let n : ℝ := x - 10
  have hn : 0 ≤ n := by dsimp [n]; linarith
  have hp : 0 < 36*n^7 + 2271*n^6 + 59700*n^5 + 837600*n^4 +
      6624176*n^3 + 28116000*n^2 + 51067584*n + 6251904 := by
    positivity
  have hid : 36*x^7 - 249*x^6 - 960*x^5 - 900*x^4 +
      176*x^3 + 720*x^2 + 384*x + 64 =
      36*n^7 + 2271*n^6 + 59700*n^5 + 837600*n^4 +
      6624176*n^3 + 28116000*n^2 + 51067584*n + 6251904 := by
    dsimp [n]
    ring
  rw [hid]
  exact hp

/-- At zero branch parameter the normalised Weber number is `m + 1`. -/
theorem branchWeber_zero (m : ℕ) : branchWeber m 0 = (m : ℝ) + 1 := by
  simp [branchWeber, branchArea]

/-- On the test interval the area factor stays strictly positive. -/
theorem branchArea_pos_test (m : ℕ) (hm : 10 ≤ m) (b : ℝ)
    (hb : b ∈ Set.Icc 0 (1 / (3 * ((m : ℝ) + 1)))) : 0 < branchArea m b := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hb₀,hb⟩ := hb
  have hmb := (le_div_iff₀ (by positivity : 0 < 3*((m:ℝ)+1))).mp hb
  have h1 : (m:ℝ) * b ≤ 1/3 := by linarith
  have h2 : ((m:ℝ)-1) * b ≤ 1/3 := by linarith
  have h3 : b ≤ 1/3 := by nlinarith
  have h4 : ((m:ℝ)-1) * b ^ 2 ≤ 1/9 := by
    linarith [mul_le_mul h2 h3 hb₀ (by norm_num)]
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hd : 8/9 ≤ 1 - ((m:ℝ)-1)^2 * b^2 := by
    nlinarith [sq_le_sq₀ (mul_nonneg hp.le hb₀) (by norm_num : (0:ℝ) ≤ 1/3) |>.mpr h2]
  have hd' : 0 < 1 - ((m:ℝ)-1)^2 * b^2 := by linarith
  have hn : 16 * (m:ℝ)^2 * b^2 / ((m:ℝ)-1) ≤ 1/4 := by
    rw [div_le_iff₀ hp]
    nlinarith [(sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg m) hb₀)
      (by norm_num : (0:ℝ) ≤ 1/3)).mpr h1]
  have hi : (1+((m:ℝ)-1)*b^2)/(1-((m:ℝ)-1)^2*b^2)^2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hd')]
    nlinarith
  unfold branchArea
  exact sub_pos.mpr ((mul_le_mul hn hi (by positivity) (by norm_num)).trans_lt (by norm_num))

/-- No denominator in the Weber formula vanishes on this interval. -/
theorem branchWeber_continuous_test (m : ℕ) (hm : 10 ≤ m) :
    ContinuousOn (branchWeber m) (Set.Icc 0 (1 / (3 * ((m : ℝ) + 1)))) := by
  intro b hb
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hmb := (le_div_iff₀ (by positivity : 0 < 3*((m:ℝ)+1))).mp hb.2
  have hh : ((m:ℝ)-1) * b < 1 := by linarith [hb.1]
  have hd : 0 < 1 - ((m:ℝ)-1)^2 * b^2 := by
    nlinarith [mul_nonneg hp.le hb.1]
  have ha := branchArea_pos_test m hm b hb
  have hc : ContinuousAt (branchArea m) b := by
    unfold branchArea
    fun_prop (disch := positivity)
  apply ContinuousAt.continuousWithinAt
  unfold branchWeber
  apply ContinuousAt.div _ hc.sqrt (Real.sqrt_pos.mpr ha).ne'
  fun_prop (disch := positivity)

/-- The endpoint area after cancelling common factors. -/
theorem branchArea_test_eq (m : ℕ) (hm : 10 ≤ m) :
    branchArea m (1 / (3 * ((m : ℝ) + 1))) =
      ((m : ℝ) + 1)^2 * (4 * (m : ℝ)^3 - (m : ℝ)^2 - 8 * m - 4) /
      (((m : ℝ) - 1) * (2 * (m : ℝ) + 1)^2 * ((m : ℝ) + 2)^2) := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold branchArea
  rw [one_div,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,← div_eq_mul_inv,
    one_sub_div (by positivity), show (3*((m:ℝ)+1))^2 - ((m:ℝ)-1)^2 =
      4 * (2*(m:ℝ)+1) * ((m:ℝ)+2) by ring]
  field_simp
  ring

/-- The rational identity in eq:CW-large-Weber-test-point. -/
theorem branchWeber_test_sq (m : ℕ) (hm : 10 ≤ m) :
    branchWeber m (1 / (3 * ((m : ℝ) + 1))) ^ 2 =
      16 * ((m : ℝ) - 1) * ((m : ℝ) + 1)^2 * (2 * (m : ℝ) + 1)^2 * ((m : ℝ) + 2)^2 /
      ((5 * (m : ℝ) + 4)^2 * (4 * (m : ℝ)^3 - (m : ℝ)^2 - 8 * m - 4)) := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have ha := branchArea_pos_test m hm _ (Set.right_mem_Icc.mpr (by positivity))
  have hc : 0 < 4*(m:ℝ)^3-(m:ℝ)^2-8*m-4 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ)-10 by linarith) (sq_nonneg (m:ℝ))]
  unfold branchWeber
  rw [div_pow, Real.sq_sqrt ha.le, branchArea_test_eq m hm]
  field_simp
  ring

/-- The endpoint Weber number is strictly below the left end of the target interval. -/
theorem branchWeber_test_lt (m : ℕ) (hm : 10 ≤ m) :
    branchWeber m (1 / (3 * ((m : ℝ) + 1))) < m := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 < 4*(m:ℝ)^3-(m:ℝ)^2-8*m-4 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ)-10 by linarith) (sq_nonneg (m:ℝ))]
  apply lt_of_abs_lt
  rw [← sq_lt_sq₀ (abs_nonneg _) (Nat.cast_nonneg m),sq_abs,branchWeber_test_sq m hm,
    div_lt_iff₀ (by positivity)]
  linarith only [branch_test_polynomial_pos m hm']

/-- The descending endpoint values cover a half-open unit interval. -/
theorem branchWeber_on_interval (m : ℕ) (hm : 10 ≤ m) {We : ℝ}
    (hWe : We ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :
    ∃ b ∈ Set.Ioc 0 (1 / (3 * ((m : ℝ) + 1))), branchWeber m b = We := by
  have hp : (0 : ℝ) < 1 / (3 * ((m : ℝ) + 1)) := by positivity
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc' hp.le (branchWeber_continuous_test m hm)
    (show We ∈ Set.Icc (branchWeber m (1 / (3 * ((m : ℝ) + 1)))) (branchWeber m 0) from
      ⟨(branchWeber_test_lt m hm).le.trans hWe.1, by rw [branchWeber_zero]; exact hWe.2.le⟩)
  refine ⟨b, ⟨?_, hb.2⟩, he⟩
  exact hb.1.lt_of_ne fun h => hWe.2.ne (he.symm.trans (by rw [← h, branchWeber_zero]))

/-- Taking the floor chooses a branch even at integral Weber numbers. -/
theorem branchWeber_cover {We : ℝ} (hWe : 10 ≤ We) :
    ∃ m : ℕ, 10 ≤ m ∧ ∃ b ∈ Set.Ioc 0 (1 / (3 * ((m : ℝ) + 1))), branchWeber m b = We := by
  have hm : 10 ≤ ⌊We⌋₊ := Nat.le_floor (by norm_num; exact hWe)
  exact ⟨_, hm, branchWeber_on_interval _ hm
    ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one We⟩⟩

end RigidityBubbles
