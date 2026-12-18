module

public import RigidityBubbles.Main
public import RigidityBubbles.MainTheorem
public import RigidityBubbles.Branches.BranchSolution
public import RigidityBubbles.Branches.BranchNoncircle
public import RigidityBubbles.Branches.Bifurcation

/-! # Noncircular bubbles with Weber number arbitrarily close to three

The abstract and Section 1 state that Theorem 1.1 is sharp: the two-fold
Crowdy–Wegmann branch contains noncircular solutions with `We > 3`
arbitrarily close to `3`. Section 4 deduces this from `We₂(b) = 3 + 60b² + O(b⁴)`.

Here the two-fold branch is treated explicitly. Its first collision parameter
is `b₂* = 1/9`. On `0 < b ≤ 1/20` the area factor is positive, the boundary is
noncircular and

`We₂(b) > 3`, since `((1 − 9u)(1 − u))² − (1 + 3u)²((1 − u)² − 64u(1 + u)) =
8u(81u³ + 99u² + 71u + 5)` with `u = b²`.

Continuity and `We₂(0) = 3` then give a noncircular solution for every Weber
number in an interval `(3, 3 + δ)`. Together with Theorem 1.1 this shows that
three is the infimum of the Weber numbers of noncircular solutions.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The pinching polynomial of the two-fold branch. -/
theorem branchD_two (x : ℝ) : branchD 2 x = 10 - 4 * x ^ 2 := by
  simp [branchD, branchChebyshevU, Polynomial.Chebyshev.U_two]
  ring

/-- The maximum of the two-fold pinching polynomial on `[-1, 1]` is `10`. -/
theorem branchMaximum_two : branchMaximum 2 = 10 := by
  unfold branchMaximum
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, by simp [branchD_two]⟩, ?_⟩
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  show |branchD 2 x| ≤ 10
  rw [branchD_two, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- The first collision parameter of the two-fold branch is `1/9`. -/
theorem branchThreshold_two : branchThreshold 2 = 1 / 9 := by
  unfold branchThreshold
  rw [branchMaximum_two]
  have h : Real.sqrt ((10 : ℝ) ^ 2 - 4 * (((2 : ℕ) : ℝ) + 1) ^ 2) = 8 := by
    rw [show (10 : ℝ) ^ 2 - 4 * (((2 : ℕ) : ℝ) + 1) ^ 2 = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  norm_num

/-- The two-fold area factor in the variable `b`. -/
theorem branchArea_two (b : ℝ) :
    branchArea 2 b = 1 - 64 * b ^ 2 * ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) := by
  simp only [branchArea]
  norm_num

/-- The area factor is positive on `[0, 1/20]`. -/
theorem branchArea_two_pos {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) (1 / 20)) :
    0 < branchArea 2 b := by
  obtain ⟨h0, h1⟩ := hb
  rw [branchArea_two]
  have hu : b ^ 2 ≤ 1 / 400 := by nlinarith
  have hd : (0 : ℝ) < (1 - b ^ 2) ^ 2 := by
    have : 0 < 1 - b ^ 2 := by linarith
    positivity
  have hq : (1 + b ^ 2) / (1 - b ^ 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ hd]
    nlinarith
  have : 64 * b ^ 2 * ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) ≤ 64 * (1 / 400) * 2 := by
    apply mul_le_mul (by linarith) hq (by positivity) (by norm_num)
  linarith

/-- The two-fold Weber number in the variable `b`. -/
theorem branchWeber_two (b : ℝ) :
    branchWeber 2 b = 3 * ((1 - 9 * b ^ 2) / (1 + 3 * b ^ 2)) / Real.sqrt (branchArea 2 b) := by
  simp only [branchWeber]
  norm_num

/-- The two-fold Weber number exceeds three on `(0, 1/20]`. -/
theorem three_lt_branchWeber_two {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) (1 / 20)) :
    3 < branchWeber 2 b := by
  obtain ⟨h0, h1⟩ := hb
  have ha := branchArea_two_pos ⟨h0.le, h1⟩
  set u := b ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 400 := by nlinarith
  have hN : 0 < (1 - 9 * u) / (1 + 3 * u) := by
    apply div_pos <;> linarith
  rw [branchWeber_two, ← hu, lt_div_iff₀ (Real.sqrt_pos.mpr ha)]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rw [Real.sqrt_lt' hN]
  have hd : 0 < 1 - u := by linarith
  have hd3 : 0 < 1 + 3 * u := by linarith
  have hA : branchArea 2 b = ((1 - u) ^ 2 - 64 * u * (1 + u)) / (1 - u) ^ 2 := by
    rw [branchArea_two, ← hu]
    field_simp
  rw [hA, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : ((1 - 9 * u) * (1 - u)) ^ 2 - (1 + 3 * u) ^ 2 * ((1 - u) ^ 2 - 64 * u * (1 + u)) =
      8 * u * (81 * u ^ 3 + 99 * u ^ 2 + 71 * u + 5) := by ring
  have hpos : 0 < 8 * u * (81 * u ^ 3 + 99 * u ^ 2 + 71 * u + 5) := by positivity
  nlinarith [key, hpos]

/-- The two-fold Weber number at the bifurcation point is three. -/
theorem branchWeber_two_zero : branchWeber 2 0 = 3 := by
  simp [branchWeber, branchArea]
  norm_num

/-- The two-fold Weber number is continuous on `[0, 1/20]`. -/
theorem branchWeber_two_continuousOn :
    ContinuousOn (branchWeber 2) (Set.Icc (0 : ℝ) (1 / 20)) := by
  intro b hb
  apply ContinuousAt.continuousWithinAt
  have ha := branchArea_two_pos hb
  have hb2 : b ^ 2 ≤ 1 / 400 := by nlinarith [hb.1, hb.2]
  have hAc : ContinuousAt (branchArea 2) b := by
    have : branchArea 2 = fun b => 1 - 64 * b ^ 2 * ((1 + b ^ 2) / (1 - b ^ 2) ^ 2) :=
      funext branchArea_two
    rw [this]
    apply ContinuousAt.sub continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have : 0 < 1 - b ^ 2 := by linarith
    positivity
  have : branchWeber 2 = fun b =>
      3 * ((1 - 9 * b ^ 2) / (1 + 3 * b ^ 2)) / Real.sqrt (branchArea 2 b) :=
    funext branchWeber_two
  rw [this]
  apply ContinuousAt.div
  · apply continuousAt_const.mul
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    positivity
  · exact Real.continuous_sqrt.continuousAt.comp hAc
  · exact (Real.sqrt_pos.mpr ha).ne'

/-- Sharpness of Theorem 1.1: there is `δ > 0` such that every Weber number in
`(3, 3 + δ)` is attained by a noncircular solution on the two-fold
Crowdy–Wegmann branch, at a parameter strictly before pinching. -/
theorem noncircular_solutions_near_three :
    ∃ δ > 0, ∀ We : ℝ, 3 < We → We < 3 + δ →
      ∃ sol : BubbleSolution, sol.weber = We ∧
        ¬ IsCircle (Set.range sol.domain.curve) ∧
        ∃ b : ℝ, 0 < b ∧ b < branchThreshold 2 ∧ branchWeber 2 b = We ∧
          Set.range sol.domain.curve = normalisedBranchMap 2 b '' Metric.sphere (0 : ℂ) 1 := by
  have h20 : (1 / 20 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 20) := ⟨by norm_num, le_rfl⟩
  have hW := three_lt_branchWeber_two h20
  refine ⟨branchWeber 2 (1 / 20) - 3, by linarith, fun We h3 hlt => ?_⟩
  obtain ⟨b, ⟨hb0, hb1⟩, hbW⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 20)
    branchWeber_two_continuousOn (show We ∈ Set.Icc (branchWeber 2 0) (branchWeber 2 (1 / 20))
      from ⟨by rw [branchWeber_two_zero]; exact h3.le, by linarith⟩)
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · subst h
      rw [branchWeber_two_zero] at hbW
      linarith
  have ht : b < branchThreshold 2 := by rw [branchThreshold_two]; linarith
  have ha := branchArea_two_pos ⟨hb0, hb1⟩
  obtain ⟨sol, hs, hr⟩ := cw_branch_solution 2 le_rfl b hb0 ht ha (by rw [hbW]; linarith)
  refine ⟨sol, hs.trans hbW, ?_, b, hbpos, ht, hbW, hr⟩
  rw [hr]
  apply cw_not_circle_of_small 2 le_rfl b hbpos _ ha
  norm_num
  linarith

/-- Noncircular solutions with Weber number above three and arbitrarily
close to three exist. -/
theorem noncircular_solution_weber_near_three (ε : ℝ) (hε : 0 < ε) :
    ∃ sol : BubbleSolution, ¬ IsCircle (Set.range sol.domain.curve) ∧
      3 < sol.weber ∧ sol.weber < 3 + ε := by
  obtain ⟨δ, hδ, h⟩ := noncircular_solutions_near_three
  set We := 3 + min δ ε / 2
  have hm : 0 < min δ ε := lt_min hδ hε
  obtain ⟨sol, hs, hnc, -⟩ := h We (by simp only [We]; linarith)
    (by simp only [We]; linarith [min_le_left δ ε])
  exact ⟨sol, hnc, by rw [hs]; simp only [We]; linarith,
    by rw [hs]; simp only [We]; linarith [min_le_right δ ε]⟩

/-- Theorem 1.1 is sharp: three is the greatest lower bound of the Weber
numbers of noncircular solutions. -/
theorem noncircular_weber_isGLB :
    IsGLB {We : ℝ | ∃ sol : BubbleSolution,
      ¬ IsCircle (Set.range sol.domain.curve) ∧ sol.weber = We} 3 := by
  constructor
  · rintro _ ⟨sol, hnc, rfl⟩
    exact (global_rigidity_holds sol hnc).le
  · intro a ha
    by_contra h
    push Not at h
    obtain ⟨sol, hnc, h3, hlt⟩ := noncircular_solution_weber_near_three (a - 3) (by linarith)
    have := ha ⟨sol, hnc, rfl⟩
    linarith

#print axioms noncircular_solutions_near_three
#print axioms noncircular_weber_isGLB

end RigidityBubbles
