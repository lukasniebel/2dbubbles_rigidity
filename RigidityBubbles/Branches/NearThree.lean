module

public import RigidityBubbles.Main
public import RigidityBubbles.MainTheorem
public import RigidityBubbles.Branches.BranchSolution
public import RigidityBubbles.Branches.BranchNoncircle
public import RigidityBubbles.Branches.Bifurcation
public import RigidityBubbles.Branches.WeberRange

/-! # Noncircular bubbles with Weber number arbitrarily close to three

The abstract and Section 1 state that Theorem 1.1 is sharp: the two-fold
Crowdy–Wegmann branch contains noncircular solutions with `We > 3`
arbitrarily close to `3`. Section 4 deduces this from `We₂(b) = 3 + 60b² + O(b⁴)`.

The expansion gives `We₂(b) > 3` for small `b > 0`. Continuity and `We₂(0) = 3` then
give a noncircular solution for every Weber number in an interval `(3, 3 + δ)`. Together
with Theorem 1.1 this shows that three is the infimum of the Weber numbers of noncircular
solutions.

The threshold of the two-fold branch is also evaluated: `b₂* = 1/9`.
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

/-- Sharpness of Theorem 1.1: there is `δ > 0` such that every Weber number in
`(3, 3 + δ)` is attained by a noncircular solution on the two-fold
Crowdy–Wegmann branch, at a parameter strictly before pinching. -/
theorem noncircular_solutions_near_three :
    ∃ δ > 0, ∀ We : ℝ, 3 < We → We < 3 + δ →
      ∃ sol : BubbleSolution, sol.weber = We ∧
        ¬ IsCircle (Set.range sol.domain.curve) ∧
        ∃ b : ℝ, 0 < b ∧ b < branchThreshold 2 ∧ branchWeber 2 b = We ∧
          Set.range sol.domain.curve = normalisedBranchMap 2 b '' Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨δ₀, hδ₀, hW⟩ := branchWeber_initially_increases 2 le_rfl (by norm_num)
  have hb₀ := (branchThreshold_bounds 2 le_rfl).1
  -- A parameter at which the branch lies strictly above three.
  let b₁ := min δ₀ (branchThreshold 2) / 2
  have hmin : 0 < min δ₀ (branchThreshold 2) := lt_min hδ₀ hb₀
  have hb₁ : 0 < b₁ := half_pos hmin
  have hb₁' : b₁ < min δ₀ (branchThreshold 2) := half_lt_self hmin
  have h₁ : 3 < branchWeber 2 b₁ := by
    have h := hW b₁ hb₁.ne' (by rw [abs_of_pos hb₁]; exact hb₁'.trans_le (min_le_left _ _))
    norm_num at h
    exact h
  have h₀ : branchWeber 2 0 = 3 := by
    rw [branchWeber_zero]
    norm_num
  have ht (b : ℝ) (hb : b ≤ b₁) : b < branchThreshold 2 :=
    hb.trans_lt (hb₁'.trans_le (min_le_right _ _))
  refine ⟨branchWeber 2 b₁ - 3, by linarith, fun We h3 hlt => ?_⟩
  obtain ⟨b, ⟨hb0, hb1⟩, hbW⟩ := intermediate_value_Icc hb₁.le
    (fun b hb => (branchWeber_continuousAt 2 le_rfl hb.1 (ht b hb.2)).continuousWithinAt)
    (show We ∈ Set.Icc (branchWeber 2 0) (branchWeber 2 b₁) from
      ⟨by rw [h₀]; exact h3.le, by linarith⟩)
  have hbpos : 0 < b := hb0.lt_of_ne fun h => h3.ne (by rw [← hbW, ← h, h₀])
  obtain ⟨sol, hs, -, hr, -⟩ := cw_branch_solution 2 le_rfl b hb0 (ht b hb1)
  refine ⟨sol, hs.trans hbW, ?_, b, hbpos, ht b hb1, hbW, hr⟩
  rw [hr]
  exact cw_not_circle 2 le_rfl b hbpos (ht b hb1)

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

end RigidityBubbles
