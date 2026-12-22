module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Scalar estimate in Lemma 5.5 (`lem:critical-three-log`). -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- The scalar defect in the logarithmic perimeter–capacity bound. -/
def logCapacityDefect (c : ℝ) : ℝ :=
  Real.sqrt (5 * c ^ 2 - 1) - c - 1 - (3 / 2 : ℝ) * Real.log c

/-- The defect has the derivative used in the proof of Lemma 5.5. -/
theorem hasDerivAt_logCapacityDefect (c : ℝ) (hc : 1 ≤ c) :
    HasDerivAt logCapacityDefect
      (5 * c / Real.sqrt (5 * c ^ 2 - 1) - 1 - 3 / (2 * c)) c := by
  have hp : 0 < 5 * c ^ 2 - 1 := by nlinarith
  have hc0 : c ≠ 0 := by linarith
  have hpoly : HasDerivAt (fun x : ℝ => 5 * x ^ 2 - 1) (10 * c) c := by
    convert (((hasDerivAt_id c).pow 2).const_mul 5).sub_const 1 using 1 <;>
      simp only [Pi.pow_apply, id_eq]
    ring
  have h := (((hpoly.sqrt (ne_of_gt hp)).sub (hasDerivAt_id c)).sub_const 1).sub
    ((Real.hasDerivAt_log hc0).const_mul (3 / 2 : ℝ))
  convert h using 1 <;>
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring_nf
  funext x
  dsimp [logCapacityDefect]
  ring_nf

/-- The cubic factor of the derivative is positive on `[1, ∞)`. -/
theorem logCapacityCubic_pos (c : ℝ) (hc : 1 ≤ c) :
    0 < 80 * c ^ 3 + 20 * c ^ 2 - 21 * c - 9 := by
  have heq : 80 * c ^ 3 + 20 * c ^ 2 - 21 * c - 9 =
      70 + (c - 1) * (80 * c ^ 2 + 100 * c + 79) := by ring
  have hprod : 0 ≤ (c - 1) * (80 * c ^ 2 + 100 * c + 79) :=
    mul_nonneg (by linarith) (by positivity)
  rw [heq]
  linarith

/-- Rewriting the numerator factors the derivative of the defect, as displayed
in the proof of Lemma 5.5. -/
theorem deriv_logCapacityDefect_eq (c : ℝ) (hc : 1 ≤ c) :
    deriv logCapacityDefect c =
      (c - 1) * (80 * c ^ 3 + 20 * c ^ 2 - 21 * c - 9) /
        (2 * c * Real.sqrt (5 * c ^ 2 - 1) *
          (10 * c ^ 2 + (2 * c + 3) * Real.sqrt (5 * c ^ 2 - 1))) := by
  have hc0 : 0 < c := by linarith
  have hp : 0 < 5 * c ^ 2 - 1 := by nlinarith
  rw [(hasDerivAt_logCapacityDefect c hc).deriv]
  have hs : 0 < Real.sqrt (5 * c ^ 2 - 1) := Real.sqrt_pos.2 hp
  have hs2 : Real.sqrt (5 * c ^ 2 - 1) ^ 2 = 5 * c ^ 2 - 1 := Real.sq_sqrt hp.le
  generalize Real.sqrt (5 * c ^ 2 - 1) = s at hs hs2 ⊢
  have hd : 0 < 10 * c ^ 2 + (2 * c + 3) * s := by positivity
  rw [eq_div_iff (by positivity)]
  field_simp
  linear_combination (-(2 * c + 3) ^ 2) * hs2

/-- The derivative of the defect is strictly positive above one. -/
theorem logCapacityDefect_deriv_pos (c : ℝ) (hc : 1 < c) :
    0 < deriv logCapacityDefect c := by
  have hc0 : 0 < c := by linarith
  have hs : 0 < Real.sqrt (5 * c ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  rw [deriv_logCapacityDefect_eq c hc.le]
  exact div_pos (mul_pos (by linarith) (logCapacityCubic_pos c hc.le)) (by positivity)

/-- The scalar inequality and equality case in `lem:critical-three-log`. -/
theorem log_capacity_scalar_bound (c : ℝ) (hc : 1 ≤ c) :
    (3 / 2 : ℝ) * Real.log c ≤ Real.sqrt (5 * c ^ 2 - 1) - c - 1 ∧
    ((3 / 2 : ℝ) * Real.log c = Real.sqrt (5 * c ^ 2 - 1) - c - 1 ↔ c = 1) := by
  have hcont : ContinuousOn logCapacityDefect (Set.Ici 1) := by
    intro x hx
    exact (hasDerivAt_logCapacityDefect x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn logCapacityDefect (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1) hcont
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact logCapacityDefect_deriv_pos x hx
  have hzero : logCapacityDefect 1 = 0 := by
    norm_num [logCapacityDefect]
  have hnonneg : 0 ≤ logCapacityDefect c := by
    rcases hc.eq_or_lt with rfl | hlt
    · rw [hzero]
    · have := hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hc hlt
      linarith [hzero]
  constructor
  · dsimp [logCapacityDefect] at hnonneg
    linarith
  · constructor
    · intro he
      by_contra hne
      have hlt : 1 < c := lt_of_le_of_ne hc (Ne.symm hne)
      have := hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hc hlt
      dsimp [logCapacityDefect] at this hzero
      linarith
    · intro h
      subst c
      dsimp [logCapacityDefect] at hzero
      linarith

end RigidityBubbles
