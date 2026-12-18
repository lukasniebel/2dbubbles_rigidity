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

/-- The derivative of the defect is strictly positive above one. -/
theorem logCapacityDefect_deriv_pos (c : ℝ) (hc : 1 < c) :
    0 < deriv logCapacityDefect c := by
  have hc0 : 0 < c := by linarith
  have hp : 0 < 5 * c ^ 2 - 1 := by nlinarith
  let s := Real.sqrt (5 * c ^ 2 - 1)
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s ^ 2 = 5 * c ^ 2 - 1 := Real.sq_sqrt hp.le
  have hpoly : 0 < 80 * c ^ 3 + 20 * c ^ 2 - 21 * c - 9 := by
    have hprod : 0 < (c - 1) * (80 * c ^ 2 + 100 * c + 79) :=
      mul_pos (by linarith) (by positivity)
    nlinarith [hprod]
  have hprod : 0 < (c - 1) * (80 * c ^ 3 + 20 * c ^ 2 - 21 * c - 9) :=
    mul_pos (by linarith) hpoly
  have hs2mul := congrArg (fun x : ℝ => (2 * c + 3) ^ 2 * x) hs2
  have hsquare : ((2 * c + 3) * s) ^ 2 < (10 * c ^ 2) ^ 2 := by
    nlinarith [hs2mul, hprod]
  have hn : 0 < 10 * c ^ 2 - (2 * c + 3) * s := by
    have hnonneg : 0 ≤ (2 * c + 3) * s := by positivity
    nlinarith
  have hd : 0 < 2 * c * s := by positivity
  rw [(hasDerivAt_logCapacityDefect c hc.le).deriv]
  change 0 < 5 * c / s - 1 - 3 / (2 * c)
  have heq : 5 * c / s - 1 - 3 / (2 * c) =
      (10 * c ^ 2 - (2 * c + 3) * s) / (2 * c * s) := by
    field_simp [ne_of_gt hc0, ne_of_gt hs]
    ring
  rw [heq]
  exact div_pos hn hd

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
