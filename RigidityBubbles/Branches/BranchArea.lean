module

public import RigidityBubbles.Branches.BranchExterior
public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Geometry.FilledClosure
public import RigidityBubbles.Geometry.JordanFill

/-! # Evaluation of area on a Crowdy–Wegmann branch

Use the proved exterior area identity on the closed Jordan interior.
The coefficient energy reduces to an affine weight times a geometric series.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- The two real geometric sums behind the area formula, combined linearly. -/
theorem cw_weighted_geometric (a p q : ℝ) (hq : |q| < 1) :
    HasSum (fun k : ℕ => (a * k + (a - 1)) * p^2 * q^k)
      (p^2 * ((a - 1) + q) / (1 - q)^2) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (a * p^2)).add
    ((hasSum_geometric_of_norm_lt_one hn).mul_left ((a - 1) * p^2))
  have heq : a * p^2 * (q / (1 - q)^2) + (a - 1) * p^2 * (1 - q)⁻¹ =
      p^2 * ((a - 1) + q) / (1 - q)^2 := by
    have h : 0 < 1 - q := sub_pos.mpr ((le_abs_self q).trans_lt hq)
    field_simp
    ring
  rw [heq] at hs
  apply hs.congr_fun
  intro k
  ring

/-- The sparse coefficients yield exactly the area deficit in eq:CW-area-factor. -/
theorem cwCoefficient_energy (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) :
    HasSum (fun k => ((cwIndex m k + 1 : ℕ) : ℝ) * ‖(cwCoefficient m b k : ℂ)‖ ^ 2)
      (1 - branchArea m b) := by
  let p := 4 * (m : ℝ) * b / ((m : ℝ) - 1)
  let q := ((m : ℝ) - 1)^2 * b^2
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : |q| < 1 := by
    have hnonneg : 0 ≤ ((m : ℝ) - 1) * b := mul_nonneg (by linarith) hb
    unfold q
    rw [← mul_pow, abs_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ hnonneg (branch_small m hm b hb ht) (by decide)
  have hs := cw_weighted_geometric m p q hq
  have heq : p^2 * (((m : ℝ) - 1) + q) / (1 - q)^2 = 1 - branchArea m b := by
    have hm₁ : 0 < (m : ℝ) - 1 := by linarith
    unfold p q branchArea
    rw [sub_sub_cancel, ← mul_div_assoc]
    congr 1
    field_simp
    ring
  rw [heq] at hs
  apply hs.congr_fun
  intro k
  have hi : ((cwIndex m k + 1 : ℕ) : ℝ) = (m : ℝ) * k + ((m : ℝ) - 1) := by
    have h : (cwIndex m k : ℝ) + 2 = (m : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast cwIndex_add_two m hm k
    push_cast
    linarith
  have hc : ‖(cwCoefficient m b k : ℂ)‖ ^ 2 = p ^ 2 * q ^ k := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, cwCoefficient, mul_pow,
      ← pow_mul, Nat.mul_comm k, pow_mul, neg_sq, mul_pow _ b]
  rw [hi, hc, mul_assoc]

/-- Inserting the zero coefficients preserves the weighted area sum. -/
theorem cwBeta_energy (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖cwBeta m b (n + 1)‖ ^ 2) = 1 - branchArea m b := by
  exact ((cwBeta_hasSum_iff m hm b (fun n z => ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ 2)
    (by simp) _).mpr (cwCoefficient_energy m hm b hb ht)).tsum_eq

/-- The positive dilation cancels the area deficit. -/
theorem cw_area_scale (a : ℝ) (ha : 0 < a) :
    Real.pi * (Real.sqrt a)⁻¹ ^ 2 * (1 - (1 - a)) = Real.pi := by
  have hsq := Real.sq_sqrt ha.le
  rw [inv_pow, hsq, sub_sub_cancel, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- The boundary is null and the closure is compact, so it suffices to compute real area. -/
theorem JordanInterior.cw_area_of_closure (D : JordanInterior)
    (h : (volume (closure D.interior)).toReal = Real.pi) :
    planarArea D.interior = ENNReal.ofReal Real.pi := by
  have hzero := planar_volume_zero_of_finite_length _ D.frontier_rectifiable.2
  have hfin := D.filled_rectifiable_closure.1.measure_lt_top (μ := volume)
  change volume D.interior = _
  rw [← measure_closure_of_null_frontier hzero, ← h, ENNReal.ofReal_toReal hfin.ne]

/-- The branch exterior map and geometry imply the precise area required by the model. -/
theorem cw_normalised_area (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) (ha : 0 < branchArea m b)
    (D : JordanInterior) (he : cwFilled (normalisedBranchMap m b) = closure D.interior) :
    planarArea D.interior = ENNReal.ofReal Real.pi := by
  have hf : FilledRectifiableJordanSet (cwFilled (normalisedBranchMap m b)) :=
    he.symm ▸ D.filled_rectifiable_closure
  have h := (exterior_area _ hf (cwExteriorMap m hm b hb ht ha)).2.2
  apply D.cw_area_of_closure
  rw [← he, h]
  change Real.pi * (Real.sqrt (branchArea m b))⁻¹ ^ 2 *
    (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖cwBeta m b (n + 1)‖ ^ 2) = Real.pi
  rw [cwBeta_energy m hm b hb ht]
  exact cw_area_scale _ ha

end RigidityBubbles

#print axioms RigidityBubbles.cw_normalised_area
