module

public import RigidityBubbles.Branches.BranchRegion
public import RigidityBubbles.Conformal.Exterior
public import RigidityBubbles.Geometry.FilledClosure
public import RigidityBubbles.Geometry.JordanFill

/-! # Area of a Crowdy–Wegmann branch and the normalisation

The coefficient energy reduces to an affine weight times a geometric series. Lemma 3.1
then gives `eq:CW-area-factor`: the curve `Γ_{m,b}` encloses the area `π 𝔞_m(b)`. Hence
`𝔞_m(b) > 0` for every parameter below the threshold, and the map can be rescaled to
enclose the area `π`.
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

/-- The boundary is null, so the domain and its closure have the same area. -/
theorem JordanInterior.volume_closure (D : JordanInterior) :
    volume (closure D.interior) = volume D.interior :=
  measure_closure_of_null_frontier (planar_volume_zero_of_finite_length _
    D.frontier_rectifiable.2)

/-- `eq:CW-area-factor`: before the threshold the curve `Γ_{m,b}` encloses the area
`π 𝔞_m(b)`. -/
theorem crowdyWegmann_area (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) :
    (volume (interior (cwFilled (crowdyWegmannMap m b)))).toReal =
      Real.pi * branchArea m b := by
  let F := crowdyWegmannExteriorMap m hm b hb ht
  have hf : CWRegular F.φ := crowdyWegmann_cwRegular m hm b hb ht
  let D := cwDomain F hf
  have he : cwFilled (crowdyWegmannMap m b) = closure D.interior := cw_omitted_filled F hf
  have h := (exterior_area _ (he.symm ▸ D.filled_rectifiable_closure) F).2.2
  change (volume D.interior).toReal = _
  rw [← D.volume_closure, ← he, h]
  change Real.pi * 1 ^ 2 * (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖cwBeta m b (n + 1)‖ ^ 2) = _
  rw [cwBeta_energy m hm b hb ht, sub_sub_cancel, one_pow, mul_one]

/-- The area factor is positive for every parameter below the threshold. -/
theorem branchArea_pos (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) : 0 < branchArea m b := by
  let F := crowdyWegmannExteriorMap m hm b hb ht
  have hf : CWRegular F.φ := crowdyWegmann_cwRegular m hm b hb ht
  let D := cwDomain F hf
  have hpos : 0 < volume D.interior :=
    D.interior_open.measure_pos volume D.interior_connected.nonempty
  have hfin : volume D.interior < ⊤ :=
    (measure_mono subset_closure).trans_lt
      (D.filled_rectifiable_closure.1.measure_lt_top (μ := volume))
  have h := ENNReal.toReal_pos hpos.ne' hfin.ne
  change 0 < (volume (interior (cwFilled (crowdyWegmannMap m b)))).toReal at h
  rw [crowdyWegmann_area m hm b hb ht] at h
  exact pos_of_mul_pos_right h Real.pi_pos.le

/-- The normalised branch fulfils the closed-exterior conditions. -/
theorem normalisedBranchMap_cwRegular (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) : CWRegular (normalisedBranchMap m b) :=
  (crowdyWegmann_cwRegular m hm b hb ht).const_smul
    (inv_ne_zero (Real.sqrt_pos.mpr (branchArea_pos m hm b hb ht)).ne')

/-- The normalised branch map as an exterior map. -/
def cwExteriorMap (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m) :
    ExteriorMap (cwFilled (normalisedBranchMap m b)) where
  φ := normalisedBranchMap m b
  c := (Real.sqrt (branchArea m b))⁻¹
  β := cwBeta m b
  analytic := fun z hz => (normalisedBranchMap_cwRegular m hm b hb ht).analytic z (le_of_lt hz)
  bijective := by
    rw [cwFilled, compl_compl]
    exact ((normalisedBranchMap_cwRegular m hm b hb ht).injective.mono
      fun z hz => show 1 ≤ ‖z‖ from le_of_lt hz).bijOn_image
  positive := inv_pos.mpr (Real.sqrt_pos.mpr (branchArea_pos m hm b hb ht))
  laurent := fun z hz => by
    have hn : (((Real.sqrt (branchArea m b))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_pos.mpr (branchArea_pos m hm b hb ht)).ne')
    rw [normalisedBranchMap, Complex.real_smul, mul_div_cancel_left₀ _ hn]
    exact cwBeta_laurent m hm b hb ht z hz

/-- The normalised curve encloses the area `π`. -/
theorem cw_normalised_area (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : 0 ≤ b) (ht : b < branchThreshold m)
    (D : JordanInterior) (he : cwFilled (normalisedBranchMap m b) = closure D.interior) :
    planarArea D.interior = ENNReal.ofReal Real.pi := by
  have ha := branchArea_pos m hm b hb ht
  have h := (exterior_area _ (he.symm ▸ D.filled_rectifiable_closure)
    (cwExteriorMap m hm b hb ht)).2.2
  have hfin := D.filled_rectifiable_closure.1.measure_lt_top (μ := volume)
  have hpi : (volume (closure D.interior)).toReal = Real.pi := by
    rw [← he, h]
    change Real.pi * (Real.sqrt (branchArea m b))⁻¹ ^ 2 *
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖cwBeta m b (n + 1)‖ ^ 2) = Real.pi
    rw [cwBeta_energy m hm b hb ht, inv_pow, Real.sq_sqrt ha.le, sub_sub_cancel, mul_assoc,
      inv_mul_cancel₀ ha.ne', mul_one]
  change volume D.interior = _
  rw [← D.volume_closure, ← hpi, ENNReal.ofReal_toReal hfin.ne]

end RigidityBubbles
