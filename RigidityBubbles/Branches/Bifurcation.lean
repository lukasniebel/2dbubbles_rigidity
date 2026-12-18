module

public import RigidityBubbles.Branches.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Expansion of the branch Weber number at the bifurcation point

The discussion after (4.5) `eq:CW-normalised-Weber-number` in Section 4:
expanding the normalised Weber number gives

`Weₘ(b) = (m + 1) + sₘ b² + O(b⁴)`,  `sₘ = 2m(m + 1)(4m − m² + 1)/(m − 1)`,

so `We₂(b) = 3 + 60 b² + O(b⁴)`. The branches with `m = 2, 3, 4` initially
move towards larger Weber numbers and those with `m ≥ 5` towards smaller ones.

The remainder is explicit: with `u = b²`, the difference of the square of the
normalised factor and of `(1 + sₘ u/(m + 1))²` is `u²` times a rational
function regular at `u = 0`, given by `branchRemainderNum` and
`branchRemainderDen`.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace RigidityBubbles

/-- The second-order coefficient in the expansion of the branch Weber number. -/
def branchSlope (m : ℕ) : ℝ :=
  2 * (m : ℝ) * ((m : ℝ) + 1) * (4 * (m : ℝ) - (m : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)

/-- The numerator of the area factor after clearing its denominators. -/
def branchAreaNum (x u : ℝ) : ℝ :=
  (x - 1) * (1 - (x - 1) ^ 2 * u) ^ 2 - 16 * x ^ 2 * u * (1 + (x - 1) * u)

/-- Numerator of the second-order remainder. -/
def branchRemainderNum (x u : ℝ) : ℝ :=
  (4*x*(x - 1)*(x + 1)*(x^4 - 2*x^3 + 28*x^2 - 2*x - 1)) +
  (-4*x*(x + 1)*(3*x^7 - 7*x^6 - 5*x^5 - 111*x^4 + 65*x^3 - 77*x^2 + x + 3)) * u +
  (4*x*(x - 1)*(x + 1)^2*(2*x^7 - 11*x^6 - 68*x^5 + 339*x^4 + 2*x^3 + 59*x^2 - 3)) * u ^ 2 +
  (4*x*(x - 1)^2*(x + 1)^3*(x^2 - 4*x - 1)*(x^5 + 13*x^4 - 78*x^3 + 2*x^2 - 3*x + 1)) * u ^ 3 +
  (-4*x^2*(x - 1)^3*(x + 1)^4*(x^2 - 6*x + 1)*(x^2 - 4*x - 1)^2) * u ^ 4

/-- Denominator of the second-order remainder. -/
def branchRemainderDen (x u : ℝ) : ℝ :=
  (x - 1) ^ 2 * (1 + (x - 1) * (x + 1) * u) ^ 2 * branchAreaNum x u

/-- The exact second-order identity for the square of the normalised factor. -/
theorem branch_square_identity (x u : ℝ) (hx : x - 1 ≠ 0) (h1 : 1 - (x - 1) ^ 2 * u ≠ 0)
    (h2 : 1 + (x - 1) * (x + 1) * u ≠ 0) (hA : branchAreaNum x u ≠ 0) :
    ((1 - (x + 1) ^ 2 * u) / (1 + (x - 1) * (x + 1) * u)) ^ 2 /
        (1 - (16 * x ^ 2 * u / (x - 1)) * ((1 + (x - 1) * u) / (1 - (x - 1) ^ 2 * u) ^ 2)) -
      (1 + 2 * x * (4 * x - x ^ 2 + 1) / (x - 1) * u) ^ 2 =
      u ^ 2 * (branchRemainderNum x u / branchRemainderDen x u) := by
  have hA' : 1 - (16 * x ^ 2 * u / (x - 1)) * ((1 + (x - 1) * u) / (1 - (x - 1) ^ 2 * u) ^ 2) =
      branchAreaNum x u / ((x - 1) * (1 - (x - 1) ^ 2 * u) ^ 2) := by
    unfold branchAreaNum
    generalize 1 - (x - 1) ^ 2 * u = y at h1 ⊢
    field_simp
  rw [hA']
  unfold branchRemainderDen
  generalize hN : branchAreaNum x u = A at hA ⊢
  generalize hy : 1 - (x - 1) ^ 2 * u = y at h1 ⊢
  generalize hz : 1 + (x - 1) * (x + 1) * u = z at h2 ⊢
  field_simp
  rw [← hN, ← hy, ← hz]
  unfold branchAreaNum branchRemainderNum
  ring

/-- The normalised factor `Weₘ(b)/(m + 1)`. -/
private def branchFactor (m : ℕ) (b : ℝ) : ℝ :=
  ((1 - ((m : ℝ) + 1) ^ 2 * b ^ 2) / (1 + ((m : ℝ) - 1) * ((m : ℝ) + 1) * b ^ 2)) /
    Real.sqrt (branchArea m b)

private theorem branchArea_continuous_zero (m : ℕ) : ContinuousAt (branchArea m) 0 := by
  unfold branchArea
  apply ContinuousAt.sub continuousAt_const
  apply ContinuousAt.mul
  · exact (continuousAt_const.mul (continuous_pow 2).continuousAt).div_const _
  · apply ContinuousAt.div
    · exact continuousAt_const.add (continuousAt_const.mul (continuous_pow 2).continuousAt)
    · exact (continuousAt_const.sub
        (continuousAt_const.mul (continuous_pow 2).continuousAt)).pow 2
    · simp

private theorem branchArea_zero (m : ℕ) : branchArea m 0 = 1 := by
  simp [branchArea]

private theorem branchFactor_continuous_zero (m : ℕ) : ContinuousAt (branchFactor m) 0 := by
  unfold branchFactor
  apply ContinuousAt.div
  · apply ContinuousAt.div
    · exact continuousAt_const.sub (continuousAt_const.mul (continuous_pow 2).continuousAt)
    · exact continuousAt_const.add (continuousAt_const.mul (continuous_pow 2).continuousAt)
    · simp
  · exact Real.continuous_sqrt.continuousAt.comp (branchArea_continuous_zero m)
  · simp [branchArea_zero]

private theorem branchFactor_zero (m : ℕ) : branchFactor m 0 = 1 := by
  simp [branchFactor, branchArea_zero]

private theorem branchAreaNum_continuous (x : ℝ) : Continuous (branchAreaNum x) := by
  unfold branchAreaNum
  fun_prop

/-- The expansion `Weₘ(b) = (m + 1) + sₘ b² + O(b⁴)` as `b → 0`. -/
theorem branchWeber_expansion (m : ℕ) (hm : 2 ≤ m) :
    (fun b => branchWeber m b - ((m : ℝ) + 1) - branchSlope m * b ^ 2) =O[𝓝 0]
      fun b => b ^ 4 := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hm
  have hx1 : x - 1 ≠ 0 := by linarith
  set c : ℝ := 2 * x * (4 * x - x ^ 2 + 1) / (x - 1) with hc
  let g := branchFactor m
  let H : ℝ → ℝ := fun b =>
    (x + 1) * (branchRemainderNum x (b ^ 2) / branchRemainderDen x (b ^ 2)) /
      (g b + 1 + c * b ^ 2)
  have hsq : Continuous fun b : ℝ => b ^ 2 := continuous_pow 2
  have hAnum0 : branchAreaNum x 0 = x - 1 := by simp [branchAreaNum]
  have hden0 : branchRemainderDen x 0 ≠ 0 := by
    simp only [branchRemainderDen, hAnum0]
    simp [hx1]
  have hgc : ContinuousAt g 0 := branchFactor_continuous_zero m
  have hg0 : g 0 = 1 := branchFactor_zero m
  have hdc : ContinuousAt (fun b => g b + 1 + c * b ^ 2) 0 :=
    (hgc.add continuousAt_const).add (continuousAt_const.mul hsq.continuousAt)
  have hd0 : g 0 + 1 + c * 0 ^ 2 ≠ 0 := by rw [hg0]; norm_num
  have hHc : ContinuousAt H 0 := by
    apply ContinuousAt.div _ hdc hd0
    apply continuousAt_const.mul
    apply ContinuousAt.div
    · unfold branchRemainderNum
      fun_prop
    · unfold branchRemainderDen branchAreaNum
      fun_prop
    · simpa using hden0
  -- eventual nondegeneracy near zero
  have hev : ∀ᶠ b in 𝓝 (0 : ℝ), 0 < branchArea m b ∧ 1 - (x - 1) ^ 2 * b ^ 2 ≠ 0 ∧
      1 + (x - 1) * (x + 1) * b ^ 2 ≠ 0 ∧ branchAreaNum x (b ^ 2) ≠ 0 ∧
      g b + 1 + c * b ^ 2 ≠ 0 := by
    refine ((branchArea_continuous_zero m).eventually (lt_mem_nhds
      (by rw [branchArea_zero]; norm_num : (0 : ℝ) < branchArea m 0))).and
      (((continuousAt_const.sub (continuousAt_const.mul hsq.continuousAt)).eventually_ne
        (by simp)).and (((continuousAt_const.add
          (continuousAt_const.mul hsq.continuousAt)).eventually_ne (by simp)).and
        ((((branchAreaNum_continuous x).comp hsq).continuousAt.eventually_ne
          (by simpa [hAnum0] using hx1)).and (hdc.eventually_ne hd0))))
  have heq : (fun b => b ^ 4 * H b) =ᶠ[𝓝 0]
      fun b => branchWeber m b - ((m : ℝ) + 1) - branchSlope m * b ^ 2 := by
    filter_upwards [hev] with b ⟨hA, h1, h2, h3, h4⟩
    have hgsq : g b ^ 2 = ((1 - (x + 1) ^ 2 * b ^ 2) / (1 + (x - 1) * (x + 1) * b ^ 2)) ^ 2 /
        branchArea m b := by
      simp only [g, branchFactor, div_pow, Real.sq_sqrt hA.le, ← hxdef]
    have hid := branch_square_identity x (b ^ 2) hx1 h1 h2 h3
    have harea : branchArea m b =
        1 - (16 * x ^ 2 * b ^ 2 / (x - 1)) *
          ((1 + (x - 1) * b ^ 2) / (1 - (x - 1) ^ 2 * b ^ 2) ^ 2) := by
      simp [branchArea, ← hxdef]
    rw [← harea, ← hgsq] at hid
    have hW : branchWeber m b = (x + 1) * g b := by
      simp only [branchWeber, g, branchFactor, ← hxdef]
      ring
    have hS : branchSlope m = (x + 1) * c := by
      simp only [branchSlope, hc, ← hxdef]
      ring
    rw [hW, hS]
    simp only [H]
    have hfac : g b - (1 + c * b ^ 2) =
        (g b ^ 2 - (1 + c * b ^ 2) ^ 2) / (g b + 1 + c * b ^ 2) := by
      field_simp
      ring
    have hc' : 2 * x * (4 * x - x ^ 2 + 1) / (x - 1) * b ^ 2 = c * b ^ 2 := by rw [hc]
    rw [hc'] at hid
    calc b ^ 4 * ((x + 1) * (branchRemainderNum x (b ^ 2) / branchRemainderDen x (b ^ 2)) /
          (g b + 1 + c * b ^ 2))
        = (x + 1) * (((b ^ 2) ^ 2 * (branchRemainderNum x (b ^ 2) /
            branchRemainderDen x (b ^ 2))) / (g b + 1 + c * b ^ 2)) := by ring
      _ = (x + 1) * (g b - (1 + c * b ^ 2)) := by rw [← hid, hfac]
      _ = (x + 1) * g b - (x + 1) - (x + 1) * c * b ^ 2 := by ring
  have hO : (fun b => b ^ 4 * H b) =O[𝓝 0] fun b => b ^ 4 := by
    have h1 : H =O[𝓝 0] (fun _ => (1 : ℝ)) := hHc.tendsto.isBigO_one ℝ
    simpa using (isBigO_refl (fun b : ℝ => b ^ 4) (𝓝 0)).mul h1
  exact hO.congr' heq (EventuallyEq.refl _ _)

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

#print axioms branchWeber_expansion
#print axioms branchWeber_two_expansion
#print axioms branchWeber_initially_increases
#print axioms branchWeber_initially_decreases

end RigidityBubbles
