module

public import RigidityBubbles.Conformal.ExteriorLevelSets
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The boundary limit of the exterior area series

This unchanged supporting statement for Lemma 3.1 recovers the undamped
coefficient sum from the finite-radius area identities. It is independent
of the Jacobian calculation and of the large-radius ellipse comparison.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles

/-- The finite-radius identities give a finite limit for the damped sums. -/
theorem gronwall_damped_sum_tendsto {k : ℝ} (hk : 0 < k) (b : ℕ → ℝ)
    (A : ℝ → ℝ) {A₁ : ℝ}
    (hlevel : ∀ r : ℝ, 1 < r →
      A r = k * (r ^ 2 - ∑' n : ℕ, b n / r ^ (2 * (n + 1))))
    (hlim : Tendsto (fun n => A (exteriorLevelRadius n)) atTop (𝓝 A₁)) :
    Tendsto (fun j => ∑' n : ℕ, b n / exteriorLevelRadius j ^ (2 * (n + 1)))
      atTop (𝓝 (1 - A₁ / k)) := by
  have heq (j : ℕ) :
      (∑' n : ℕ, b n / exteriorLevelRadius j ^ (2 * (n + 1))) =
        exteriorLevelRadius j ^ 2 - A (exteriorLevelRadius j) / k := by
    rw [hlevel _ (exteriorLevelRadius_one_lt j)]
    field_simp [ne_of_gt hk]
    ring
  have h := (exteriorLevelRadius_decreases.2.pow 2).sub (hlim.div_const k)
  simp only [one_pow] at h
  simpa only [heq] using h

/-- The nonnegative coefficient series reaches the limiting omitted area at radius one. -/
theorem gronwall_area_boundary_limit {k : ℝ} (hk : 0 < k) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (A : ℝ → ℝ) {A₁ : ℝ}
    (hlevel : ∀ r : ℝ, 1 < r →
      Summable (fun n : ℕ => b n / r ^ (2 * (n + 1))) ∧
      A r = k * (r ^ 2 - ∑' n : ℕ, b n / r ^ (2 * (n + 1))))
    (hlim : Tendsto (fun n => A (exteriorLevelRadius n)) atTop (𝓝 A₁)) :
    Summable b ∧ A₁ = k * (1 - ∑' n, b n) := by
  have hpoint (n : ℕ) :
      Tendsto (fun j => b n / exteriorLevelRadius j ^ (2 * (n + 1)))
        atTop (𝓝 (b n)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => b n) atTop (𝓝 (b n))).div
      (exteriorLevelRadius_decreases.2.pow (2 * (n + 1))) (by norm_num)
    have he : ((fun _ : ℕ => b n) /
        (fun j : ℕ => exteriorLevelRadius j ^ (2 * (n + 1)))) =
        (fun j => b n / exteriorLevelRadius j ^ (2 * (n + 1))) := by
      funext j
      rfl
    rw [he] at h
    simpa only [one_pow, div_one] using h
  have htotal := gronwall_damped_sum_tendsto hk b A
    (fun r hr => (hlevel r hr).2) hlim
  have hbound (N : ℕ) : ∑ n ∈ Finset.range N, b n ≤ 1 - A₁ / k := by
    apply le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun n _ => hpoint n)) htotal
    intro j
    exact ((hlevel _ (exteriorLevelRadius_one_lt j)).1).sum_le_tsum _
      (fun n _ => div_nonneg (hb n)
        (pow_nonneg (le_of_lt (lt_trans zero_lt_one (exteriorLevelRadius_one_lt j))) _))
  have hs : Summable b := summable_of_sum_range_le hb hbound
  have hdom : ∀ᶠ j : ℕ in atTop, ∀ n,
      ‖b n / exteriorLevelRadius j ^ (2 * (n + 1))‖ ≤ b n := by
    apply Filter.Eventually.of_forall
    intro j n
    have hp : 1 ≤ exteriorLevelRadius j ^ (2 * (n + 1)) :=
      one_le_pow₀ (le_of_lt (exteriorLevelRadius_one_lt j))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hb n)
      (le_trans zero_le_one hp))]
    exact div_le_self (hb n) hp
  have hsum := tendsto_tsum_of_dominated_convergence hs hpoint hdom
  have heq : (∑' n, b n) = 1 - A₁ / k := tendsto_nhds_unique hsum htotal
  refine ⟨hs, ?_⟩
  rw [heq]
  field_simp [ne_of_gt hk]
  ring

end RigidityBubbles

#print axioms RigidityBubbles.gronwall_area_boundary_limit

#print axioms RigidityBubbles.gronwall_damped_sum_tendsto
