module

public import RigidityBubbles.Conformal.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# The affine equality case

The Laurent expansion in Lemma 3.1 (`lem:exterior-area`) identifies the
omitted disk when every negative Laurent coefficient vanishes. This step
is shared by Theorem 1.1 and Proposition 5.1.
-/

@[expose] public section

open Set

namespace RigidityBubbles

/-- An exterior map with no negative Laurent terms omits precisely a closed disk. -/
theorem ExteriorMap.closedBall_of_coeff_zero {E : Set ℂ} (F : ExteriorMap E)
    (hβ : ∀ n, F.β (n + 1) = 0) : E = Metric.closedBall ((F.c : ℂ) * F.β 0) F.c := by
  have haffine : ∀ z ∈ exteriorDisk, F.φ z = (F.c : ℂ) * (z + F.β 0) := by
    intro z hz
    have hs := F.laurent z hz
    have hzsum : HasSum (fun n : ℕ => F.β (n + 1) * z⁻¹ ^ (n + 1)) 0 := by
      simp [hβ]
    have heq := hs.unique hzsum
    have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
    rw [mul_comm (F.c : ℂ)]
    apply (div_eq_iff hc).mp
    linear_combination heq
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  have hnorm (z : ℂ) :
      ‖(F.c : ℂ) * (z + F.β 0) - (F.c : ℂ) * F.β 0‖ = F.c * ‖z‖ := by
    rw [show (F.c : ℂ) * (z + F.β 0) - (F.c : ℂ) * F.β 0 =
      (F.c : ℂ) * z by ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos F.positive]
  have hcomp (w : ℂ) : w ∈ (E)ᶜ ↔
      F.c < ‖w - (F.c : ℂ) * F.β 0‖ := by
    constructor
    · intro hw
      obtain ⟨z, hz, rfl⟩ := F.bijective.surjOn hw
      rw [haffine z hz, hnorm]
      exact (lt_mul_iff_one_lt_right F.positive).2 hz
    · intro hw
      let z : ℂ := w / (F.c : ℂ) - F.β 0
      have heq : (F.c : ℂ) * (z + F.β 0) = w := by
        dsimp [z]
        field_simp; ring
      have hz : z ∈ exteriorDisk := by
        change 1 < ‖z‖
        have hw' : F.c < F.c * ‖z‖ := by simpa [← heq, hnorm] using hw
        exact (lt_mul_iff_one_lt_right F.positive).1 hw'
      have him := F.bijective.1 hz
      rw [haffine z hz, heq] at him
      exact him
  ext w
  have hw := hcomp w
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm] at hw ⊢
  exact not_iff_not.mp (hw.trans not_le.symm)

#print axioms ExteriorMap.closedBall_of_coeff_zero

end RigidityBubbles
