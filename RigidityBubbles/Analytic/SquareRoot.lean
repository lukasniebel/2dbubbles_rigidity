module

public import RigidityBubbles.Analytic.Basic
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination

/-! # Analytic branches of square roots -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A zero-free analytic function on a simply connected open complex domain has
an analytic square root. -/
theorem exists_analytic_square_root {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z, g z ^ 2 = f z := by
  have hfc : ContinuousOn f U := hf.continuousOn
  have hz : 0 ∉ f '' U := by
    rintro ⟨z, hz, heq⟩
    exact hf0 z hz heq
  obtain ⟨g, hgc, hgf⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hfc hz two_ne_zero
  have hg0 : ∀ z ∈ U, g z ≠ 0 := by
    intro z hz hg
    apply hf0 z hz
    simpa [hg] using (hgf z).symm
  refine ⟨g, ?_, hgf⟩
  apply DifferentiableOn.analyticOnNhd _ hUo
  intro z hz
  exact ((hasDerivAt_pow 2 (g z)).of_comp_left
    (hgc.continuousAt (hUo.mem_nhds hz))
    ((hf z hz).differentiableAt.hasDerivAt)
    (by simpa using hg0 z hz)
    (.of_forall hgf)).differentiableAt.differentiableWithinAt

/-- If the function takes the value one at the origin, choose the square-root
branch that also takes the value one there. -/
theorem exists_normalized_analytic_square_root {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) (h1 : f 0 = 1) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      (∀ z, g z ^ 2 = f z) ∧ g 0 = 1 := by
  obtain ⟨g, hg, hsq⟩ := exists_analytic_square_root hUo hUc hf hf0
  have hs : g 0 ^ 2 = 1 := (hsq 0).trans h1
  have hprod : (g 0 - 1) * (g 0 + 1) = 0 := by
    calc
      (g 0 - 1) * (g 0 + 1) = g 0 ^ 2 - 1 := by ring
      _ = 0 := by rw [hs]; ring
  rcases mul_eq_zero.mp hprod with hp | hm
  · exact ⟨g, hg, hsq, sub_eq_zero.mp hp⟩
  · refine ⟨-g, hg.neg, ?_, ?_⟩
    · intro z
      simpa using hsq z
    · have : g 0 = -1 := by linear_combination hm
      simp [this]

end RigidityBubbles
