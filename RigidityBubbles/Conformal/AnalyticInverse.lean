module

public import RigidityBubbles.Conformal.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analytic inverses on open domains

The analytic inverse step in the normalised exterior mapping construction used
by Lemma 3.1 (`lem:exterior-area`). The set-theoretic inverse agrees locally
with the analytic inverse supplied by the inverse function theorem.

The main declaration is `analytic_inverse_of_bijOn`. This is an auxiliary
construction and does not change the statement of the manuscript's result.
-/

@[expose] public section

noncomputable section

open Filter

namespace RigidityBubbles

/-- A bijective analytic map with nonzero derivative has an analytic inverse on
its image. -/
theorem analytic_inverse_of_bijOn {U V : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hb : Set.BijOn f U V)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ Set.BijOn g V U ∧ Set.InvOn g f U V := by
  let g : ℂ → ℂ := Function.invFunOn f U
  have hi : Set.InvOn g f U V := hb.invOn_invFunOn
  have hg : Set.BijOn g V U := Set.BijOn.symm hi.symm hb
  refine ⟨g, ?_, hg, hi⟩
  intro y hy
  let x : ℂ := g y
  have hx : x ∈ U := hg.mapsTo hy
  have hxy : f x = y := hi.2 hy
  have ha : AnalyticAt ℂ f x := hf x hx
  have hn : deriv f x ≠ 0 := hd x hx
  let F : ℂ → ℂ := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hFy : F y = x := by
    rw [← hxy]
    exact (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hFa : AnalyticAt ℂ F y := by
    rw [← hxy]
    exact ha.analyticAt_localInverse hn
  have hFU : ∀ᶠ t in nhds y, F t ∈ U := by
    apply hFa.continuousAt
    rw [hFy]
    exact hU.mem_nhds hx
  have hright : ∀ᶠ t in nhds y, f (F t) = t := by
    rw [← hxy]
    exact ha.hasStrictDerivAt.eventually_right_inverse hn
  apply hFa.congr
  filter_upwards [hFU, hright] with t ht hft
  have htV : t ∈ V := by
    rw [← hft]
    exact hb.mapsTo ht
  apply hb.injOn ht (hg.mapsTo htV)
  exact hft.trans (hi.2 htV).symm

#print axioms analytic_inverse_of_bijOn

end RigidityBubbles
