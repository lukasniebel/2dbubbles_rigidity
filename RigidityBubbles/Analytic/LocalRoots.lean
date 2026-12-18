module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Local analytic roots -/

@[expose] public section

noncomputable section

open Filter

namespace RigidityBubbles

/-- A nonvanishing analytic germ has a local analytic `n`th root. -/
theorem exists_local_analytic_nth_root {q : ℂ → ℂ} {x : ℂ} (hq : AnalyticAt ℂ q x)
    (hq0 : q x ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r x ∧ r x ≠ 0 ∧
      ∀ᶠ z in nhds x, r z ^ n = q z := by
  let c : ℂ := (q x) ^ ((n : ℂ)⁻¹)
  have hc : c ^ n = q x := Complex.cpow_nat_inv_pow (q x) hn
  have hc0 : c ≠ 0 := by
    intro h
    apply hq0
    rw [← hc, h, zero_pow hn]
  let P : ℂ → ℂ := fun z => z ^ n
  have hp : AnalyticAt ℂ P c := analyticAt_id.pow n
  have hp' : deriv P c ≠ 0 := by
    dsimp [P]
    rw [deriv_pow_field]
    exact mul_ne_zero (by exact_mod_cast hn) (pow_ne_zero _ hc0)
  let inv : ℂ → ℂ := hp.hasStrictDerivAt.localInverse _ _ _ hp'
  have hi : AnalyticAt ℂ inv (q x) := by
    rw [← hc]
    exact hp.analyticAt_localInverse hp'
  have hbase : inv (q x) = c := by
    rw [← hc]
    exact (hp.hasStrictDerivAt.eventually_left_inverse hp').self_of_nhds
  have hr : ∀ᶠ y in nhds (q x), P (inv y) = y := by
    rw [← hc]
    exact hp.hasStrictDerivAt.eventually_right_inverse hp'
  refine ⟨fun z => inv (q z), hi.comp hq, ?_, ?_⟩
  · simpa [hbase] using hc0
  · filter_upwards [hq.continuousAt.eventually hr] with z hz
    simpa [P] using hz

#print axioms exists_local_analytic_nth_root

end RigidityBubbles
