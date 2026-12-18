module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Green signed-area source port: ForMathlib/Analysis/SpecialFunctions/AngleLift

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/ForMathlib/Analysis/SpecialFunctions/AngleLift.lean (Git blob e11f4a789831294e9bf0233ae17a6335b44c4585). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

namespace Real

/-- Continuous real angle lifts of the same circle-valued map differ by a constant. -/
theorem sub_eq_sub_of_cos_eq_cos_of_sin_eq_sin {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {θ ψ : X → ℝ} (hθ : Continuous θ) (hψ : Continuous ψ)
    (hcos : ∀ x, Real.cos (θ x) = Real.cos (ψ x))
    (hsin : ∀ x, Real.sin (θ x) = Real.sin (ψ x)) (x y : X) :
    θ x - ψ x = θ y - ψ y := by
  have hsub : Set.range (fun z ↦ θ z - ψ z) ⊆ Set.range (fun n : ℤ ↦ 2 * Real.pi * n) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj (hcos z) (hsin z))
    exact ⟨n, hn.symm⟩
  have hconst := (Set.countable_range (fun n : ℤ ↦ 2 * Real.pi * n)).isTotallyDisconnected
    _ hsub (isPreconnected_range (hθ.sub hψ))
  exact hconst (Set.mem_range_self x) (Set.mem_range_self y)

end Real
