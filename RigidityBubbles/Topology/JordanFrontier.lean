module

public import RigidityBubbles.Topology.JordanSeparation
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Frontiers of Jordan complement components -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- Each component of a Jordan-curve complement has the curve as its frontier,
provided a second component exists. -/
theorem jordan_periodic_component_frontier {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hperiod : ∀ t, γ (t + 1) = γ t) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {x y : ℂ} (hx : x ∈ (Set.range γ)ᶜ) (hy : y ∈ (Set.range γ)ᶜ)
    (hne : connectedComponentIn (Set.range γ)ᶜ y ≠
      connectedComponentIn (Set.range γ)ᶜ x) :
    frontier (connectedComponentIn (Set.range γ)ᶜ x) = Set.range γ := by
  obtain ⟨f, hf, hfi, hfr⟩ := periodic_circle_parametrization hγ hperiod hinj
  let H : ℂ ≃ₜ JordanCurve.Plane := JordanCurve.Arcs.complexLIE.toHomeomorph
  let K := JordanCurve.Brouwer.acToSphere
  let r : Metric.sphere (0 : JordanCurve.Plane) 1 → JordanCurve.Plane :=
    fun z => H (f (K.symm z))
  have hr : Continuous r := H.continuous.comp (hf.comp K.symm.continuous)
  have hri : Function.Injective r := H.injective.comp (hfi.comp K.symm.injective)
  have hrange : Set.range r = H '' Set.range γ := by
    change Set.range (H ∘ f ∘ K.symm) = _
    rw [Set.range_comp, K.symm.surjective.range_comp, hfr]
  have hset : H '' (Set.range γ)ᶜ = (Set.range r)ᶜ := by
    rw [hrange, H.image_compl]
  have hcomp (z : ℂ) (hz : z ∈ (Set.range γ)ᶜ) :
      H.symm '' connectedComponentIn (Set.range r)ᶜ (H z) =
        connectedComponentIn (Set.range γ)ᶜ z := by
    rw [← hset, ← H.image_connectedComponentIn hz]
    simp [Set.image_image]
  have hx' : H x ∈ (Set.range r)ᶜ := by rw [← hset]; exact Set.mem_image_of_mem H hx
  have hy' : H y ∈ (Set.range r)ᶜ := by rw [← hset]; exact Set.mem_image_of_mem H hy
  have hne' : connectedComponentIn (Set.range r)ᶜ (H y) ≠
      connectedComponentIn (Set.range r)ᶜ (H x) := by
    intro he
    apply hne
    have := congrArg (Set.image H.symm) he
    simpa only [hcomp y hy, hcomp x hx] using this
  have hb := JordanCurve.component_boundary_eq JordanCurve.Brouwer.brouwerFPT hr hri hx'
    ⟨H y, hy', hne'⟩
  have hb' := congrArg (Set.image H.symm) hb
  rw [H.symm.image_frontier, hcomp x hx, hrange] at hb'
  simpa [Set.image_image] using hb'

#print axioms jordan_periodic_component_frontier

end RigidityBubbles
