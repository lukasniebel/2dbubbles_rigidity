module

public import RigidityBubbles.Topology.JordanCurve
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Connected regions of a planar complement -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- A periodic simple parametrization descends to a continuous injection of the
additive circle, with the same image. -/
theorem periodic_circle_parametrization {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hperiod : ∀ t, γ (t + 1) = γ t) (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    ∃ f : AddCircle (1 : ℝ) → ℂ, Continuous f ∧ Function.Injective f ∧
      Set.range f = Set.range γ := by
  have hp : Function.Periodic γ 1 := hperiod
  let f : AddCircle (1 : ℝ) → ℂ := hp.lift
  have hf (x : AddCircle (1 : ℝ)) : f x =
      γ ((AddCircle.equivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) := by
    let t := AddCircle.equivIco (1 : ℝ) 0 x
    have ht : ((t : ℝ) : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
    calc
      f x = f ((t : ℝ) : AddCircle (1 : ℝ)) := congrArg f ht.symm
      _ = γ (t : ℝ) := hp.lift_coe _
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq : f = AddCircle.liftIco 1 0 γ := by
      funext x
      exact hf x
    rw [heq]
    exact AddCircle.liftIco_zero_continuous (by simpa using (hperiod 0).symm)
      hγ.continuousOn
  · intro x y hxy
    have hxy' : γ ((AddCircle.equivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) =
        γ ((AddCircle.equivIco (1 : ℝ) 0 y : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) := by
      simpa only [← hf] using hxy
    apply (AddCircle.equivIco (1 : ℝ) 0).injective
    apply Subtype.ext
    exact hinj (by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 x).property)
      (by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 y).property) hxy'
  · apply Set.Subset.antisymm
    · rintro z ⟨x, rfl⟩
      exact ⟨_, (hf x).symm⟩
    · rintro z ⟨t, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)), hp.lift_coe t⟩

/-- An open set with exactly two connected components is the disjoint union of two
open connected regions. -/
theorem two_regions_of_card_components {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U)
    (hcard : Nat.card (ConnectedComponents U) = 2) :
    ∃ A B : Set X, IsOpen A ∧ IsConnected A ∧ IsOpen B ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = U := by
  obtain ⟨a, b, hab, hcover⟩ := Nat.card_eq_two_iff.mp hcard
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have hne : connectedComponentIn U x.val ≠ connectedComponentIn U y.val :=
    (JordanCurve.Counting.connectedComponents_subtype_eq_iff x.property y.property).not.mp hab
  refine ⟨connectedComponentIn U x.val, connectedComponentIn U y.val,
    hU.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr x.property,
    hU.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr y.property, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  · apply Set.Subset.antisymm
    · exact Set.union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
    · intro z hz
      have hz' : ConnectedComponents.mk (⟨z, hz⟩ : U) ∈
          ({ConnectedComponents.mk x, ConnectedComponents.mk y} : Set (ConnectedComponents U)) := by
        rw [hcover]
        exact Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases hz' with hz' | hz'
      · left
        have heq := (JordanCurve.Counting.connectedComponents_subtype_eq_iff hz x.property).mp hz'
        rw [← heq]
        exact mem_connectedComponentIn hz
      · right
        have heq := (JordanCurve.Counting.connectedComponents_subtype_eq_iff hz y.property).mp hz'
        rw [← heq]
        exact mem_connectedComponentIn hz

/-- Jordan separation for a continuous simple periodic parametrization. -/
theorem jordan_curve_periodic_two_regions {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hperiod : ∀ t, γ (t + 1) = γ t) (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsConnected A ∧ IsOpen B ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = (Set.range γ)ᶜ := by
  obtain ⟨f, hf, hfi, hfr⟩ := periodic_circle_parametrization hγ hperiod hinj
  let H : ℂ ≃ₜ JordanCurve.Plane := JordanCurve.Arcs.complexLIE.toHomeomorph
  let K := JordanCurve.Brouwer.acToSphere
  let r : Metric.sphere (0 : JordanCurve.Plane) 1 → JordanCurve.Plane :=
    fun z => H (f (K.symm z))
  have hr : Continuous r := H.continuous.comp (hf.comp K.symm.continuous)
  have hri : Function.Injective r := H.injective.comp (hfi.comp K.symm.injective)
  have hcard := JordanCurve.jordan_curve r hr hri
  have hopen : IsOpen (Set.range r)ᶜ := (isCompact_range hr).isClosed.isOpen_compl
  obtain ⟨A, B, hA, hAc, hB, hBc, hAB, hcover⟩ :=
    two_regions_of_card_components hopen hcard
  refine ⟨H.symm '' A, H.symm '' B, H.symm.isOpenMap _ hA,
    hAc.image _ H.symm.continuous.continuousOn, H.symm.isOpenMap _ hB,
    hBc.image _ H.symm.continuous.continuousOn,
    Set.disjoint_image_of_injective H.symm.injective hAB, ?_⟩
  rw [← Set.image_union, hcover, H.symm.image_compl]
  have hrange : Set.range r = H '' Set.range γ := by
    change Set.range (H ∘ f ∘ K.symm) = _
    rw [Set.range_comp, K.symm.surjective.range_comp, hfr]
  rw [hrange]
  simp [Set.image_image]

end RigidityBubbles

#print axioms RigidityBubbles.jordan_curve_periodic_two_regions
