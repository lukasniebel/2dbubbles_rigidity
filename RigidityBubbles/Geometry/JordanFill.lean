module

public import RigidityBubbles.Variational.Admissible
public import RigidityBubbles.Topology.JordanSeparation
public import RigidityBubbles.Topology.JordanFrontier
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.NormNum

/-! Area and boundary preliminaries for the filled Jordan-set bridge. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- A set of finite one-dimensional Hausdorff measure has zero planar volume. -/
theorem planar_volume_zero_of_finite_length (S : Set ℂ)
    (hS : (Measure.hausdorffMeasure 1 : Measure ℂ) S < ⊤) : volume S = 0 := by
  have h2 : (Measure.hausdorffMeasure 2 : Measure ℂ) S = 0 := by
    rcases Measure.hausdorffMeasure_zero_or_top (show (1 : ℝ) < 2 by norm_num) S with h | h
    · exact h
    · exact False.elim ((ne_of_lt hS) h)
  have hE : (Measure.euclideanHausdorffMeasure 2 : Measure ℂ) S = 0 := by
    simp [Measure.euclideanHausdorffMeasure_def, h2]
  have hvol := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
  rw [Complex.finrank_real_complex] at hvol
  rw [← hvol]
  exact hE

/-- A compact area-π set with rectifiable boundary has nonempty interior. -/
theorem JordanAreaAdmissible.interior_nonempty {E : Set ℂ}
    (hE : JordanAreaAdmissible E) : (interior E).Nonempty := by
  obtain ⟨hcompact, hboundary, harea⟩ := hE
  have hzero : volume (frontier E) = 0 := planar_volume_zero_of_finite_length _ hboundary.2
  by_contra h
  have hempty : interior E = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hfront : frontier E = E := by
    simp [frontier, hcompact.isClosed.closure_eq, hempty]
  rw [hfront, harea] at hzero
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)) hzero

/-- For a closed set, inclusion of its frontier in the closure of its
interior is exactly the remaining filledness condition. -/
theorem closed_eq_closure_interior_of_frontier_subset {E : Set ℂ} (hE : IsClosed E)
    (hfront : frontier E ⊆ closure (interior E)) : E = closure (interior E) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hi : x ∈ interior E
    · exact subset_closure hi
    · apply hfront
      change x ∈ closure E \ interior E
      exact ⟨by simpa [hE.closure_eq] using hx, hi⟩
  · exact closure_minimal interior_subset hE

/-- The two-region separation and positive area force the interior to be connected. -/
theorem JordanAreaAdmissible.interior_connected {E : Set ℂ}
    (hE : JordanAreaAdmissible E) : IsConnected (interior E) := by
  obtain ⟨hcompact, hboundary, harea⟩ := hE
  obtain ⟨p, hp⟩ := (show JordanAreaAdmissible E from ⟨hcompact, hboundary, harea⟩).interior_nonempty
  obtain ⟨γ, hγ, hperiod, hinj, hrange⟩ := hboundary.1
  have hext : Eᶜ.Nonempty := by
    by_contra h
    have hempty : Eᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have huniv : E = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have hx' : x ∈ Eᶜ := hx
      rw [hempty] at hx'
      exact hx'
    have hpoint : γ 0 ∈ frontier E := by rw [← hrange]; exact Set.mem_range_self 0
    simp [huniv] at hpoint
  obtain ⟨A, B, hA, hAc, hB, hBc, hAB, hcover⟩ :=
    jordan_curve_periodic_two_regions hγ hperiod hinj
  have hcover' : A ∪ B = interior E ∪ Eᶜ := by
    rw [hrange, compl_frontier_eq_union_interior, interior_compl,
      hcompact.isClosed.closure_eq] at hcover
    exact hcover
  have hdis : Disjoint (interior E) Eᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hxc
    exact hxc (interior_subset hx)
  have hregion (X Y : Set ℂ) (hX : IsConnected X) (hY : IsConnected Y)
      (hcov : X ∪ Y = interior E ∪ Eᶜ) (hpX : p ∈ X) :
      interior E = X := by
    have hXcover : X ⊆ interior E ∪ Eᶜ := by rw [← hcov]; exact Set.subset_union_left
    have hYcover : Y ⊆ interior E ∪ Eᶜ := by rw [← hcov]; exact Set.subset_union_right
    have hXside := IsPreconnected.subset_or_subset isOpen_interior hcompact.isClosed.isOpen_compl
      hdis hXcover hX.isPreconnected
    have hYside := IsPreconnected.subset_or_subset isOpen_interior hcompact.isClosed.isOpen_compl
      hdis hYcover hY.isPreconnected
    have hXin : X ⊆ interior E := by
      rcases hXside with h | h
      · exact h
      · exact False.elim ((h hpX) (interior_subset hp))
    have hYout : Y ⊆ Eᶜ := by
      rcases hYside with h | h
      · obtain ⟨q, hq⟩ := hext
        have hqcover : q ∈ X ∪ Y := by rw [hcov]; exact Or.inr hq
        rcases hqcover with hqX | hqY
        · exact False.elim (hq (interior_subset (hXin hqX)))
        · exact False.elim (hq (interior_subset (h hqY)))
      · exact h
    apply Set.Subset.antisymm
    · intro x hx
      have hxcover : x ∈ X ∪ Y := by rw [hcov]; exact Or.inl hx
      rcases hxcover with hxX | hxY
      · exact hxX
      · exact False.elim ((hYout hxY) (interior_subset hx))
    · exact hXin
  have hpcover : p ∈ A ∪ B := by rw [hcover']; exact Or.inl hp
  rcases hpcover with hpA | hpB
  · rw [hregion A B hAc hBc hcover' hpA]
    exact hAc
  · have hcov : B ∪ A = interior E ∪ Eᶜ := by simpa [Set.union_comm] using hcover'
    rw [hregion B A hBc hAc hcov hpB]
    exact hBc

/-- A Jordan boundary of positive area bounds the closure of the interior. -/
theorem JordanAreaAdmissible.frontier_subset_closure_interior {E : Set ℂ}
    (hE : JordanAreaAdmissible E) : frontier E ⊆ closure (interior E) := by
  obtain ⟨hcompact, hboundary, harea⟩ := hE
  have hfull : JordanAreaAdmissible E := ⟨hcompact, hboundary, harea⟩
  obtain ⟨p, hp⟩ := hfull.interior_nonempty
  have hint := hfull.interior_connected
  obtain ⟨γ, hγ, hperiod, hinj, hrange⟩ := hboundary.1
  have hext : Eᶜ.Nonempty := by
    by_contra h
    have hempty : Eᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have huniv : E = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have hx' : x ∈ Eᶜ := hx
      rw [hempty] at hx'
      exact hx'
    have hpoint : γ 0 ∈ frontier E := by rw [← hrange]; exact Set.mem_range_self 0
    simp [huniv] at hpoint
  obtain ⟨y, hy⟩ := hext
  have hcover : (Set.range γ)ᶜ = interior E ∪ Eᶜ := by
    rw [hrange, compl_frontier_eq_union_interior, interior_compl,
      hcompact.isClosed.closure_eq]
  have hdis : Disjoint (interior E) Eᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hxc
    exact hxc (interior_subset hx)
  have hp' : p ∈ (Set.range γ)ᶜ := by rw [hcover]; exact Or.inl hp
  have hy' : y ∈ (Set.range γ)ᶜ := by rw [hcover]; exact Or.inr hy
  have hcomp : connectedComponentIn (Set.range γ)ᶜ p = interior E := by
    apply Set.Subset.antisymm
    · have hsub : connectedComponentIn (Set.range γ)ᶜ p ⊆ interior E ∪ Eᶜ := by
        rw [← hcover]
        exact connectedComponentIn_subset _ _
      have hsides := IsPreconnected.subset_or_subset isOpen_interior
        hcompact.isClosed.isOpen_compl hdis hsub isPreconnected_connectedComponentIn
      rcases hsides with h | h
      · exact h
      · exact False.elim ((h (mem_connectedComponentIn hp')) (interior_subset hp))
    · apply hint.isPreconnected.subset_connectedComponentIn hp
      rw [hcover]
      exact Set.subset_union_left
  have hne : connectedComponentIn (Set.range γ)ᶜ y ≠
      connectedComponentIn (Set.range γ)ᶜ p := by
    intro heq
    have hyc : y ∈ connectedComponentIn (Set.range γ)ᶜ y := mem_connectedComponentIn hy'
    rw [heq, hcomp] at hyc
    exact hy (interior_subset hyc)
  have hf := jordan_periodic_component_frontier hγ hperiod hinj hp' hy' hne
  rw [hcomp, hrange] at hf
  rw [← hf]
  exact frontier_subset_closure

/-- Every admissible area-constrained Jordan set is filled. -/
theorem JordanAreaAdmissible.toFilledRectifiableJordanSet {E : Set ℂ}
    (hE : JordanAreaAdmissible E) : FilledRectifiableJordanSet E := by
  exact ⟨hE.1, closed_eq_closure_interior_of_frontier_subset hE.1.isClosed
    hE.frontier_subset_closure_interior, hE.interior_connected, hE.2.1⟩

#print axioms JordanAreaAdmissible.toFilledRectifiableJordanSet

end RigidityBubbles

#print axioms RigidityBubbles.closed_eq_closure_interior_of_frontier_subset
#print axioms RigidityBubbles.planar_volume_zero_of_finite_length
#print axioms RigidityBubbles.JordanAreaAdmissible.interior_nonempty
#print axioms RigidityBubbles.JordanAreaAdmissible.interior_connected
