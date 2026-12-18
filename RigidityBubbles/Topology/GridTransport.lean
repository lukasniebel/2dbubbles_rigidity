module

public import RigidityBubbles.Topology.PlanarGrid
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Transport of a finite rectangular grid along a homeomorphism. -/

@[expose] public section

noncomputable section

open Set unitInterval

namespace RigidityBubbles

/-- Carry all grid pieces, edges, vertices, parametrizations and openings across
an ambient homeomorphism. -/
def ClosedRectangularGrid.transport {X Y ι η : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : ClosedRectangularGrid X ι η) (h : X ≃ₜ Y) : ClosedRectangularGrid Y ι η := by
  classical
  let P : ∀ e : η, unitInterval ≃ₜ (h '' D.edge e) :=
    fun e => (D.param e).trans (h.image (D.edge e))
  have hpull (s : Set X) (y : Y) (hy : y ∈ h '' s) : h.symm y ∈ s := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  have hparam (e : η) (t : unitInterval) : (P e t : Y) = h (D.param e t : X) := rfl
  refine {
    piece := fun i => h '' D.piece i
    edge := fun e => h '' D.edge e
    vertices := h '' D.vertices
    closed_piece := fun i => h.isClosedMap _ (D.closed_piece i)
    closed_edge := fun i => h.isClosedMap _ (D.closed_edge i)
    finite_vertices := D.finite_vertices.image h
    cover := ?_
    param := P
    endpoint_zero := ?_
    endpoint_one := ?_
    edges_meet := ?_
    edge_vertices := ?_
    cell_edge_meet := ?_
    adj := D.adj
    pieces_at_point := ?_
    opening := ?_ }
  · rw [← Set.image_iUnion, D.cover, Set.image_univ_of_surjective h.surjective]
  · intro e
    rw [hparam]
    exact Set.mem_image_of_mem h (D.endpoint_zero e)
  · intro e
    rw [hparam]
    exact Set.mem_image_of_mem h (D.endpoint_one e)
  · intro e f hfe
    rw [hparam, hparam, ← Set.image_inter h.injective]
    simpa using Set.image_mono (D.edges_meet e f hfe)
  · intro e
    rw [hparam, hparam, ← Set.image_inter h.injective]
    simpa using Set.image_mono (D.edge_vertices e)
  · intro i e
    rcases D.cell_edge_meet i e with he | he
    · exact Or.inl (Set.image_mono he)
    · right
      rw [hparam, hparam, ← Set.image_inter h.injective]
      simpa using Set.image_mono he
  · intro y a b ha hb
    have ha' : h.symm y ∈ D.piece a := hpull _ _ ha
    have hb' : h.symm y ∈ D.piece b := hpull _ _ hb
    have hpath := D.pieces_at_point (h.symm y) a b ha' hb'
    refine Relation.ReflTransGen.mono
      (r := fun c d => D.adj c d ∧ h.symm y ∈ D.piece c ∧ h.symm y ∈ D.piece d)
      (p := fun c d => D.adj c d ∧ y ∈ h '' D.piece c ∧ y ∈ h '' D.piece d)
      ?_ a b hpath
    intro c d hcd
    refine ⟨hcd.1, ?_, ?_⟩
    · exact ⟨h.symm y, hcd.2.1, h.apply_symm_apply y⟩
    · exact ⟨h.symm y, hcd.2.2, h.apply_symm_apply y⟩
  · intro src i hadj
    obtain ⟨e, T, r, he, hTc, hTe, hr, hrT, hrFix, hcells, hedges, hvert⟩ :=
      D.opening src i hadj
    obtain ⟨R, hR, hRT, hRF⟩ := transport_cell_retraction h hr hrT hrFix
    refine ⟨e, h '' T, R, Set.image_mono he, Set.image_mono hTc, ?_, hR, hRT, hRF, ?_, ?_, ?_⟩
    · simpa only [Set.image_iUnion] using Set.image_mono hTe
    · intro j hji hjs
      rw [← Set.image_inter h.injective]
      exact Set.image_mono (hcells j hji hjs)
    · intro f hfe
      rw [← Set.image_inter h.injective]
      exact Set.image_mono (hedges f hfe)
    · rw [← Set.image_inter h.injective]
      exact Set.image_mono hvert

end RigidityBubbles
