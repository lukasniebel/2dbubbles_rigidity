module

public import RigidityBubbles.Topology.PlanarContraction
public import Mathlib.Data.Fintype.Option

/-! # Gluing a filling over a finite rectangular grid -/

@[expose] public section

noncomputable section

open Set unitInterval

namespace RigidityBubbles

/-- Incidences of a finite rectangular subdivision, including the exterior as a cover piece.
Each side seen from a neighboring piece can be removed by a three-side retraction. -/
structure ClosedRectangularGrid (X ι η : Type*) [TopologicalSpace X] where
  /-- The cover piece at `none` is the closed exterior of the rectangle. -/
  piece : Option ι → Set X
  /-- Grid edges. -/
  edge : η → Set X
  /-- Grid vertices. -/
  vertices : Set X
  /-- Each cover piece is closed. -/
  closed_piece : ∀ i, IsClosed (piece i)
  /-- Each edge is closed. -/
  closed_edge : ∀ i, IsClosed (edge i)
  /-- The vertices are finite. -/
  finite_vertices : vertices.Finite
  /-- The pieces cover the plane. -/
  cover : (⋃ i, piece i) = univ
  /-- Parametrization of each edge. -/
  param : ∀ e, unitInterval ≃ₜ edge e
  /-- The initial point of every edge is a vertex. -/
  endpoint_zero : ∀ e, (param e 0 : X) ∈ vertices
  /-- The terminal point of every edge is a vertex. -/
  endpoint_one : ∀ e, (param e 1 : X) ∈ vertices
  /-- Distinct edges meet only at endpoints. -/
  edges_meet : ∀ e f, f ≠ e → edge f ∩ edge e ⊆ {(param e 0 : X), (param e 1 : X)}
  /-- An edge contains no vertices other than its endpoints. -/
  edge_vertices : ∀ e, vertices ∩ edge e ⊆ {(param e 0 : X), (param e 1 : X)}
  /-- A cell contains an edge or meets it only at endpoints. -/
  cell_edge_meet : ∀ i e, edge e ⊆ piece (some i) ∨
    piece (some i) ∩ edge e ⊆ {(param e 0 : X), (param e 1 : X)}
  /-- Adjacency across full sides. -/
  adj : Option ι → Option ι → Prop
  /-- All pieces containing a given point can be joined through sides still containing it. -/
  pieces_at_point : ∀ x a b, x ∈ piece a → x ∈ piece b →
    Relation.ReflTransGen (fun c d => adj c d ∧ x ∈ piece c ∧ x ∈ piece d) a b
  /-- The three retained sides of a cell give a retraction of that cell across an opening. -/
  opening : ∀ src i, adj src (some i) → ∃ (e : η) (T : Set X) (r : X → X),
    edge e ⊆ piece (some i) ∧ T ⊆ piece (some i) ∧ T ⊆ (⋃ f, edge f) ∧
    ContinuousOn r (piece (some i)) ∧ MapsTo r (piece (some i)) T ∧ EqOn r id T ∧
    (∀ j, j ≠ i → some j ≠ src → piece (some j) ∩ piece (some i) ⊆ T) ∧
    (∀ f, f ≠ e → edge f ∩ piece (some i) ⊆ T) ∧
    vertices ∩ piece (some i) ⊆ T

/-- Closed cells, all grid edges and all vertices form the domain at each deletion stage.
The map is extended backward, so a deleted opening edge need never be recorded. -/
def gridStage {X ι η : Type*} [TopologicalSpace X] (D : ClosedRectangularGrid X ι η)
    (G : Set X) (A : Finset ι) : Set X :=
  (G ∪ (⋃ i ∈ A, D.piece (some i))) ∪ (⋃ e, D.edge e) ∪ D.vertices

/-- An open side towards an already removed cell permits deleting one remaining cell.
No good cell is removed, and the resulting map fixes their union. -/
theorem grid_stage_retract_one {X ι η : Type*} [TopologicalSpace X] [T1Space X]
    [DecidableEq ι] [Finite η] (D : ClosedRectangularGrid X ι η) (good A : Finset ι)
    {i : ι} (_hi : i ∈ A) (hig : i ∉ good) {src : Option ι}
    (hgood : ∀ j ∈ good, some j ≠ src) (hA : ∀ j ∈ A, some j ≠ src)
    (hopen : D.adj src (some i)) :
    let G := ⋃ j ∈ good, D.piece (some j)
    ∃ R : X → X, ContinuousOn R (gridStage D G A) ∧
      MapsTo R (gridStage D G A) (gridStage D G (A.erase i)) ∧ EqOn R id G := by
  classical
  dsimp only
  let G := ⋃ j ∈ good, D.piece (some j)
  let S := ⋃ j ∈ A.erase i, D.piece (some j)
  obtain ⟨e, T, r, he, hTc, hTe, hr, hrT, hrFix, hcells, hedges, hvert⟩ := D.opening src i hopen
  let P := ⋃ f : {f // f ≠ e}, D.edge f
  let L := (G ∪ S) ∪ P ∪ D.vertices
  have hG : IsClosed G := by
    dsimp [G]
    exact isClosed_biUnion_finset fun j _ => D.closed_piece (some j)
  have hS : IsClosed S := by
    dsimp [S]
    exact isClosed_biUnion_finset fun j _ => D.closed_piece (some j)
  have hP : IsClosed P := by
    dsimp [P]
    exact isClosed_iUnion_of_finite fun f : {f // f ≠ e} => D.closed_edge f
  have hL : IsClosed L := ((hG.union hS).union hP).union D.finite_vertices.isClosed
  have hLC : L ∩ D.piece (some i) ⊆ T := by
    rintro x ⟨hx, hc⟩
    rcases hx with (((hx | hx) | hx) | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hgj, hxj⟩ := mem_iUnion.mp hj
      exact hcells j (fun h => hig (h ▸ hgj)) (hgood j hgj) ⟨hxj, hc⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjA, hxj⟩ := mem_iUnion.mp hj
      exact hcells j (Finset.mem_erase.mp hjA).1 (hA j (Finset.mem_erase.mp hjA).2) ⟨hxj, hc⟩
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      exact hedges f f.property ⟨hf, hc⟩
    · exact hvert ⟨hx, hc⟩
  obtain ⟨R, hR, hRT, hRF⟩ :=
    extend_closed_piece_retraction hL (D.closed_piece (some i)) hTc hrFix hr hrT hLC
  have hCurrent : gridStage D G A ⊆ L ∪ D.piece (some i) := by
    intro x hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjA, hxj⟩ := mem_iUnion.mp hj
      by_cases hij : j = i
      · exact Or.inr (hij ▸ hxj)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,
          mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hij, hjA⟩, hxj⟩⟩))))
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      by_cases hfe : f = e
      · exact Or.inr (he (hfe ▸ hf))
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨f, hfe⟩, hf⟩)))
    · exact Or.inl (Or.inr hx)
  have hNext : L ∪ T ⊆ gridStage D G (A.erase i) := by
    rintro x ((((hx | hx) | hx) | hx) | hx)
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨f, hf⟩))
    · exact Or.inr hx
    · exact Or.inl (Or.inr (hTe hx))
  exact ⟨R, hR.mono hCurrent, fun _ hx => hNext (hRT (hCurrent hx)),
    fun _ hx => hRF (Or.inl (Or.inl (Or.inl (Or.inl hx))))⟩

/-- Extend the identity on the good cells over all grid edges and vertices.
Edges already in good cells keep their original values. -/
theorem grid_map_on_good_cells {X ι η : Type*} [TopologicalSpace X] [T1Space X]
    [Fintype η] (D : ClosedRectangularGrid X ι η) (good : Finset ι)
    {U : Set X} (hU : IsPathConnected U) (hgood : ∀ i ∈ good, D.piece (some i) ⊆ U) :
    let G := ⋃ j ∈ good, D.piece (some j)
    ∃ f : X → X, ContinuousOn f (gridStage D G ∅) ∧ MapsTo f (gridStage D G ∅) U ∧ EqOn f id G := by
  classical
  dsimp only
  let G := ⋃ j ∈ good, D.piece (some j)
  let V := D.vertices
  let A := G ∪ V
  let edges := Finset.univ.filter (fun e : η => ¬ D.edge e ⊆ G)
  obtain ⟨a, ha⟩ := hU.nonempty
  let v : X → X := G.piecewise id (fun _ => a)
  have hG : IsClosed G := isClosed_biUnion_finset fun j _ => D.closed_piece (some j)
  have hGU : G ⊆ U := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hjgood, hxj⟩ := mem_iUnion.mp hj
    exact hgood j hjgood hxj
  have hvU : MapsTo v V U := by
    intro x _
    by_cases hx : x ∈ G
    · simpa [v, hx] using hGU hx
    · simp [v, hx, ha]
  obtain ⟨f, hf, hfU, hfg, _⟩ := exists_map_on_closed_union hG D.finite_vertices.isClosed
    continuous_id.continuousOn (D.finite_vertices.continuousOn v)
    (fun _ hx => hGU hx) hvU (fun x hx => by simp [v, hx.1])
  have hmeet (e : {e // e ∈ edges}) : A ∩ D.edge e ⊆
      {(D.param e 0 : X), (D.param e 1 : X)} := by
    rintro x ⟨hx, hxe⟩
    rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjgood, hxj⟩ := mem_iUnion.mp hj
      rcases D.cell_edge_meet j e with hsub | hinter
      · have he : ¬ D.edge e ⊆ G := (Finset.mem_filter.mp e.property).2
        exact (he fun y hy => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjgood, hsub hy⟩⟩).elim
      · exact hinter ⟨hxj, hxe⟩
    · exact D.edge_vertices e ⟨hx, hxe⟩
  obtain ⟨F, hF, hFU, hFf⟩ := extend_map_over_closed_intervals
    (hG.union D.finite_vertices.isClosed) (fun e : {e // e ∈ edges} => D.edge e)
    (fun e => D.closed_edge e) (fun e => D.param e)
    (fun e => Or.inr (D.endpoint_zero e)) (fun e => Or.inr (D.endpoint_one e)) hmeet
    (fun e q hne => D.edges_meet e q (fun h => hne (Subtype.ext h))) hf hfU hU Finset.univ
  have hsub : gridStage D G ∅ ⊆ A ∪ ⋃ e ∈ (Finset.univ : Finset {e // e ∈ edges}), D.edge e := by
    intro x hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact Or.inl (Or.inl hx)
    · simp at hx
    · obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      by_cases he : e ∈ edges
      · exact Or.inr (mem_iUnion.mpr ⟨⟨e, he⟩, mem_iUnion.mpr ⟨Finset.mem_univ _, hxe⟩⟩)
      · have heG : D.edge e ⊆ G := by simpa [edges] using he
        exact Or.inl (Or.inl (heG hxe))
    · exact Or.inl (Or.inr hx)
  exact ⟨F, hF.mono hsub, fun _ hx => hFU (hsub hx),
    fun _ hx => (hFf (Or.inl hx)).trans (hfg hx)⟩

/-- A finite rectangular grid can be mapped into a domain with connected complement,
fixing each of its cells already contained in the domain. -/
theorem grid_fill_fixing_good_cells {X ι η : Type*} [TopologicalSpace X] [T1Space X]
    [Fintype ι] [Fintype η] (D : ClosedRectangularGrid X ι η) {U : Set X}
    (hU : IsPathConnected U) (hK : IsPreconnected Uᶜ) (hout : (Uᶜ ∩ D.piece none).Nonempty) :
    ∃ F : X → X, ContinuousOn F (⋃ i, D.piece (some i)) ∧ MapsTo F (⋃ i, D.piece (some i)) U ∧
      ∀ i, D.piece (some i) ⊆ U → EqOn F id (D.piece (some i)) := by
  classical
  let good := Finset.univ.filter (fun i : ι => D.piece (some i) ⊆ U)
  let bad := Finset.univ.filter (fun i : ι => ¬ D.piece (some i) ⊆ U)
  let G := ⋃ i ∈ good, D.piece (some i)
  have hgood (i : ι) (hi : i ∈ good) : D.piece (some i) ⊆ U := (Finset.mem_filter.mp hi).2
  have hbad (i : ι) (hi : i ∈ bad) : ¬ D.piece (some i) ⊆ U := (Finset.mem_filter.mp hi).2
  obtain ⟨f, hf, hfU, hfG⟩ := grid_map_on_good_cells D good hU hgood
  let adj (a b : Option ι) := D.adj a b ∧ (Uᶜ ∩ D.piece a).Nonempty ∧ (Uᶜ ∩ D.piece b).Nonempty
  have hbridge (a b : Option ι) (h : (Uᶜ ∩ (D.piece a ∩ D.piece b)).Nonempty) :
      Relation.ReflTransGen adj a b := by
    obtain ⟨x, hxK, hxa, hxb⟩ := h
    exact Relation.ReflTransGen.mono
      (r := fun c d => D.adj c d ∧ x ∈ D.piece c ∧ x ∈ D.piece d)
      (p := adj) (fun _ _ h' => ⟨h'.1, ⟨x, hxK, h'.2.1⟩,
      ⟨x, hxK, h'.2.2⟩⟩) a b (D.pieces_at_point x a b hxa hxb)
  have hreach (i : ι) (hi : i ∈ bad) : Relation.ReflTransGen adj none (some i) := by
    obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp (hbad i hi)
    apply finite_closed_cover_reachable hK D.piece D.closed_piece _ adj hbridge hout ⟨x, hxu, hx⟩
    rw [D.cover]
    exact subset_univ _
  have hpeel : ∀ A ⊆ bad, A.Nonempty → ∃ i ∈ A, ∃ r : X → X,
      ContinuousOn r (gridStage D G A) ∧ MapsTo r (gridStage D G A) (gridStage D G (A.erase i)) ∧
        EqOn r id G := by
    intro A hA hn
    obtain ⟨i, hi⟩ := hn
    let done : Set (Option ι) := (some '' (↑A : Set ι))ᶜ
    have hnone : none ∈ done := by simp [done]
    have hsome : some i ∉ done := by exact fun h => h ⟨i, hi, rfl⟩
    obtain ⟨src, hsrc, dst, hdst, hadj⟩ := exists_crossing_of_reflTransGen (hreach i (hA hi))
      hnone hsome
    have hdst' : dst ∈ some '' (↑A : Set ι) := by
      by_contra h
      exact hdst h
    obtain ⟨j, hj, rfl⟩ := hdst'
    refine ⟨j, hj, grid_stage_retract_one D good A hj (fun h => hbad j (hA hj) (hgood j h))
      ?_ (fun k hk h => hsrc ⟨k, hk, h⟩) hadj.1⟩
    intro k hk h
    obtain ⟨x, hxK, hx⟩ := hadj.2.1
    rw [← h] at hx
    exact hxK (hgood k hk hx)
  obtain ⟨F, hF, hFU, hFf⟩ := extend_map_via_cell_peeling (gridStage D G) bad hf hfU hpeel
  have hsub : (⋃ i, D.piece (some i)) ⊆ gridStage D G bad := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    by_cases hi : D.piece (some i) ⊆ U
    · have hi' : i ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', hxi⟩⟩)))
    · have hi' : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', hxi⟩⟩)))
  refine ⟨F, hF.mono hsub, fun _ hx => hFU (hsub hx), ?_⟩
  intro i hi x hx
  have hi' : i ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hxG : x ∈ G := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', hx⟩⟩
  exact (hFf hxG).trans (hfG hxG)

/-- The grid filling contracts any loop covered by good cells, provided that the grid
fills a convex rectangle. -/
theorem grid_contract_loop {E ι η : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T1Space E]
    [Fintype ι] [Fintype η] (D : ClosedRectangularGrid E ι η) {U : Set E} {a : E}
    (p : Path a a) (hQ : Convex ℝ (⋃ i, D.piece (some i)))
    (hp : ∀ t, ∃ i, p t ∈ D.piece (some i) ∧ D.piece (some i) ⊆ U)
    (hU : IsPathConnected U) (hK : IsPreconnected Uᶜ) (hout : (Uᶜ ∩ D.piece none).Nonempty) :
    ∃ H : p.Homotopy (Path.refl a), ∀ t, H t ∈ U := by
  obtain ⟨F, hF, hFU, hfix⟩ := grid_fill_fixing_good_cells D hU hK hout
  refine loop_contraction_of_fixed_map p hQ ?_ hF hFU ?_
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi, _⟩ := hp t
    exact mem_iUnion.mpr ⟨i, hi⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi, hiU⟩ := hp t
    exact hfix i hiU hi

end RigidityBubbles
