module

public import RigidityBubbles.Topology.GridOpenings
public import RigidityBubbles.Topology.GridEdges

/-! Incidences needed for the coordinate grid's three-side openings. -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A grid vertex in a cell lies on an endpoint of each coordinate interval. -/
theorem coordinateGrid_vertex_cell_corners (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) :
    coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ) ∧
        (x.2 = (j.val : ℝ) * δ ∨ x.2 = ((j.val : ℝ) + 1) * δ)} := by
  rintro x ⟨⟨⟨k, l⟩, rfl⟩, hx⟩
  change (k.val : ℝ) * δ ∈ gridInterval δ i.val ∧
    (l.val : ℝ) * δ ∈ gridInterval δ j.val at hx
  rcases gridInterval_gridpoint hδ i.val k.val hx.1 with hk | hk <;>
    rcases gridInterval_gridpoint hδ j.val l.val hx.2 with hl | hl <;>
    simp [hk, hl, Nat.cast_add]

/-- The left, right and top sides of a coordinate cell are grid edges. -/
theorem coordinateGrid_bottom_retained_edges (δ : ℝ) (n : ℕ) (i j : Fin n) :
    {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
      (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
        x.2 = ((j.val : ℝ) + 1) * δ)} ⊆ ⋃ e, coordinateGridEdge δ n e := by
  rintro x ⟨hx, hside | hside | hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.castSucc, j), ?_⟩
    change x.1 ∈ {((i.castSucc.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.succ, j), ?_⟩
    change x.1 ∈ {((i.succ.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa [Nat.cast_add] using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.succ), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.succ.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩

/-- Every grid vertex in the cell belongs to the three sides retained when
its bottom side is opened. -/
theorem coordinateGrid_bottom_retained_vertices (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n) :
    coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
        (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
          x.2 = ((j.val : ℝ) + 1) * δ)} := by
  intro x hx
  have hcorners := coordinateGrid_vertex_cell_corners δ hδ n i j hx
  exact ⟨hx.2, hcorners.1.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

/-- Distinct coordinate cells can intersect only on the boundary of either cell. -/
theorem coordinateGrid_distinct_cells_meet_boundary (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n × Fin n) (hij : j ≠ i) :
    coordinateGridPiece δ n (some j) ∩ coordinateGridPiece δ n (some i) ⊆
      {x | x ∈ coordinateGridPiece δ n (some i) ∧
        (x.1 = (i.1.val : ℝ) * δ ∨ x.1 = ((i.1.val : ℝ) + 1) * δ ∨
         x.2 = (i.2.val : ℝ) * δ ∨ x.2 = ((i.2.val : ℝ) + 1) * δ)} := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  by_cases hfirst : i.1 = j.1
  · have hsecond : i.2.val ≠ j.2.val := by
      intro h
      apply hij
      apply Prod.ext
      · exact hfirst.symm
      · exact (Fin.ext h).symm
    rcases gridInterval_intersection_endpoint hδ hsecond hx.2.2 hx.1.2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have hfirst' : i.1.val ≠ j.1.val := fun h => hfirst (Fin.ext h)
    rcases gridInterval_intersection_endpoint hδ hfirst' hx.2.1 hx.1.1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A point where a grid edge meets a cell lies on the boundary of that cell. -/
theorem coordinateGrid_edge_meet_cell_boundary (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n) (e : CoordinateGridEdgeIndex n) :
    coordinateGridEdge δ n e ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
        (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
         x.2 = (j.val : ℝ) * δ ∨ x.2 = ((j.val : ℝ) + 1) * δ)} := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  cases e with
  | inl e =>
    obtain ⟨k, l⟩ := e
    have hy : x.2 = (l.val : ℝ) * δ := by simpa [coordinateGridEdge] using hx.1.2
    have hgrid : (l.val : ℝ) * δ ∈ gridInterval δ j.val := by
      rw [← hy]
      exact hx.2.2
    rcases gridInterval_gridpoint hδ j.val l.val hgrid with h | h
    · exact Or.inr (Or.inr (Or.inl (by simpa [h] using hy)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [h, Nat.cast_add] using hy)))
  | inr e =>
    obtain ⟨k, l⟩ := e
    have hx' : x.1 = (k.val : ℝ) * δ := by simpa [coordinateGridEdge] using hx.1.1
    have hgrid : (k.val : ℝ) * δ ∈ gridInterval δ i.val := by
      rw [← hx']
      exact hx.2.1
    rcases gridInterval_gridpoint hδ i.val k.val hgrid with h | h
    · exact Or.inl (by simpa [h] using hx')
    · exact Or.inr (Or.inl (by simpa [h, Nat.cast_add] using hx'))

/-- The three sides retained by opening the top side are grid edges. -/
theorem coordinateGrid_top_retained_edges (δ : ℝ) (n : ℕ) (i j : Fin n) :
    {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
      (x.1 = (i.val : ℝ) * δ ∨
        x.1 = ((i.val : ℝ) + 1) * δ ∨
        x.2 = (j.val : ℝ) * δ)} ⊆ ⋃ e, coordinateGridEdge δ n e := by
  rintro x ⟨hx, hside | hside | hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.castSucc, j), ?_⟩
    change x.1 ∈ {((i.castSucc.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa [Nat.cast_add] using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.succ, j), ?_⟩
    change x.1 ∈ {((i.succ.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa [Nat.cast_add] using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.castSucc), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.castSucc.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩

/-- Every cell vertex lies in the retained sides for a top opening. -/
theorem coordinateGrid_top_retained_vertices (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n) :
    coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
        (x.1 = (i.val : ℝ) * δ ∨
        x.1 = ((i.val : ℝ) + 1) * δ ∨
        x.2 = (j.val : ℝ) * δ)} := by
  intro x hx
  have hcorners := coordinateGrid_vertex_cell_corners δ hδ n i j hx
  refine ⟨hx.2, ?_⟩
  exact hcorners.1.elim Or.inl (fun h => Or.inr (Or.inl h))

/-- The three sides retained by opening the left side are grid edges. -/
theorem coordinateGrid_left_retained_edges (δ : ℝ) (n : ℕ) (i j : Fin n) :
    {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
      (x.1 = ((i.val : ℝ) + 1) * δ ∨
        x.2 = (j.val : ℝ) * δ ∨
        x.2 = ((j.val : ℝ) + 1) * δ)} ⊆ ⋃ e, coordinateGridEdge δ n e := by
  rintro x ⟨hx, hside | hside | hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.succ, j), ?_⟩
    change x.1 ∈ {((i.succ.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa [Nat.cast_add] using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.castSucc), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.castSucc.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.succ), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.succ.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩

/-- Every cell vertex lies in the retained sides for a left opening. -/
theorem coordinateGrid_left_retained_vertices (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n) :
    coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
        (x.1 = ((i.val : ℝ) + 1) * δ ∨
        x.2 = (j.val : ℝ) * δ ∨
        x.2 = ((j.val : ℝ) + 1) * δ)} := by
  intro x hx
  have hcorners := coordinateGrid_vertex_cell_corners δ hδ n i j hx
  refine ⟨hx.2, ?_⟩
  exact hcorners.2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

/-- The three sides retained by opening the right side are grid edges. -/
theorem coordinateGrid_right_retained_edges (δ : ℝ) (n : ℕ) (i j : Fin n) :
    {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
      (x.1 = (i.val : ℝ) * δ ∨
        x.2 = (j.val : ℝ) * δ ∨
        x.2 = ((j.val : ℝ) + 1) * δ)} ⊆ ⋃ e, coordinateGridEdge δ n e := by
  rintro x ⟨hx, hside | hside | hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inr (i.castSucc, j), ?_⟩
    change x.1 ∈ {((i.castSucc.val : ℝ) * δ)} ∧ x.2 ∈ gridInterval δ j.val
    exact ⟨by simpa [Nat.cast_add] using hside, hx.2⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.castSucc), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.castSucc.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩
  · refine mem_iUnion.mpr ⟨Sum.inl (i, j.succ), ?_⟩
    change x.1 ∈ gridInterval δ i.val ∧ x.2 ∈ {((j.succ.val : ℝ) * δ)}
    exact ⟨hx.1, by simpa [Nat.cast_add] using hside⟩

/-- Every cell vertex lies in the retained sides for a right opening. -/
theorem coordinateGrid_right_retained_vertices (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (i j : Fin n) :
    coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
        (x.1 = (i.val : ℝ) * δ ∨
        x.2 = (j.val : ℝ) * δ ∨
        x.2 = ((j.val : ℝ) + 1) * δ)} := by
  intro x hx
  have hcorners := coordinateGrid_vertex_cell_corners δ hδ n i j hx
  refine ⟨hx.2, ?_⟩
  exact hcorners.2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

end RigidityBubbles
