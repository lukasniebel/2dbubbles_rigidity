module

public import RigidityBubbles.Topology.PlanarGrid
public import RigidityBubbles.Topology.GridIncidence
public import RigidityBubbles.Topology.GridFacing
public import RigidityBubbles.Topology.GridOpenings

/-! # Coordinate-grid assembly

The concrete cover, edges, vertices, parametrisations and adjacency satisfy the
corresponding fields of `ClosedRectangularGrid`. The four possible openings
of a cell supply the three-side retractions in `coordinateClosedRectangularGrid`.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace RigidityBubbles

/-- Each coordinate cover piece is closed. -/
theorem coordinateGrid_piece_closed (δ : ℝ) (n : ℕ)
    (i : Option (Fin n × Fin n)) : IsClosed (coordinateGridPiece δ n i) := by
  cases i with
  | none =>
    exact (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
  | some i =>
    exact isClosed_Icc.prod isClosed_Icc

/-- The coordinate cells and the exterior cover the plane. -/
theorem coordinateGrid_cover (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    (⋃ i, coordinateGridPiece δ n i) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : x ∈ Ioo 0 ((n : ℝ) * δ) ×ˢ Ioo 0 ((n : ℝ) * δ)
  · have hx' : x ∈ Icc 0 ((n : ℝ) * δ) ×ˢ Icc 0 ((n : ℝ) * δ) :=
      ⟨⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩, ⟨le_of_lt hx.2.1, le_of_lt hx.2.2⟩⟩
    rw [← iUnion_coordinateGrid_cells hδ hn] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

/-- If the boundary of a cell consists of the retained sides and the free
edge, and both endpoints of that edge are retained, every other grid edge
meets the cell only in the retained set. -/
theorem coordinateGrid_other_edges_retained (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i : Fin n × Fin n) (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ))
    (hboundary : ∀ f, coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some i) ⊆
      T ∪ coordinateGridEdge δ n e)
    (hendpoints : {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
      (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} ⊆ T) :
    ∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some i) ⊆ T := by
  intro f hfe x hx
  rcases hboundary f hx with hxT | hxe
  · exact hxT
  · exact hendpoints (coordinateGrid_edges_meet δ hδ n e f hfe ⟨hx.1, hxe⟩)

/-- If the source is the lower neighbor whenever one exists, every other cell
meets the target only in the three sides retained by a bottom opening. -/
theorem coordinateGrid_bottom_other_cells (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ l : Fin n, l.val + 1 = j.val → src = some (i, l)) :
    ∀ q, q ≠ (i, j) → some q ≠ src →
      coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆
        {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
          (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
            x.2 = ((j.val : ℝ) + 1) * δ)} := by
  rintro ⟨k, l⟩ hne hsource x hx
  have hb := coordinateGrid_distinct_cells_meet_boundary δ hδ n (i, j) (k, l) hne hx
  refine ⟨hx.2, ?_⟩
  rcases hb.2 with hleft | hright | hbottom | htop
  · exact Or.inl hleft
  · exact Or.inr (Or.inl hright)
  · by_cases hlo : x.1 = (i.val : ℝ) * δ
    · exact Or.inl hlo
    · by_cases hhi : x.1 = ((i.val : ℝ) + 1) * δ
      · exact Or.inr (Or.inl hhi)
      · have h := coordinateGrid_bottom_incident hδ i j k l x hx.2 hx.1 hbottom hlo hhi
        rcases h.2 with hl | hl
        · exact (hne (Prod.ext h.1 hl)).elim
        · apply False.elim
          apply hsource
          rw [hsrc l hl, h.1]
  · exact Or.inr (Or.inr htop)

/-- The bottom-side opening, for a source on the lower side of the cell. -/
theorem coordinateGrid_open_bottom (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ l : Fin n, l.val + 1 = j.val → src = some (i, l)) :
    ∃ (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ)),
      coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) ∧
      T ⊆ coordinateGridPiece δ n (some (i, j)) ∧ T ⊆ (⋃ f, coordinateGridEdge δ n f) ∧
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T ∧
      (∀ q, q ≠ (i, j) → some q ≠ src →
        coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      (∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T := by
  let T : Set (ℝ × ℝ) := {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
    (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
      x.2 = ((j.val : ℝ) + 1) * δ)}
  let e : CoordinateGridEdgeIndex n := Sum.inl (i, j.castSucc)
  have he : coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) := by
    intro x hx
    have hy : x.2 = (j.val : ℝ) * δ := by simpa [e] using hx.2
    refine ⟨hx.1, ?_⟩
    rw [hy]
    change (j.val : ℝ) * δ ≤ (j.val : ℝ) * δ ∧
      (j.val : ℝ) * δ ≤ ((j.val : ℝ) + 1) * δ
    constructor <;> nlinarith
  have hT : T ⊆ coordinateGridPiece δ n (some (i, j)) := fun _ h => h.1
  have hv : coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T :=
    coordinateGrid_bottom_retained_vertices δ hδ n i j
  obtain ⟨r, hr, hrT, hrfix⟩ : ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T := by
    simpa only [T, coordinateGridPiece, gridInterval, add_mul, one_mul] using
      gridSquare_open_bottom ((i.val : ℝ) * δ) ((j.val : ℝ) * δ) δ hδ
  have hboundary : ∀ f, coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      T ∪ coordinateGridEdge δ n e := by
    intro f x hx
    have hb := coordinateGrid_edge_meet_cell_boundary δ hδ n i j f hx
    rcases hb.2 with hl | hr | hb | ht
    · exact Or.inl ⟨hx.2, Or.inl hl⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inl hr)⟩
    · right
      exact ⟨hx.2.1, by simpa [e] using hb⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inr ht)⟩
  have hend : {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
      (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} ⊆ T := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hv ⟨coordinateGridEdgeParam_zero_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 0).property⟩
    · exact hv ⟨coordinateGridEdgeParam_one_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 1).property⟩
  exact ⟨e, T, r, he, hT, coordinateGrid_bottom_retained_edges δ n i j,
    hr, hrT, hrfix, coordinateGrid_bottom_other_cells δ hδ n i j src hsrc,
    coordinateGrid_other_edges_retained δ hδ n (i, j) e T hboundary hend, hv⟩

/-- If the source is the upper neighbor whenever one exists, every other cell
meets the target only in the three sides retained by a top opening. -/
theorem coordinateGrid_top_other_cells (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ l : Fin n, j.val + 1 = l.val → src = some (i, l)) :
    ∀ q, q ≠ (i, j) → some q ≠ src →
      coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆
        {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
          (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
            x.2 = (j.val : ℝ) * δ)} := by
  rintro ⟨k, l⟩ hne hsource x hx
  have hb := coordinateGrid_distinct_cells_meet_boundary δ hδ n (i, j) (k, l) hne hx
  refine ⟨hx.2, ?_⟩
  rcases hb.2 with hleft | hright | htop | hbottom
  · exact Or.inl hleft
  · exact Or.inr (Or.inl hright)
  · exact Or.inr (Or.inr htop)
  · by_cases hlo : x.1 = (i.val : ℝ) * δ
    · exact Or.inl hlo
    · by_cases hhi : x.1 = ((i.val : ℝ) + 1) * δ
      · exact Or.inr (Or.inl hhi)
      · have h := coordinateGrid_top_incident hδ i j k l x hx.2 hx.1 hbottom hlo hhi
        rcases h.2 with hl | hl
        · exact (hne (Prod.ext h.1 hl)).elim
        · apply False.elim
          apply hsource
          rw [hsrc l hl, h.1]

/-- The top-side opening, for a source on the upper side of the cell. -/
theorem coordinateGrid_open_top (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ l : Fin n, j.val + 1 = l.val → src = some (i, l)) :
    ∃ (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ)),
      coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) ∧
      T ⊆ coordinateGridPiece δ n (some (i, j)) ∧ T ⊆ (⋃ f, coordinateGridEdge δ n f) ∧
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T ∧
      (∀ q, q ≠ (i, j) → some q ≠ src →
        coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      (∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T := by
  let T : Set (ℝ × ℝ) := {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
    (x.1 = (i.val : ℝ) * δ ∨ x.1 = ((i.val : ℝ) + 1) * δ ∨
      x.2 = (j.val : ℝ) * δ)}
  let e : CoordinateGridEdgeIndex n := Sum.inl (i, j.succ)
  have he : coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) := by
    intro x hx
    have hy : x.2 = ((j.val : ℝ) + 1) * δ := by simpa [e, Nat.cast_add] using hx.2
    refine ⟨hx.1, ?_⟩
    rw [hy]
    change (j.val : ℝ) * δ ≤ ((j.val : ℝ) + 1) * δ ∧
      ((j.val : ℝ) + 1) * δ ≤ ((j.val : ℝ) + 1) * δ
    constructor <;> nlinarith
  have hT : T ⊆ coordinateGridPiece δ n (some (i, j)) := fun _ h => h.1
  have hv : coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T :=
    coordinateGrid_top_retained_vertices δ hδ n i j
  obtain ⟨r, hr, hrT, hrfix⟩ : ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T := by
    simpa only [T, coordinateGridPiece, gridInterval, add_mul, one_mul] using
      gridSquare_open_top ((i.val : ℝ) * δ) ((j.val : ℝ) * δ) δ hδ
  have hboundary : ∀ f, coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      T ∪ coordinateGridEdge δ n e := by
    intro f x hx
    have hb := coordinateGrid_edge_meet_cell_boundary δ hδ n i j f hx
    rcases hb.2 with hl | hr | hb | ht
    · exact Or.inl ⟨hx.2, Or.inl hl⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inl hr)⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inr hb)⟩
    · right
      exact ⟨hx.2.1, by simpa [e, Nat.cast_add] using ht⟩
  have hend : {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
      (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} ⊆ T := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hv ⟨coordinateGridEdgeParam_zero_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 0).property⟩
    · exact hv ⟨coordinateGridEdgeParam_one_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 1).property⟩
  exact ⟨e, T, r, he, hT, coordinateGrid_top_retained_edges δ n i j,
    hr, hrT, hrfix, coordinateGrid_top_other_cells δ hδ n i j src hsrc,
    coordinateGrid_other_edges_retained δ hδ n (i, j) e T hboundary hend, hv⟩

/-- Nonparent cells intersect the cell only in the sides retained by a left opening. -/
theorem coordinateGrid_left_other_cells (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ k : Fin n, k.val + 1 = i.val → src = some (k, j)) :
    ∀ q, q ≠ (i, j) → some q ≠ src →
      coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆
        {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
          (x.1 = ((i.val : ℝ) + 1) * δ ∨ x.2 = (j.val : ℝ) * δ ∨
            x.2 = ((j.val : ℝ) + 1) * δ)} := by
  rintro ⟨k, l⟩ hne hsource x hx
  have hb := coordinateGrid_distinct_cells_meet_boundary δ hδ n (i, j) (k, l) hne hx
  refine ⟨hx.2, ?_⟩
  rcases hb.2 with hleft | hright | hbottom | htop
  · by_cases hlo : x.2 = (j.val : ℝ) * δ
    · exact Or.inr (Or.inl hlo)
    · by_cases hhi : x.2 = ((j.val : ℝ) + 1) * δ
      · exact Or.inr (Or.inr hhi)
      · have h := coordinateGrid_left_incident hδ i j k l x hx.2 hx.1 hleft hlo hhi
        rcases h.2 with hk | hk
        · exact (hne (Prod.ext hk h.1)).elim
        · apply False.elim
          apply hsource
          rw [hsrc k hk, h.1]
  · exact Or.inl hright
  · exact Or.inr (Or.inl hbottom)
  · exact Or.inr (Or.inr htop)

/-- Nonparent cells intersect the cell only in the sides retained by a right opening. -/
theorem coordinateGrid_right_other_cells (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ k : Fin n, i.val + 1 = k.val → src = some (k, j)) :
    ∀ q, q ≠ (i, j) → some q ≠ src →
      coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆
        {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
          (x.1 = (i.val : ℝ) * δ ∨ x.2 = (j.val : ℝ) * δ ∨
            x.2 = ((j.val : ℝ) + 1) * δ)} := by
  rintro ⟨k, l⟩ hne hsource x hx
  have hb := coordinateGrid_distinct_cells_meet_boundary δ hδ n (i, j) (k, l) hne hx
  refine ⟨hx.2, ?_⟩
  rcases hb.2 with hleft | hright | hbottom | htop
  · exact Or.inl hleft
  · by_cases hlo : x.2 = (j.val : ℝ) * δ
    · exact Or.inr (Or.inl hlo)
    · by_cases hhi : x.2 = ((j.val : ℝ) + 1) * δ
      · exact Or.inr (Or.inr hhi)
      · have h := coordinateGrid_right_incident hδ i j k l x hx.2 hx.1 hright hlo hhi
        rcases h.2 with hk | hk
        · exact (hne (Prod.ext hk h.1)).elim
        · apply False.elim
          apply hsource
          rw [hsrc k hk, h.1]
  · exact Or.inr (Or.inl hbottom)
  · exact Or.inr (Or.inr htop)

/-- The left-side opening, for a source on the left side of the cell. -/
theorem coordinateGrid_open_left (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ k : Fin n, k.val + 1 = i.val → src = some (k, j)) :
    ∃ (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ)),
      coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) ∧
      T ⊆ coordinateGridPiece δ n (some (i, j)) ∧ T ⊆ (⋃ f, coordinateGridEdge δ n f) ∧
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T ∧
      (∀ q, q ≠ (i, j) → some q ≠ src →
        coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      (∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T := by
  let T : Set (ℝ × ℝ) := {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
    (x.1 = ((i.val : ℝ) + 1) * δ ∨ x.2 = (j.val : ℝ) * δ ∨
      x.2 = ((j.val : ℝ) + 1) * δ)}
  let e : CoordinateGridEdgeIndex n := Sum.inr (i.castSucc, j)
  have he : coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) := by
    intro x hx
    have hx' : x.1 = (i.val : ℝ) * δ := by simpa [e, Nat.cast_add] using hx.1
    refine ⟨?_, hx.2⟩
    rw [hx']
    change (i.val : ℝ) * δ ≤ (i.val : ℝ) * δ ∧
      (i.val : ℝ) * δ ≤ ((i.val : ℝ) + 1) * δ
    constructor <;> nlinarith
  have hT : T ⊆ coordinateGridPiece δ n (some (i, j)) := fun _ h => h.1
  have hv : coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T :=
    coordinateGrid_left_retained_vertices δ hδ n i j
  obtain ⟨r, hr, hrT, hrfix⟩ : ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T := by
    simpa only [T, coordinateGridPiece, gridInterval, add_mul, one_mul] using
      gridSquare_open_left ((i.val : ℝ) * δ) ((j.val : ℝ) * δ) δ hδ
  have hboundary : ∀ f, coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      T ∪ coordinateGridEdge δ n e := by
    intro f x hx
    have hb := coordinateGrid_edge_meet_cell_boundary δ hδ n i j f hx
    rcases hb.2 with hl | hr | hb | ht
    · right
      exact ⟨by simpa [e] using hl, hx.2.2⟩
    · exact Or.inl ⟨hx.2, Or.inl hr⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inl hb)⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inr ht)⟩
  have hend : {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
      (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} ⊆ T := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hv ⟨coordinateGridEdgeParam_zero_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 0).property⟩
    · exact hv ⟨coordinateGridEdgeParam_one_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 1).property⟩
  exact ⟨e, T, r, he, hT, coordinateGrid_left_retained_edges δ n i j,
    hr, hrT, hrfix, coordinateGrid_left_other_cells δ hδ n i j src hsrc,
    coordinateGrid_other_edges_retained δ hδ n (i, j) e T hboundary hend, hv⟩

/-- The right-side opening, for a source on the right side of the cell. -/
theorem coordinateGrid_open_right (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i j : Fin n) (src : Option (Fin n × Fin n))
    (hsrc : ∀ k : Fin n, i.val + 1 = k.val → src = some (k, j)) :
    ∃ (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ)),
      coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) ∧
      T ⊆ coordinateGridPiece δ n (some (i, j)) ∧ T ⊆ (⋃ f, coordinateGridEdge δ n f) ∧
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T ∧
      (∀ q, q ≠ (i, j) → some q ≠ src →
        coordinateGridPiece δ n (some q) ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      (∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T) ∧
      coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T := by
  let T : Set (ℝ × ℝ) := {x | x ∈ coordinateGridPiece δ n (some (i, j)) ∧
    (x.1 = (i.val : ℝ) * δ ∨ x.2 = (j.val : ℝ) * δ ∨
      x.2 = ((j.val : ℝ) + 1) * δ)}
  let e : CoordinateGridEdgeIndex n := Sum.inr (i.succ, j)
  have he : coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some (i, j)) := by
    intro x hx
    have hx' : x.1 = ((i.val : ℝ) + 1) * δ := by simpa [e, Nat.cast_add] using hx.1
    refine ⟨?_, hx.2⟩
    rw [hx']
    change (i.val : ℝ) * δ ≤ ((i.val : ℝ) + 1) * δ ∧
      ((i.val : ℝ) + 1) * δ ≤ ((i.val : ℝ) + 1) * δ
    constructor <;> nlinarith
  have hT : T ⊆ coordinateGridPiece δ n (some (i, j)) := fun _ h => h.1
  have hv : coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some (i, j)) ⊆ T :=
    coordinateGrid_right_retained_vertices δ hδ n i j
  obtain ⟨r, hr, hrT, hrfix⟩ : ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (coordinateGridPiece δ n (some (i, j))) ∧
      MapsTo r (coordinateGridPiece δ n (some (i, j))) T ∧ EqOn r id T := by
    simpa only [T, coordinateGridPiece, gridInterval, add_mul, one_mul] using
      gridSquare_open_right ((i.val : ℝ) * δ) ((j.val : ℝ) * δ) δ hδ
  have hboundary : ∀ f, coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some (i, j)) ⊆
      T ∪ coordinateGridEdge δ n e := by
    intro f x hx
    have hb := coordinateGrid_edge_meet_cell_boundary δ hδ n i j f hx
    rcases hb.2 with hl | hr | hb | ht
    · exact Or.inl ⟨hx.2, Or.inl hl⟩
    · right
      exact ⟨by simpa [e, Nat.cast_add] using hr, hx.2.2⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inl hb)⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inr ht)⟩
  have hend : {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
      (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} ⊆ T := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hv ⟨coordinateGridEdgeParam_zero_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 0).property⟩
    · exact hv ⟨coordinateGridEdgeParam_one_mem_vertices δ hδ n e,
        he (coordinateGridEdgeParam δ hδ n e 1).property⟩
  exact ⟨e, T, r, he, hT, coordinateGrid_right_retained_edges δ n i j,
    hr, hrT, hrfix, coordinateGrid_right_other_cells δ hδ n i j src hsrc,
    coordinateGrid_other_edges_retained δ hδ n (i, j) e T hboundary hend, hv⟩

/-- Assemble the coordinate grid once the concrete three-side opening lemma
has been established. The opening hypothesis is displayed explicitly. -/
def coordinateClosedRectangularGridOfOpening (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n)
    (opening : ∀ src i, coordinateGridAdj n src (some i) →
      ∃ (e : CoordinateGridEdgeIndex n) (T : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → (ℝ × ℝ)),
        coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some i) ∧
        T ⊆ coordinateGridPiece δ n (some i) ∧ T ⊆ (⋃ f, coordinateGridEdge δ n f) ∧
        ContinuousOn r (coordinateGridPiece δ n (some i)) ∧
        MapsTo r (coordinateGridPiece δ n (some i)) T ∧ EqOn r id T ∧
        (∀ j, j ≠ i → some j ≠ src →
          coordinateGridPiece δ n (some j) ∩ coordinateGridPiece δ n (some i) ⊆ T) ∧
        (∀ f, f ≠ e → coordinateGridEdge δ n f ∩ coordinateGridPiece δ n (some i) ⊆ T) ∧
        coordinateGridVertices δ n ∩ coordinateGridPiece δ n (some i) ⊆ T) :
    ClosedRectangularGrid (ℝ × ℝ) (Fin n × Fin n) (CoordinateGridEdgeIndex n) where
  piece := coordinateGridPiece δ n
  edge := coordinateGridEdge δ n
  vertices := coordinateGridVertices δ n
  closed_piece := coordinateGrid_piece_closed δ n
  closed_edge := isClosed_coordinateGridEdge δ n
  finite_vertices := finite_coordinateGridVertices δ n
  cover := coordinateGrid_cover δ hδ n hn
  param := coordinateGridEdgeParam δ hδ n
  endpoint_zero := coordinateGridEdgeParam_zero_mem_vertices δ hδ n
  endpoint_one := coordinateGridEdgeParam_one_mem_vertices δ hδ n
  edges_meet := coordinateGrid_edges_meet δ hδ n
  edge_vertices := coordinateGrid_vertices_edge δ hδ n
  cell_edge_meet := coordinateGrid_cell_edge_meet δ hδ n
  adj := coordinateGridAdj n
  pieces_at_point := coordinateGrid_pieces_at_point hδ
  opening := opening


/-- The finite square grid with its exterior piece and side-opening retractions. -/
def coordinateClosedRectangularGrid (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    ClosedRectangularGrid (ℝ × ℝ) (Fin n × Fin n) (CoordinateGridEdgeIndex n) :=
  coordinateClosedRectangularGridOfOpening δ hδ n hn (by
    intro src ij hadj
    rcases ij with ⟨i, j⟩
    cases src with
    | none =>
      change gridBoundaryCell i j at hadj
      rcases hadj with h | h | h | h
      · apply coordinateGrid_open_left δ hδ n i j none
        intro k hk
        omega
      · apply coordinateGrid_open_right δ hδ n i j none
        intro k hk
        have hk' := k.isLt
        omega
      · apply coordinateGrid_open_bottom δ hδ n i j none
        intro l hl
        omega
      · apply coordinateGrid_open_top δ hδ n i j none
        intro l hl
        have hl' := l.isLt
        omega
    | some q =>
      rcases q with ⟨k, l⟩
      change (k = i ∧ gridConsecutive l j) ∨ (l = j ∧ gridConsecutive k i) at hadj
      rcases hadj with ⟨hki, h⟩ | ⟨hlj, h⟩
      · subst k
        rcases h with h | h
        · apply coordinateGrid_open_bottom δ hδ n i j (some (i, l))
          intro t ht
          have : t = l := Fin.ext (by omega)
          subst t
          rfl
        · apply coordinateGrid_open_top δ hδ n i j (some (i, l))
          intro t ht
          have : t = l := Fin.ext (by omega)
          subst t
          rfl
      · subst l
        rcases h with h | h
        · apply coordinateGrid_open_left δ hδ n i j (some (k, j))
          intro t ht
          have : t = k := Fin.ext (by omega)
          subst t
          rfl
        · apply coordinateGrid_open_right δ hδ n i j (some (k, j))
          intro t ht
          have : t = k := Fin.ext (by omega)
          subst t
          rfl)

#print axioms coordinateClosedRectangularGrid

end RigidityBubbles
