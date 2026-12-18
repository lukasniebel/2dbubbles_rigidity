module

public import RigidityBubbles.Topology.GridEdges

/-! # Cells meeting the open sides of a coordinate square -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- An interior point of a grid interval belongs to no other grid interval. -/
theorem gridInterval_interior_unique {δ x : ℝ} (hδ : 0 < δ) {i k : ℕ}
    (hi : x ∈ gridInterval δ i) (hk : x ∈ gridInterval δ k)
    (hlo : x ≠ (i : ℝ) * δ) (hhi : x ≠ ((i : ℝ) + 1) * δ) : i = k := by
  by_contra hne
  rcases gridInterval_intersection_endpoint hδ hne hi hk with h | h
  · exact hlo h
  · exact hhi h

/-- Only an interval itself or its predecessor contains its lower endpoint. -/
theorem gridInterval_lower_incident {δ : ℝ} (hδ : 0 < δ) (i k : ℕ)
    (h : (i : ℝ) * δ ∈ gridInterval δ k) : k = i ∨ k + 1 = i := by
  rcases gridInterval_gridpoint hδ k i h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Only an interval itself or its successor contains its upper endpoint. -/
theorem gridInterval_upper_incident {δ : ℝ} (hδ : 0 < δ) (i k : ℕ)
    (h : ((i : ℝ) + 1) * δ ∈ gridInterval δ k) : k = i ∨ i + 1 = k := by
  have h' : ((i + 1 : ℕ) : ℝ) * δ ∈ gridInterval δ k := by simpa using h
  rcases gridInterval_gridpoint hδ k (i + 1) h' with h | h
  · exact Or.inr h
  · left
    omega

/-- A cell meeting an open bottom side is the cell itself or the cell immediately below. -/
theorem coordinateGrid_bottom_incident {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (i j k l : Fin n) (x : ℝ × ℝ)
    (hi : x ∈ coordinateGridPiece δ n (some (i, j)))
    (hk : x ∈ coordinateGridPiece δ n (some (k, l)))
    (hy : x.2 = (j.val : ℝ) * δ)
    (hlo : x.1 ≠ (i.val : ℝ) * δ) (hhi : x.1 ≠ ((i.val : ℝ) + 1) * δ) :
    k = i ∧ (l = j ∨ l.val + 1 = j.val) := by
  constructor
  · apply Fin.ext
    exact (gridInterval_interior_unique hδ hi.1 hk.1 hlo hhi).symm
  · have h : (j.val : ℝ) * δ ∈ gridInterval δ l := hy ▸ hk.2
    rcases gridInterval_lower_incident hδ j.val l.val h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h

/-- A cell meeting an open top side is the cell itself or the cell immediately above. -/
theorem coordinateGrid_top_incident {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (i j k l : Fin n) (x : ℝ × ℝ)
    (hi : x ∈ coordinateGridPiece δ n (some (i, j)))
    (hk : x ∈ coordinateGridPiece δ n (some (k, l)))
    (hy : x.2 = ((j.val : ℝ) + 1) * δ)
    (hlo : x.1 ≠ (i.val : ℝ) * δ) (hhi : x.1 ≠ ((i.val : ℝ) + 1) * δ) :
    k = i ∧ (l = j ∨ j.val + 1 = l.val) := by
  constructor
  · apply Fin.ext
    exact (gridInterval_interior_unique hδ hi.1 hk.1 hlo hhi).symm
  · have h : ((j.val : ℝ) + 1) * δ ∈ gridInterval δ l := hy ▸ hk.2
    rcases gridInterval_upper_incident hδ j.val l.val h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h

/-- A cell meeting an open left side is the cell itself or the cell immediately left. -/
theorem coordinateGrid_left_incident {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (i j k l : Fin n) (x : ℝ × ℝ)
    (hi : x ∈ coordinateGridPiece δ n (some (i, j)))
    (hk : x ∈ coordinateGridPiece δ n (some (k, l)))
    (hx : x.1 = (i.val : ℝ) * δ)
    (hlo : x.2 ≠ (j.val : ℝ) * δ) (hhi : x.2 ≠ ((j.val : ℝ) + 1) * δ) :
    l = j ∧ (k = i ∨ k.val + 1 = i.val) := by
  constructor
  · apply Fin.ext
    exact (gridInterval_interior_unique hδ hi.2 hk.2 hlo hhi).symm
  · have h : (i.val : ℝ) * δ ∈ gridInterval δ k := hx ▸ hk.1
    rcases gridInterval_lower_incident hδ i.val k.val h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h

/-- A cell meeting an open right side is the cell itself or the cell immediately right. -/
theorem coordinateGrid_right_incident {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (i j k l : Fin n) (x : ℝ × ℝ)
    (hi : x ∈ coordinateGridPiece δ n (some (i, j)))
    (hk : x ∈ coordinateGridPiece δ n (some (k, l)))
    (hx : x.1 = ((i.val : ℝ) + 1) * δ)
    (hlo : x.2 ≠ (j.val : ℝ) * δ) (hhi : x.2 ≠ ((j.val : ℝ) + 1) * δ) :
    l = j ∧ (k = i ∨ i.val + 1 = k.val) := by
  constructor
  · apply Fin.ext
    exact (gridInterval_interior_unique hδ hi.2 hk.2 hlo hhi).symm
  · have h : ((i.val : ℝ) + 1) * δ ∈ gridInterval δ k := hx ▸ hk.1
    rcases gridInterval_upper_incident hδ i.val k.val h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h

end RigidityBubbles
