module

public import RigidityBubbles.Topology.PlanarGridCoordinates
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Edges and vertices of the coordinate grid -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- Horizontal edges followed by vertical edges. -/
abbrev CoordinateGridEdgeIndex (n : ℕ) :=
  (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

/-- Closed horizontal and vertical unit-mesh edges. -/
def coordinateGridEdge (δ : ℝ) (n : ℕ) : CoordinateGridEdgeIndex n → Set (ℝ × ℝ)
  | .inl (i, j) => gridInterval δ i ×ˢ {((j.val : ℝ) * δ)}
  | .inr (i, j) => {((i.val : ℝ) * δ)} ×ˢ gridInterval δ j

/-- All grid vertices, including those on the boundary. -/
def coordinateGridVertices (δ : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  range (fun i : Fin (n + 1) × Fin (n + 1) =>
    ((i.1.val : ℝ) * δ, (i.2.val : ℝ) * δ))

/-- All coordinate-grid edges are closed. -/
theorem isClosed_coordinateGridEdge (δ : ℝ) (n : ℕ) (e : CoordinateGridEdgeIndex n) :
    IsClosed (coordinateGridEdge δ n e) := by
  cases e with
  | inl e => exact isClosed_Icc.prod isClosed_singleton
  | inr e => exact isClosed_singleton.prod isClosed_Icc

/-- The coordinate grid has finitely many vertices. -/
theorem finite_coordinateGridVertices (δ : ℝ) (n : ℕ) :
    (coordinateGridVertices δ n).Finite := by
  exact Set.finite_range _


/-- Each edge is homeomorphic to the unit interval when the mesh is positive. -/
def coordinateGridEdgeParam (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (e : CoordinateGridEdgeIndex n) : unitInterval ≃ₜ coordinateGridEdge δ n e := by
  cases e with
  | inl e =>
    rcases e with ⟨i, j⟩
    let c : ℝ := (j.val : ℝ) * δ
    letI : Unique ({c} : Set ℝ) := {
      default := ⟨c, by simp⟩
      uniq := fun x => by
        apply Subtype.ext
        exact Set.mem_singleton_iff.mp x.property
    }
    have hlt : (i.val : ℝ) * δ < ((i.val : ℝ) + 1) * δ := by nlinarith
    exact (iccHomeoI _ _ hlt).symm.trans
      ((Homeomorph.prodUnique (gridInterval δ i) ({c} : Set ℝ)).symm.trans
        (Homeomorph.Set.prod (gridInterval δ i) {c}).symm)
  | inr e =>
    rcases e with ⟨i, j⟩
    let c : ℝ := (i.val : ℝ) * δ
    letI : Unique ({c} : Set ℝ) := {
      default := ⟨c, by simp⟩
      uniq := fun x => by
        apply Subtype.ext
        exact Set.mem_singleton_iff.mp x.property
    }
    have hlt : (j.val : ℝ) * δ < ((j.val : ℝ) + 1) * δ := by nlinarith
    exact (iccHomeoI _ _ hlt).symm.trans
      ((Homeomorph.uniqueProd ({c} : Set ℝ) (gridInterval δ j)).symm.trans
        (Homeomorph.Set.prod {c} (gridInterval δ j)).symm)


/-- A mesh point lying in a grid interval is one of its two endpoints. -/
theorem gridInterval_gridpoint {δ : ℝ} (hδ : 0 < δ) (i k : ℕ)
    (h : (k : ℝ) * δ ∈ gridInterval δ i) : k = i ∨ k = i + 1 := by
  have hlo : (i : ℝ) ≤ (k : ℝ) := (mul_le_mul_iff_left₀ hδ).mp h.1
  have hhi : (k : ℝ) ≤ (i : ℝ) + 1 := (mul_le_mul_iff_left₀ hδ).mp h.2
  have hlo' : i ≤ k := by exact_mod_cast hlo
  have hhi' : k ≤ i + 1 := by exact_mod_cast hhi
  omega


/-- The initial endpoint of a horizontal edge. -/
theorem coordinateGridEdgeParam_horizontal_zero (δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (i : Fin n) (j : Fin (n + 1)) :
    (coordinateGridEdgeParam δ hδ n (.inl (i, j)) 0 : ℝ × ℝ) =
      ((i.val : ℝ) * δ, (j.val : ℝ) * δ) := by
  change (((iccHomeoI ((i.val : ℝ) * δ) (((i.val : ℝ) + 1) * δ)
    (by nlinarith)).symm 0 : ℝ), (j.val : ℝ) * δ) = _
  simp [iccHomeoI_symm_apply_coe]

/-- The terminal endpoint of a horizontal edge. -/
theorem coordinateGridEdgeParam_horizontal_one (δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (i : Fin n) (j : Fin (n + 1)) :
    (coordinateGridEdgeParam δ hδ n (.inl (i, j)) 1 : ℝ × ℝ) =
      (((i.val : ℝ) + 1) * δ, (j.val : ℝ) * δ) := by
  change (((iccHomeoI ((i.val : ℝ) * δ) (((i.val : ℝ) + 1) * δ)
    (by nlinarith)).symm 1 : ℝ), (j.val : ℝ) * δ) = _
  simp [iccHomeoI_symm_apply_coe]

/-- The initial endpoint of a vertical edge. -/
theorem coordinateGridEdgeParam_vertical_zero (δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) :
    (coordinateGridEdgeParam δ hδ n (.inr (i, j)) 0 : ℝ × ℝ) =
      ((i.val : ℝ) * δ, (j.val : ℝ) * δ) := by
  change ((i.val : ℝ) * δ, ((iccHomeoI ((j.val : ℝ) * δ) (((j.val : ℝ) + 1) * δ)
    (by nlinarith)).symm 0 : ℝ)) = _
  simp [iccHomeoI_symm_apply_coe]

/-- The terminal endpoint of a vertical edge. -/
theorem coordinateGridEdgeParam_vertical_one (δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) :
    (coordinateGridEdgeParam δ hδ n (.inr (i, j)) 1 : ℝ × ℝ) =
      ((i.val : ℝ) * δ, ((j.val : ℝ) + 1) * δ) := by
  change ((i.val : ℝ) * δ, ((iccHomeoI ((j.val : ℝ) * δ) (((j.val : ℝ) + 1) * δ)
    (by nlinarith)).symm 1 : ℝ)) = _
  simp [iccHomeoI_symm_apply_coe]

/-- The initial endpoint of every parametrized edge is a grid vertex. -/
theorem coordinateGridEdgeParam_zero_mem_vertices (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (e : CoordinateGridEdgeIndex n) :
    (coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ) ∈ coordinateGridVertices δ n := by
  cases e with
  | inl e =>
    rcases e with ⟨i, j⟩
    rw [coordinateGridEdgeParam_horizontal_zero]
    exact ⟨(i.castSucc, j), rfl⟩
  | inr e =>
    rcases e with ⟨i, j⟩
    rw [coordinateGridEdgeParam_vertical_zero]
    exact ⟨(i, j.castSucc), rfl⟩

/-- The terminal endpoint of every parametrized edge is a grid vertex. -/
theorem coordinateGridEdgeParam_one_mem_vertices (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (e : CoordinateGridEdgeIndex n) :
    (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ) ∈ coordinateGridVertices δ n := by
  cases e with
  | inl e =>
    rcases e with ⟨i, j⟩
    rw [coordinateGridEdgeParam_horizontal_one]
    refine ⟨(i.succ, j), ?_⟩
    simp
  | inr e =>
    rcases e with ⟨i, j⟩
    rw [coordinateGridEdgeParam_vertical_one]
    refine ⟨(i, j.succ), ?_⟩
    simp

/-- A grid vertex on an edge is one of its endpoints. -/
theorem coordinateGrid_vertices_edge (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (e : CoordinateGridEdgeIndex n) :
    coordinateGridVertices δ n ∩ coordinateGridEdge δ n e ⊆
      {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
       (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} := by
  rintro x ⟨⟨⟨k, l⟩, rfl⟩, he⟩
  cases e with
  | inl e =>
    rcases e with ⟨i, j⟩
    change (k.val : ℝ) * δ ∈ gridInterval δ i ∧
      (l.val : ℝ) * δ ∈ {((j.val : ℝ) * δ)} at he
    have hfixed : (l.val : ℝ) * δ = (j.val : ℝ) * δ := by simpa using he.2
    rcases gridInterval_gridpoint hδ i.val k.val he.1 with hk | hk
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rw [coordinateGridEdgeParam_horizontal_zero]
      apply Prod.ext <;> simp [hk, hfixed]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [coordinateGridEdgeParam_horizontal_one]
      apply Prod.ext <;> simp [hk, hfixed, Nat.cast_add]
  | inr e =>
    rcases e with ⟨i, j⟩
    change (k.val : ℝ) * δ ∈ {((i.val : ℝ) * δ)} ∧
      (l.val : ℝ) * δ ∈ gridInterval δ j at he
    have hfixed : (k.val : ℝ) * δ = (i.val : ℝ) * δ := by simpa using he.1
    rcases gridInterval_gridpoint hδ j.val l.val he.2 with hl | hl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rw [coordinateGridEdgeParam_vertical_zero]
      apply Prod.ext <;> simp [hl, hfixed]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [coordinateGridEdgeParam_vertical_one]
      apply Prod.ext <;> simp [hl, hfixed, Nat.cast_add]


/-- Distinct grid intervals intersect only at endpoints of the first interval. -/
theorem gridInterval_intersection_endpoint {δ x : ℝ} (hδ : 0 < δ) {i j : ℕ}
    (hij : i ≠ j) (hi : x ∈ gridInterval δ i) (hj : x ∈ gridInterval δ j) :
    x = (i : ℝ) * δ ∨ x = ((i : ℝ) + 1) * δ := by
  rcases gridInterval_eq_or_consecutive hδ hi hj with h | h
  · exact (hij h).elim
  · rcases h with h | h
    · right
      have hcast : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast h.symm
      change (j : ℝ) * δ ≤ x ∧ x ≤ ((j : ℝ) + 1) * δ at hj
      change (i : ℝ) * δ ≤ x ∧ x ≤ ((i : ℝ) + 1) * δ at hi
      rw [hcast] at hj
      exact le_antisymm hi.2 hj.1
    · left
      have hcast : (i : ℝ) = (j : ℝ) + 1 := by exact_mod_cast h.symm
      change (j : ℝ) * δ ≤ x ∧ x ≤ ((j : ℝ) + 1) * δ at hj
      change (i : ℝ) * δ ≤ x ∧ x ≤ ((i : ℝ) + 1) * δ at hi
      rw [hcast] at hi ⊢
      exact le_antisymm hj.2 hi.1


/-- An edge is contained in a square, or intersects it only at its endpoints. -/
theorem coordinateGrid_cell_edge_meet (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (i : Fin n × Fin n) (e : CoordinateGridEdgeIndex n) :
    coordinateGridEdge δ n e ⊆ coordinateGridPiece δ n (some i) ∨
    coordinateGridPiece δ n (some i) ∩ coordinateGridEdge δ n e ⊆
      {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
       (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} := by
  rcases i with ⟨i, j⟩
  cases e with
  | inl e =>
    rcases e with ⟨k, l⟩
    by_cases hik : i.val = k.val
    · by_cases hfixed : (l.val : ℝ) * δ ∈ gridInterval δ j
      · left
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        change x ∈ gridInterval δ i ∧ y ∈ gridInterval δ j
        have hxy : y = (l.val : ℝ) * δ := by simpa using hy
        subst y
        exact ⟨by simpa [hik] using hx, hfixed⟩
      · right
        rintro ⟨x, y⟩ ⟨⟨hxi, hyj⟩, ⟨hxk, hyl⟩⟩
        have hxy : y = (l.val : ℝ) * δ := by simpa using hyl
        exact (hfixed (hxy ▸ hyj)).elim
    · right
      rintro ⟨x, y⟩ ⟨⟨hxi, hyj⟩, ⟨hxk, hyl⟩⟩
      have hy : y = (l.val : ℝ) * δ := by simpa using hyl
      rcases gridInterval_intersection_endpoint hδ (Ne.symm hik) hxk hxi with hx | hx
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_horizontal_zero]
        exact Prod.ext hx hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_horizontal_one]
        exact Prod.ext hx hy
  | inr e =>
    rcases e with ⟨k, l⟩
    by_cases hjl : j.val = l.val
    · by_cases hfixed : (k.val : ℝ) * δ ∈ gridInterval δ i
      · left
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        change x ∈ gridInterval δ i ∧ y ∈ gridInterval δ j
        have hxy : x = (k.val : ℝ) * δ := by simpa using hx
        subst x
        exact ⟨hfixed, by simpa [hjl] using hy⟩
      · right
        rintro ⟨x, y⟩ ⟨⟨hxi, hyj⟩, ⟨hxk, hyl⟩⟩
        have hxy : x = (k.val : ℝ) * δ := by simpa using hxk
        exact (hfixed (hxy ▸ hxi)).elim
    · right
      rintro ⟨x, y⟩ ⟨⟨hxi, hyj⟩, ⟨hxk, hyl⟩⟩
      have hx : x = (k.val : ℝ) * δ := by simpa using hxk
      rcases gridInterval_intersection_endpoint hδ (Ne.symm hjl) hyl hyj with hy | hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_vertical_zero]
        exact Prod.ext hx hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_vertical_one]
        exact Prod.ext hx hy


/-- Distinct coordinate edges meet only at endpoints of the second edge. -/
theorem coordinateGrid_edges_meet (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (e f : CoordinateGridEdgeIndex n) (hne : f ≠ e) :
    coordinateGridEdge δ n f ∩ coordinateGridEdge δ n e ⊆
      {(coordinateGridEdgeParam δ hδ n e 0 : ℝ × ℝ),
       (coordinateGridEdgeParam δ hδ n e 1 : ℝ × ℝ)} := by
  rintro ⟨x, y⟩ ⟨hf, he⟩
  cases e with
  | inl e =>
    rcases e with ⟨i, j⟩
    change x ∈ gridInterval δ i ∧ y ∈ {((j.val : ℝ) * δ)} at he
    have hy : y = (j.val : ℝ) * δ := by simpa using he.2
    cases f with
    | inl f =>
      rcases f with ⟨k, l⟩
      change x ∈ gridInterval δ k ∧ y ∈ {((l.val : ℝ) * δ)} at hf
      have hrow : j = l := by
        apply Fin.ext
        have h : (j.val : ℝ) * δ = (l.val : ℝ) * δ :=
          hy.symm.trans (Set.mem_singleton_iff.mp hf.2)
        exact_mod_cast (mul_right_cancel₀ (ne_of_gt hδ) h)
      have hik : i.val ≠ k.val := by
        intro h
        have : i = k := Fin.ext h
        subst k
        subst l
        exact hne rfl
      rcases gridInterval_intersection_endpoint hδ hik he.1 hf.1 with hx | hx
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_horizontal_zero]
        exact Prod.ext hx hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_horizontal_one]
        exact Prod.ext hx hy
    | inr f =>
      rcases f with ⟨k, l⟩
      change x ∈ {((k.val : ℝ) * δ)} ∧ y ∈ gridInterval δ l at hf
      have hx : x = (k.val : ℝ) * δ := by simpa using hf.1
      have hp : (k.val : ℝ) * δ ∈ gridInterval δ i := hx ▸ he.1
      rcases gridInterval_gridpoint hδ i.val k.val hp with hk | hk
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_horizontal_zero]
        apply Prod.ext <;> simp [hx, hy, hk]
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_horizontal_one]
        apply Prod.ext <;> simp [hx, hy, hk, Nat.cast_add]
  | inr e =>
    rcases e with ⟨i, j⟩
    change x ∈ {((i.val : ℝ) * δ)} ∧ y ∈ gridInterval δ j at he
    have hx : x = (i.val : ℝ) * δ := by simpa using he.1
    cases f with
    | inl f =>
      rcases f with ⟨k, l⟩
      change x ∈ gridInterval δ k ∧ y ∈ {((l.val : ℝ) * δ)} at hf
      have hy : y = (l.val : ℝ) * δ := by simpa using hf.2
      have hp : (l.val : ℝ) * δ ∈ gridInterval δ j := hy ▸ he.2
      rcases gridInterval_gridpoint hδ j.val l.val hp with hl | hl
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_vertical_zero]
        apply Prod.ext <;> simp [hx, hy, hl]
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_vertical_one]
        apply Prod.ext <;> simp [hx, hy, hl, Nat.cast_add]
    | inr f =>
      rcases f with ⟨k, l⟩
      change x ∈ {((k.val : ℝ) * δ)} ∧ y ∈ gridInterval δ l at hf
      have hcol : i = k := by
        apply Fin.ext
        have h : (i.val : ℝ) * δ = (k.val : ℝ) * δ :=
          hx.symm.trans (Set.mem_singleton_iff.mp hf.1)
        exact_mod_cast (mul_right_cancel₀ (ne_of_gt hδ) h)
      have hjl : j.val ≠ l.val := by
        intro h
        have : j = l := Fin.ext h
        subst l
        subst k
        exact hne rfl
      rcases gridInterval_intersection_endpoint hδ hjl he.2 hf.2 with hy | hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        left
        rw [coordinateGridEdgeParam_vertical_zero]
        exact Prod.ext hx hy
      · simp only [mem_insert_iff, mem_singleton_iff]
        right
        rw [coordinateGridEdgeParam_vertical_one]
        exact Prod.ext hx hy

end RigidityBubbles
