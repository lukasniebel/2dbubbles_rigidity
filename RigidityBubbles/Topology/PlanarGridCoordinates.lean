module

public import RigidityBubbles.Topology.PlanarGrid
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Covering and adjacency of the coordinate grid -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- One closed coordinate interval of mesh `δ`. -/
def gridInterval (δ : ℝ) (i : ℕ) : Set ℝ := Icc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)

/-- The closed rectangle outside piece and the closed squares inside it. -/
def coordinateGridPiece (δ : ℝ) (n : ℕ) : Option (Fin n × Fin n) → Set (ℝ × ℝ)
  | none => (Ioo 0 ((n : ℝ) * δ) ×ˢ Ioo 0 ((n : ℝ) * δ))ᶜ
  | some (i, j) => gridInterval δ i ×ˢ gridInterval δ j

/-- Two interval indices are consecutive when either is the successor of the other. -/
def gridConsecutive (i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i

/-- A square has a side on the boundary of the large rectangle. -/
def gridBoundaryCell {n : ℕ} (i j : Fin n) : Prop :=
  i.val = 0 ∨ i.val + 1 = n ∨ j.val = 0 ∨ j.val + 1 = n

/-- Two pieces are adjacent across a full side, allowing the rectangle exterior. -/
def coordinateGridAdj (n : ℕ) : Option (Fin n × Fin n) → Option (Fin n × Fin n) → Prop
  | none, none => False
  | none, some (i, j) => gridBoundaryCell i j
  | some (i, j), none => gridBoundaryCell i j
  | some (i, j), some (k, l) =>
      (i = k ∧ gridConsecutive j l) ∨ (j = l ∧ gridConsecutive i k)

/-- Closed grid intervals sharing a point have equal or consecutive indices. -/
theorem gridInterval_eq_or_consecutive {δ x : ℝ} (hδ : 0 < δ) {i j : ℕ}
    (hi : x ∈ gridInterval δ i) (hj : x ∈ gridInterval δ j) :
    i = j ∨ gridConsecutive i j := by
  have hij : (i : ℝ) ≤ (j : ℝ) + 1 := (mul_le_mul_iff_left₀ hδ).mp (hi.1.trans hj.2)
  have hji : (j : ℝ) ≤ (i : ℝ) + 1 := (mul_le_mul_iff_left₀ hδ).mp (hj.1.trans hi.2)
  have hij' : i ≤ j + 1 := by exact_mod_cast hij
  have hji' : j ≤ i + 1 := by exact_mod_cast hji
  unfold gridConsecutive
  omega

/-- If a point in a coordinate interval is an endpoint of the full span, the interval
is the first or last one. -/
theorem gridInterval_at_boundary {δ x : ℝ} (hδ : 0 < δ) {n : ℕ} (i : Fin n)
    (hi : x ∈ gridInterval δ i) (hx : x ∉ Ioo 0 ((n : ℝ) * δ)) :
    i.val = 0 ∨ i.val + 1 = n := by
  by_cases h0 : 0 < x
  · right
    have hn : (n : ℝ) * δ ≤ x := le_of_not_gt fun h => hx ⟨h0, h⟩
    have hni : (n : ℝ) ≤ (i.val : ℝ) + 1 := (mul_le_mul_iff_left₀ hδ).mp (hn.trans hi.2)
    have hni' : n ≤ i.val + 1 := by exact_mod_cast hni
    have hib := i.isLt
    omega
  · left
    have h0' : (i.val : ℝ) * δ ≤ 0 := hi.1.trans (le_of_not_gt h0)
    have hzero : (i.val : ℝ) ≤ 0 := by
      apply (mul_le_mul_iff_left₀ hδ).mp
      simpa using h0'
    exact Nat.le_zero.mp (by exact_mod_cast hzero)

/-- The closed grid intervals cover the full span. -/
theorem iUnion_gridInterval {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, gridInterval δ i) = Icc 0 ((n : ℝ) * δ) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h0 : 0 ≤ (i.val : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact ⟨h0.trans hi.1, hi.2.trans ((mul_le_mul_iff_left₀ hδ).mpr hin)⟩
  · intro x hx
    by_cases hlt : x < (n : ℝ) * δ
    · let z := x / δ
      have hz : 0 ≤ z := div_nonneg hx.1 hδ.le
      have hzn : z < (n : ℝ) := (div_lt_iff₀ hδ).mpr hlt
      have hin : ⌊z⌋₊ < n := by
        exact_mod_cast (Nat.floor_le hz).trans_lt hzn
      let i : Fin n := ⟨⌊z⌋₊, hin⟩
      refine mem_iUnion.mpr ⟨i, ?_, ?_⟩
      · exact (le_div_iff₀ hδ).mp (Nat.floor_le hz)
      · exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one z)).le
    · have hx' : x = (n : ℝ) * δ := le_antisymm hx.2 (le_of_not_gt hlt)
      let i : Fin n := ⟨n - 1, by omega⟩
      have hi : (i.val : ℝ) + 1 = n := by exact_mod_cast (show (n - 1) + 1 = n by omega)
      refine mem_iUnion.mpr ⟨i, ?_, ?_⟩
      · exact (mul_le_mul_iff_left₀ hδ).mpr (by linarith) |>.trans (le_of_eq hx'.symm)
      · exact le_of_eq (hx'.trans (congrArg (fun a : ℝ => a * δ) hi).symm)

/-- The closed squares fill the entire closed rectangle. -/
theorem iUnion_coordinateGrid_cells {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n × Fin n, coordinateGridPiece δ n (some i)) =
      Icc 0 ((n : ℝ) * δ) ×ˢ Icc 0 ((n : ℝ) * δ) := by
  simp_rw [← iUnion_gridInterval hδ hn]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i, j⟩, hij⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨i, hij.1⟩, mem_iUnion.mpr ⟨j, hij.2⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩

/-- At a fixed point the incident grid pieces are linked across sides. If two squares meet
there only at a corner, the quarter-turn through a third incident square gives the chain. -/
theorem coordinateGrid_pieces_at_point {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (x : ℝ × ℝ) (a b : Option (Fin n × Fin n))
    (ha : x ∈ coordinateGridPiece δ n a) (hb : x ∈ coordinateGridPiece δ n b) :
    Relation.ReflTransGen (fun c d => coordinateGridAdj n c d ∧
      x ∈ coordinateGridPiece δ n c ∧ x ∈ coordinateGridPiece δ n d) a b := by
  have hboundary (i j : Fin n) (hi : x.1 ∈ gridInterval δ i) (hj : x.2 ∈ gridInterval δ j)
      (ho : x ∈ coordinateGridPiece δ n none) : gridBoundaryCell i j := by
    change ¬ (x.1 ∈ Ioo 0 ((n : ℝ) * δ) ∧ x.2 ∈ Ioo 0 ((n : ℝ) * δ)) at ho
    by_cases hx : x.1 ∈ Ioo 0 ((n : ℝ) * δ)
    · rcases gridInterval_at_boundary hδ j hj (fun hy => ho ⟨hx, hy⟩) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases gridInterval_at_boundary hδ i hi hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  cases a with
  | none =>
    cases b with
    | none => exact .refl
    | some kl =>
      obtain ⟨k, l⟩ := kl
      exact .single ⟨hboundary k l hb.1 hb.2 ha, ha, hb⟩
  | some ij =>
    obtain ⟨i, j⟩ := ij
    cases b with
    | none => exact .single ⟨hboundary i j ha.1 ha.2 hb, ha, hb⟩
    | some kl =>
      obtain ⟨k, l⟩ := kl
      have hm : x ∈ coordinateGridPiece δ n (some (k, j)) := ⟨hb.1, ha.2⟩
      have h1 : Relation.ReflTransGen (fun c d => coordinateGridAdj n c d ∧
          x ∈ coordinateGridPiece δ n c ∧ x ∈ coordinateGridPiece δ n d)
          (some (i, j)) (some (k, j)) := by
        rcases gridInterval_eq_or_consecutive hδ ha.1 hb.1 with heq | hadj
        · have h : i = k := Fin.ext heq
          subst k
          exact .refl
        · exact .single ⟨Or.inr ⟨rfl, hadj⟩, ha, hm⟩
      have h2 : Relation.ReflTransGen (fun c d => coordinateGridAdj n c d ∧
          x ∈ coordinateGridPiece δ n c ∧ x ∈ coordinateGridPiece δ n d)
          (some (k, j)) (some (k, l)) := by
        rcases gridInterval_eq_or_consecutive hδ ha.2 hb.2 with heq | hadj
        · have h : j = l := Fin.ext heq
          subst l
          exact .refl
        · exact .single ⟨Or.inl ⟨rfl, hadj⟩, hm, hb⟩
      exact h1.trans h2

end RigidityBubbles
