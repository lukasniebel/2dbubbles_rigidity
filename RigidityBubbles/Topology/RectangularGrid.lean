module

public import RigidityBubbles.Topology.PlanarGrid
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.Basic

/-! # Concrete rectangular-grid components

Closed square cells and their finite vertex set, with a diameter estimate.
`Topology.GridIncidence` and `Topology.GridOpenings` supply the incidence
structure and the retractions for opening a cell.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A closed square cell in a uniform grid with lower left coordinate `a`. -/
def rectangularGridCell (a δ : ℝ) {N : ℕ} (i : Fin N × Fin N) : Set ℂ :=
  {z | z.re ∈ Icc (a + δ * (i.1.val : ℝ)) (a + δ * ((i.1.val : ℝ) + 1)) ∧
       z.im ∈ Icc (a + δ * (i.2.val : ℝ)) (a + δ * ((i.2.val : ℝ) + 1))}

/-- The grid vertices, including the outer boundary of the box. -/
def rectangularGridVertices (a δ : ℝ) (N : ℕ) : Set ℂ :=
  range (fun i : Fin (N + 1) × Fin (N + 1) =>
    Complex.mk (a + δ * (i.1.val : ℝ)) (a + δ * (i.2.val : ℝ)))

/-- Every cell is closed. -/
theorem isClosed_rectangularGridCell (a δ : ℝ) {N : ℕ} (i : Fin N × Fin N) :
    IsClosed (rectangularGridCell a δ i) := by
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

/-- The vertex set is finite. -/
theorem finite_rectangularGridVertices (a δ : ℝ) (N : ℕ) :
    (rectangularGridVertices a δ N).Finite := by
  exact Set.finite_range _

/-- Two points in one cell are separated by at most twice the mesh width. -/
theorem rectangularGridCell_dist_le (a δ : ℝ) (_hδ : 0 ≤ δ) {N : ℕ}
    (i : Fin N × Fin N) {z w : ℂ}
    (hz : z ∈ rectangularGridCell a δ i) (hw : w ∈ rectangularGridCell a δ i) :
    dist z w ≤ 2 * δ := by
  rcases hz with ⟨⟨hzl, hzu⟩, ⟨hzil, hziu⟩⟩
  rcases hw with ⟨⟨hwl, hwu⟩, ⟨hwil, hwiu⟩⟩
  rw [dist_eq_norm]
  calc
    ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ δ + δ := by
      apply add_le_add
      · rw [Complex.sub_re]
        apply abs_le.mpr
        constructor <;> nlinarith
      · rw [Complex.sub_im]
        apply abs_le.mpr
        constructor <;> nlinarith
    _ = 2 * δ := by ring

end RigidityBubbles
