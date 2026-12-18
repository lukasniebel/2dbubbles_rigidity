module

public import RigidityBubbles.Topology.RectangularGrid
public import RigidityBubbles.Topology.PlanarGridCoordinates
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Compact clearance and mesh estimates for rectangular-grid witnesses. -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A sufficiently fine cell meeting a compact subset of an open set lies entirely
in the open set, uniformly over all grid positions and dimensions. -/
theorem compact_grid_cell_clearance {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a δ : ℝ), 0 ≤ δ → 2 * δ < ε →
      ∀ {N : ℕ} (i : Fin N × Fin N),
        (rectangularGridCell a δ i ∩ K).Nonempty → rectangularGridCell a δ i ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨ε, hε, ?_⟩
  intro a δ hδ hδε N i hmeet z hz
  obtain ⟨w, hwcell, hwK⟩ := hmeet
  apply hεU
  apply (Metric.ball_subset_thickening hwK ε)
  change dist z w < ε
  exact lt_of_le_of_lt (rectangularGridCell_dist_le a δ hδ i hz hwcell) hδε

/-- A positive square can be divided into finitely many cells whose diameter bound
is smaller than any prescribed positive clearance. -/
theorem exists_grid_mesh_below_clearance {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ 0 < 2 * R / n ∧ 2 * (2 * R / n) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (4 * R / ε))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnNat : 0 < n := by exact_mod_cast hnpos
  have hlarge : 4 * R / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hlarge' : 4 * R < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlarge
  refine ⟨n, hnNat, by positivity, ?_⟩
  have hquot : 4 * R / (n : ℝ) < ε := (div_lt_iff₀ hnpos).2 (by nlinarith)
  convert hquot using 1
  ring

/-- A bounded planar set fits strictly inside a positive radius, and the real
point on that radius lies outside the set. -/
theorem bounded_planar_set_has_outer_point {U : Set ℂ}
    (hU : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ Metric.ball (0 : ℂ) R ∧ (R : ℂ) ∉ U := by
  obtain ⟨r, hr⟩ := hU.subset_ball (0 : ℂ)
  let R : ℝ := max r 1 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right r 1]
  have hrR : r ≤ R := by dsimp [R]; linarith [le_max_left r 1]
  refine ⟨R, hR, hr.trans (Metric.ball_subset_ball hrR), ?_⟩
  intro hmem
  have hb := (hr.trans (Metric.ball_subset_ball hrR)) hmem
  have hnorm : ‖(R : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hnorm
  exact (lt_irrefl R) hnorm

/-- A translation identifies the real coordinate plane with the complex plane. -/
def translatedCoordinateHomeomorph (a : ℝ) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun x := Complex.mk (x.1 + a) (x.2 + a)
  invFun z := (z.re - a, z.im - a)
  left_inv x := by ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by
    have hc : Continuous (fun x : ℝ × ℝ =>
        ((x.1 + a : ℝ) : ℂ) + ((x.2 + a : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).add
        ((Complex.continuous_ofReal.comp (continuous_snd.add continuous_const)).mul continuous_const)
    simpa only [Complex.mk_eq_add_mul_I] using hc
  continuous_invFun := by fun_prop

/-- A translated coordinate square is exactly the corresponding complex grid cell. -/
theorem translated_coordinate_cell (a δ : ℝ) {N : ℕ} (i : Fin N × Fin N) :
    translatedCoordinateHomeomorph a '' coordinateGridPiece δ N (some i) =
      rectangularGridCell a δ i := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rcases hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    change (a + δ * (i.1.val : ℝ) ≤ x + a ∧ x + a ≤ a + δ * ((i.1.val : ℝ) + 1)) ∧
      (a + δ * (i.2.val : ℝ) ≤ y + a ∧ y + a ≤ a + δ * ((i.2.val : ℝ) + 1))
    dsimp [coordinateGridPiece, gridInterval] at hx1 hx2 hy1 hy2
    constructor <;> constructor <;> nlinarith
  · intro hz
    refine ⟨(z.re - a, z.im - a), ?_, ?_⟩
    · rcases hz with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      change ((i.1.val : ℝ) * δ ≤ z.re - a ∧ z.re - a ≤ ((i.1.val : ℝ) + 1) * δ) ∧
        ((i.2.val : ℝ) * δ ≤ z.im - a ∧ z.im - a ≤ ((i.2.val : ℝ) + 1) * δ)
      constructor <;> constructor <;> nlinarith
    · apply Complex.ext <;> simp [translatedCoordinateHomeomorph]

end RigidityBubbles

#print axioms RigidityBubbles.compact_grid_cell_clearance
#print axioms RigidityBubbles.exists_grid_mesh_below_clearance

#print axioms RigidityBubbles.translated_coordinate_cell

#print axioms RigidityBubbles.bounded_planar_set_has_outer_point
