module

public import RigidityBubbles.Topology.GridConstruction
public import RigidityBubbles.Topology.GridTransport
public import RigidityBubbles.Topology.GridCompactWitness
public import RigidityBubbles.Topology.JordanSeparation
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Fine grids around compact loops

We use the clearance around a compact loop to choose a fine grid. The
transported cells cover a convex square. An exterior witness lets us apply
`grid_contract_loop` to prove `simplyConnected_of_bounded_connected_complement_grid`.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- The axis-aligned complex square is convex. -/
theorem complex_square_convex (R : ℝ) :
    Convex ℝ {z : ℂ | z.re ∈ Icc (-R) R ∧ z.im ∈ Icc (-R) R} := by
  have hre := (convex_halfSpace_re_ge (-R)).inter (convex_halfSpace_re_le R)
  have him := (convex_halfSpace_im_ge (-R)).inter (convex_halfSpace_im_le R)
  simpa only [Set.inter_def, Set.mem_ofPred_eq, Set.mem_Icc] using hre.inter him

/-- Any point strictly inside the radius-`R` disk lies in a translated cell
of the `n`-by-`n` grid covering the enclosing square. -/
theorem translated_grid_cell_contains_ball {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ∃ i : Fin n × Fin n, z ∈ rectangularGridCell (-R) (2 * R / n) i := by
  let δ : ℝ := 2 * R / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hspan : (n : ℝ) * δ = 2 * R := by
    dsimp [δ]
    field_simp [ne_of_gt hn']
  have hnorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  have hx : (z.re + R, z.im + R) ∈ Icc (0 : ℝ) ((n : ℝ) * δ) ×ˢ
      Icc (0 : ℝ) ((n : ℝ) * δ) := by
    rw [hspan]
    have hxr := abs_le.mp hre
    have hxi := abs_le.mp him
    exact ⟨⟨by linarith [hxr.1], by linarith [hxr.2]⟩,
      ⟨by linarith [hxi.1], by linarith [hxi.2]⟩⟩
  rw [← iUnion_coordinateGrid_cells hδ hn] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  refine ⟨i, ?_⟩
  rw [← translated_coordinate_cell (-R) δ i]
  refine ⟨(z.re + R, z.im + R), hi, ?_⟩
  apply Complex.ext <;> simp [translatedCoordinateHomeomorph]

/-- A sufficiently fine enclosing coordinate grid covers a compact subset of
an open bounded set by cells lying entirely in the set. -/
theorem compact_set_has_good_translated_grid {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUb : Bornology.IsBounded U) :
    ∃ (R : ℝ) (n : ℕ), 0 < R ∧ 0 < n ∧ (R : ℂ) ∉ U ∧
      ∀ z ∈ K, ∃ i : Fin n × Fin n,
        z ∈ rectangularGridCell (-R) (2 * R / n) i ∧
        rectangularGridCell (-R) (2 * R / n) i ⊆ U := by
  obtain ⟨R, hR, hbound, hout⟩ := bounded_planar_set_has_outer_point hUb
  obtain ⟨ε, hε, hclear⟩ := compact_grid_cell_clearance hK hU hKU
  obtain ⟨n, hn, hδ, hsmall⟩ := exists_grid_mesh_below_clearance hR hε
  refine ⟨R, n, hR, hn, hout, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := translated_grid_cell_contains_ball hR hn (hbound (hKU hz))
  exact ⟨i, hi, hclear (-R) (2 * R / n) (le_of_lt hδ) hsmall i ⟨z, hi, hz⟩⟩

/-- The transported grid fills precisely the enclosing complex square. -/
theorem translated_grid_union_square {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n × Fin n,
      translatedCoordinateHomeomorph (-R) ''
        coordinateGridPiece (2 * R / n) n (some i)) =
      {z : ℂ | z.re ∈ Icc (-R) R ∧ z.im ∈ Icc (-R) R} := by
  let δ : ℝ := 2 * R / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hspan : (n : ℝ) * δ = 2 * R := by
    dsimp [δ]
    field_simp [ne_of_gt hn']
  change (⋃ i : Fin n × Fin n, translatedCoordinateHomeomorph (-R) ''
    coordinateGridPiece δ n (some i)) = _
  rw [← Set.image_iUnion, iUnion_coordinateGrid_cells hδ hn, hspan]
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    change (-R ≤ x + -R ∧ x + -R ≤ R) ∧ (-R ≤ y + -R ∧ y + -R ≤ R)
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(z.re + R, z.im + R), ?_, ?_⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · apply Complex.ext <;> simp [translatedCoordinateHomeomorph]

/-- An open bounded planar domain with connected complement is simply connected. -/
theorem simplyConnected_of_bounded_connected_complement_grid {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) (hbounded : ∃ R : ℝ, U ⊆ Metric.ball 0 R)
    (hcomp : IsConnected Uᶜ) : IsSimplyConnected U := by
  have hpU : IsPathConnected U := hU.isConnected_iff_isPathConnected.mp hconn
  have hb : Bornology.IsBounded U := by
    obtain ⟨r, hr⟩ := hbounded
    exact Metric.isBounded_ball.subset hr
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨hpU, ?_⟩
  intro x p hp
  obtain ⟨R, n, hR, hn, hout, hgood⟩ :=
    compact_set_has_good_translated_grid (isCompact_range p.continuous) hU
      (by rintro z ⟨t, rfl⟩; exact hp t) hb
  let δ : ℝ := 2 * R / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hspan : (n : ℝ) * δ = 2 * R := by
    dsimp [δ]
    field_simp [ne_of_gt hn']
  let h := translatedCoordinateHomeomorph (-R)
  let D := (coordinateClosedRectangularGrid δ hδ n hn).transport h
  have hcell (i : Fin n × Fin n) : D.piece (some i) = rectangularGridCell (-R) δ i := by
    change h '' coordinateGridPiece δ n (some i) = _
    exact translated_coordinate_cell (-R) δ i
  have hQ : Convex ℝ (⋃ i, D.piece (some i)) := by
    change Convex ℝ (⋃ i : Fin n × Fin n, h '' coordinateGridPiece δ n (some i))
    rw [translated_grid_union_square hR hn]
    exact complex_square_convex R
  have hloop : ∀ t, ∃ i, p t ∈ D.piece (some i) ∧ D.piece (some i) ⊆ U := by
    intro t
    obtain ⟨i, hi, hiU⟩ := hgood (p t) ⟨t, rfl⟩
    exact ⟨i, by simpa [hcell] using hi, by simpa [hcell] using hiU⟩
  have houtside : (Uᶜ ∩ D.piece none).Nonempty := by
    refine ⟨(R : ℂ), hout, ?_⟩
    change (R : ℂ) ∈ h '' coordinateGridPiece δ n none
    refine ⟨(2 * R, R), ?_, ?_⟩
    · change ¬ ((2 * R ∈ Ioo (0 : ℝ) ((n : ℝ) * δ)) ∧
        (R ∈ Ioo (0 : ℝ) ((n : ℝ) * δ)))
      rw [hspan]
      intro hh
      exact (lt_irrefl _) hh.1.2
    · apply Complex.ext <;> simp [h, translatedCoordinateHomeomorph]
      ring
  exact grid_contract_loop D p hQ hloop hpU hcomp.isPreconnected houtside

end RigidityBubbles
