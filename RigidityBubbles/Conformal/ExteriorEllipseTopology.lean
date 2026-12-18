module

public import RigidityBubbles.Conformal.ExteriorEllipseBasic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Topological leaves for the ellipse comparison

These four supporting statements of Lemma 3.1 package the affine coordinates
and connected comparison regions. Their statements moved unchanged from the
large-radius comparison module to permit independent proof development.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace RigidityBubbles

/-- The affine map defining the ellipses is a homeomorphism at small conjugate coefficient. -/
theorem exteriorLinearEllipse_affine_homeomorph {E : Set ℂ} (F : ExteriorMap E) (R : ℝ)
    (hq : ‖F.β 1 / (↑(R ^ 2) : ℂ)‖ ≤ 1 / 2) :
    ∃ A : ℂ ≃ₜ ℂ, (A : ℂ → ℂ) = fun z : ℂ => (F.c : ℂ) *
      (F.β 0 + z + (F.β 1 / (↑(R ^ 2) : ℂ)) * star z) := by
  let q : ℂ := F.β 1 / (↑(R ^ 2) : ℂ)
  have hinj : Function.Injective (ellipseRealLinear q) := by
    intro x y hxy
    have hd : ellipseRealLinear q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn := ellipseRealLinear_norm_lower q (x - y) hq
    rw [hd, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofInjectiveEndo (ellipseRealLinear q) hinj
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  let A : ℂ ≃ₜ ℂ := e.toContinuousLinearEquiv.toHomeomorph |>.trans
    (Homeomorph.addLeft (F.β 0)) |>.trans (Homeomorph.mulLeft₀ (F.c : ℂ) hc)
  refine ⟨A, ?_⟩
  funext z
  change (F.c : ℂ) * (F.β 0 + e z) = _
  rw [show e z = ellipseRealLinear q z by
    exact congrFun (LinearEquiv.coe_ofInjectiveEndo (ellipseRealLinear q) hinj) z]
  simp [ellipseRealLinear, q, add_assoc]


/-- The complement of a nonnegative-radius complex disk is preconnected. -/
theorem complex_isPreconnected_compl_closedBall {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn : IsConnected ((Metric.sphere (0 : ℂ) 1) ×ˢ Ioi r) :=
    (isConnected_sphere hrank 0 zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : ℂ × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have hset : {x : ℂ | r < ‖x‖} =
      (fun p : ℂ × ℝ => p.2 • p.1) '' ((Metric.sphere (0 : ℂ) 1) ×ˢ Ioi r) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioi, Prod.exists]
    constructor
    · intro hx
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hr hx
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (ne_of_gt hxpos)]
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hxpos), one_smul]
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hr ht)]
      exact ht
  have hc : IsConnected {x : ℂ | r < ‖x‖} := by rw [hset]; exact himg
  convert hc.isPreconnected using 1
  ext x
  simp [Metric.mem_closedBall, dist_zero_right, not_le]

/-- Any compact complex set omits points of arbitrarily large norm. -/
theorem complex_exists_outside_compact_of_radius {K : Set ℂ} (hK : IsCompact K) (r : ℝ) :
    ∃ z : ℂ, r < ‖z‖ ∧ z ∉ K := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let t : ℝ := max (max M r) 0 + 1
  have ht : 0 < t := by dsimp [t]; have := le_max_right (max M r) 0; linarith
  have hMt : M < t := by
    dsimp [t]
    have := le_max_left M r
    have := le_max_left (max M r) 0
    linarith
  have hrt : r < t := by
    dsimp [t]
    have := le_max_right M r
    have := le_max_left (max M r) 0
    linarith
  have hn : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  refine ⟨(t : ℂ), by rw [hn]; exact hrt, ?_⟩
  intro hz
  have hz' := hM hz
  rw [Metric.mem_closedBall, dist_zero_right, hn] at hz'
  linarith

/-- In affine coordinates, the frontier lies in the open annulus given by any
strict enlargement of the inverse-coordinate error. -/
theorem exteriorLevel_affine_frontier_annulus {E : Set ℂ} (hE : IsCompact E)
    (F : ExteriorMap E) {R C D : ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C) (hD : 2 * C < D)
    (hq : ‖F.β 1 / (↑(R ^ 2) : ℂ)‖ ≤ 1 / 2)
    (htail : ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖F.φ z / (F.c : ℂ) - z - F.β 0 - F.β 1 * z⁻¹‖ ≤ C / ‖z‖ ^ 2)
    (A : ℂ ≃ₜ ℂ) (hA : (A : ℂ → ℂ) = fun z : ℂ => (F.c : ℂ) *
      (F.β 0 + z + (F.β 1 / (↑(R ^ 2) : ℂ)) * star z)) :
    ∀ x ∈ frontier (A ⁻¹' exteriorLevel F R),
      R - D / R ^ 2 < ‖x‖ ∧ ‖x‖ < R + D / R ^ 2 := by
  intro x hx
  rw [← A.preimage_frontier, exteriorLevel_frontier hE F (by linarith)] at hx
  obtain ⟨z, hz, hzA⟩ := hx
  have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  obtain ⟨u, hu, huerr⟩ := exteriorLevel_boundary_inverse_estimate F hR hC hq htail hzn
  have hc : (F.c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt F.positive)
  have huA : A u = F.φ z := by
    rw [hA]
    change (F.c : ℂ) * (F.β 0 + u + (F.β 1 / (↑(R ^ 2) : ℂ)) * star u) = F.φ z
    have hu' : u + (F.β 1 / (↑(R ^ 2) : ℂ)) * star u =
        F.φ z / (F.c : ℂ) - F.β 0 := by
      simpa [ellipseRealLinear] using hu
    rw [show F.β 0 + u + (F.β 1 / (↑(R ^ 2) : ℂ)) * star u =
      F.β 0 + (u + (F.β 1 / (↑(R ^ 2) : ℂ)) * star u) by ring, hu']
    field_simp
    ring
  have hux : u = x := A.injective (huA.trans hzA)
  subst u
  have hp : 0 < R ^ 2 := sq_pos_of_pos (by linarith)
  have hlt : 2 * C / R ^ 2 < D / R ^ 2 := (div_lt_div_iff_of_pos_right hp).2 hD
  have habs : |‖x‖ - R| < D / R ^ 2 := lt_of_le_of_lt huerr hlt
  have hh := abs_lt.mp habs
  constructor <;> linarith


end RigidityBubbles

#print axioms RigidityBubbles.exteriorLinearEllipse_affine_homeomorph
#print axioms RigidityBubbles.complex_isPreconnected_compl_closedBall
#print axioms RigidityBubbles.complex_exists_outside_compact_of_radius
#print axioms RigidityBubbles.exteriorLevel_affine_frontier_annulus
