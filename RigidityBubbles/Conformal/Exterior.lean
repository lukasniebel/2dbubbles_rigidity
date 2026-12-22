module

public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Conformal.ExteriorAnalytic
public import RigidityBubbles.Conformal.ExteriorTopology
public import RigidityBubbles.Conformal.RiemannMapping
public import RigidityBubbles.Conformal.ExteriorAreaDecomposition
public import Mathlib.Topology.Algebra.Module.PerfectSpace

/-! # Exterior conformal map and area formula -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace RigidityBubbles

/-- Inversion about an interior point omits a point of the plane. -/
theorem inverted_exterior_ne_univ (E : Set ℂ) (p : ℂ) (hp : p ∈ interior E) :
    ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ : Set ℂ) ≠ Set.univ := by
  obtain ⟨q, ⟨_, hq⟩, hqp⟩ :=
    (preperfect_iff_nhds.mp isOpen_interior.preperfect) p hp Set.univ Filter.univ_mem
  have hqE : q ∈ E := interior_subset hq
  have hnz : (q - p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hqp)
  intro heq
  have hm : (q - p)⁻¹ ∈ ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ : Set ℂ) := by
    rw [heq]
    exact Set.mem_univ _
  rcases hm with hm | ⟨x, hx, hxeq⟩
  · exact hnz hm
  · have hxp : x - p = q - p := inv_injective hxeq
    have hxq : x = q := sub_left_injective (b := p) hxp
    subst x
    exact hx hqE

/-- Existence of the normalized exterior map for a filled rectifiable Jordan set. -/
theorem exteriorMap_exists (E : Set ℂ) (hE : FilledRectifiableJordanSet E) :
    Nonempty (ExteriorMap E) := by
  obtain ⟨p, hp⟩ := hE.2.2.1.nonempty
  obtain ⟨γ, hγ, hperiod, hinj, hγrange⟩ := hE.2.2.2.1
  have hregions := jordan_curve_compl_two_regions hγ hperiod hinj
  rw [hγrange] at hregions
  obtain ⟨A, B, hA, hAc, hB, hBc, hAB, hcover⟩ := hregions
  have hEc : IsConnected Eᶜ :=
    isConnected_exterior_of_two_regions hE.1.isClosed hE.2.2.1 hA hAc hB hBc hAB hcover
  let U : Set ℂ := {0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ
  have hUo : IsOpen U := isOpen_inverted_exterior hE.1 hp
  have hUc : IsSimplyConnected U := isSimplyConnected_of_bounded_connected_compl hUo
    (isConnected_inverted_exterior (interior_subset hp) hEc hUo)
    (inverted_exterior_subset_ball hp) (isConnected_compl_inverted_exterior hp hE.2.1 hE.2.2.1)
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  obtain ⟨f, hf, hfb, hf0⟩ := riemann_mapping hUo hUc (inverted_exterior_ne_univ E p hp) h0
  have hfa := (Complex.analyticOnNhd_iff_differentiableOn hUo).mpr hf
  obtain ⟨g, hg, hgb, hgf⟩ := exists_analytic_inverse_of_bijOn hUo hfa hfb
    (deriv_ne_zero_of_analyticOnNhd_injOn hUo hfa hfb.injOn)
  have hg0 : g 0 = 0 := by simpa only [hf0] using hgf.1 h0
  have hball0 : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have hgd : deriv g 0 ≠ 0 :=
    deriv_ne_zero_of_analyticOnNhd_injOn Metric.isOpen_ball hg hgb.injOn 0 hball0
  obtain ⟨G, hG, hGb, hG0, a, ha, hd⟩ := exists_disk_bijOn_positive_deriv hg hgb hg0 hgd
  obtain ⟨R, hR, hreg⟩ := exists_analytic_exterior_regular_part hG hGb.injOn hG0 ha hd p
  obtain ⟨β, hβ0, hβ⟩ := exists_disk_taylor_tail hR
  refine ⟨{
    φ := fun z => p + (G z⁻¹)⁻¹
    c := a⁻¹
    β := β
    analytic := exterior_conjugate_analytic hG hGb.injOn hG0 p
    bijective := exterior_conjugate_bijOn (interior_subset hp) hGb hG0
    positive := inv_pos.mpr ha
    laurent := ?_ }⟩
  intro z hz
  have hw : z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    change 1 < ‖z‖ at hz
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hz)).mpr hz
  simpa only [hreg z hz, hβ0] using hβ z⁻¹ hw

/-- Lemma 3.1: capacity and the Grönwall area formula. -/
theorem exterior_area (E : Set ℂ) (hE : FilledRectifiableJordanSet E)
    (F : ExteriorMap E) :
    logCapacity E = ENNReal.ofReal F.c ∧
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) ∧
    (volume E).toReal = Real.pi * F.c ^ 2 *
      (1 - ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖F.β (n + 1)‖ ^ 2) := by
  refine ⟨?_, exteriorMap_gronwall_area hE.1 F⟩
  unfold logCapacity
  rw [exteriorMap_logEnergy F, ← EReal.coe_neg, neg_neg, EReal.exp_coe,
    Real.exp_log F.positive]

end RigidityBubbles
