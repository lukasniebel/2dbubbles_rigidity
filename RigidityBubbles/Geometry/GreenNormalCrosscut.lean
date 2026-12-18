module

public import RigidityBubbles.Geometry.Winding.Topology.RegularPoint
public import RigidityBubbles.Geometry.Winding.Topology.NormalWindingJump

/-! A normal crosscut at a regular point of a simple closed curve. -/

@[expose] public section

noncomputable section

open Set Filter Complex
open scoped Topology

namespace RigidityBubbles.Winding

/-- A regular point of a simple closed interval curve has an isolated normal
crosscut, and the tangent projection has the signs needed for the winding jump. -/
theorem regular_simple_loop_normal_crosscut {η : ℝ → Plane} {a b c : ℝ} {v : Plane}
    (hab : a < b) (hc : c ∈ Ioo a b) (hcont : ContinuousOn η (Icc a b))
    (hclosed : η a = η b) (hinj : Set.InjOn η (Ico a b))
    (hd : HasDerivAt η v c) (hv : v ≠ 0) :
    ∃ δ > 0, (∀ s : ℝ, |s - c| < δ → s ≠ c →
      0 < (planeComplex (η s - η c) / planeComplex v).re / (s - c)) ∧
    ∃ α > 0, ∀ s ∈ Icc a b, ∀ u : ℝ, |u| ≤ α →
      η s = η c + u • quarterTurn v → s = c ∧ u = 0 := by
  obtain ⟨δ, hδ, hsec⟩ := positive_secant_near_regular_parameter hd hv
  let K := Icc a b \ Ioo (c - δ) (c + δ)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have hKim : IsCompact (η '' K) := hK.image_of_continuousOn (hcont.mono sdiff_subset)
  have hnot : η c ∉ η '' K := by
    rintro ⟨s, hs, hsc⟩
    have hsc' : s = c := by
      by_cases hsb : s = b
      · have he : η a = η c := by rw [hclosed, ← hsb]; exact hsc
        have ha : a = c := hinj ⟨le_rfl, hab⟩ ⟨hc.1.le, hc.2⟩ he
        exact False.elim (hc.1.ne ha)
      · exact hinj ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hsb⟩ ⟨hc.1.le, hc.2⟩ hsc
    subst s
    exact hs.2 ⟨by linarith, by linarith⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hKim.isClosed.isOpen_compl _ hnot
  have hnear : ∀ s ∈ Icc a b, ‖η s - η c‖ < ρ → |s - c| < δ := by
    intro s hs hclose
    by_contra hfar
    have hsK : s ∈ K := by
      refine ⟨hs, ?_⟩
      intro hwin
      apply hfar
      rw [abs_lt]
      constructor <;> linarith [hwin.1, hwin.2]
    exact (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hclose)) ⟨s, hsK, rfl⟩
  have hnpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨δ, hδ, hsec, ρ / (2 * ‖v‖), by positivity, ?_⟩
  intro s hs u hu heq
  have hdiff : η s - η c = u • quarterTurn v := by rw [heq, add_sub_cancel_left]
  have hclose : ‖η s - η c‖ < ρ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_quarterTurn]
    have hb := (le_div_iff₀ (show 0 < 2 * ‖v‖ by positivity)).mp hu
    nlinarith [abs_nonneg u]
  have hvC : planeComplex v ≠ 0 := fun hz ↦ hv (planeComplex.map_eq_zero_iff.mp hz)
  have hproject : (planeComplex (η s - η c) / planeComplex v).re = 0 := by
    rw [hdiff, map_smul, planeComplex_quarterTurn, Complex.real_smul]
    have he : (u : ℂ) * (I * planeComplex v) / planeComplex v = (u : ℂ) * I := by
      field_simp
    rw [he]
    simp
  have hst : s = c := by
    by_contra hne
    have hp := hsec s (hnear s hs hclose) hne
    rw [hproject, zero_div] at hp
    exact lt_irrefl _ hp
  refine ⟨hst, ?_⟩
  have hzero : u • quarterTurn v = 0 := by simpa [hst] using hdiff.symm
  rcases smul_eq_zero.mp hzero with hu0 | hv0
  · exact hu0
  · have hnorm := congrArg norm hv0
    rw [norm_quarterTurn, norm_zero] at hnorm
    exact False.elim (hv (norm_eq_zero.mp hnorm))

/-- Positive secant slope supplies the local tangent-side inequalities on the
closed interval, including at the interior basepoint. -/
theorem regular_parameter_local_sides {η : ℝ → Plane} {a b c : ℝ} {v : Plane}
    (hc : c ∈ Icc a b) (hd : HasDerivAt η v c) (hv : v ≠ 0) :
    ∀ᶠ t : Icc a b in 𝓝 (⟨c, hc⟩ : Icc a b),
      (t < ⟨c, hc⟩ → (planeComplex (η t - η c) / planeComplex v).re < 0) ∧
      (⟨c, hc⟩ < t → 0 < (planeComplex (η t - η c) / planeComplex v).re) := by
  obtain ⟨δ, hδ, hsec⟩ := positive_secant_near_regular_parameter hd hv
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hnear : |(t : ℝ) - c| < δ := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using ht
  constructor
  · intro hlt
    have hlt' : (t : ℝ) < c := hlt
    have hp := hsec t hnear (ne_of_lt hlt')
    rcases div_pos_iff.mp hp with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · exact hnum
  · intro hgt
    have hgt' : c < (t : ℝ) := hgt
    have hp := hsec t hnear (ne_of_gt hgt')
    rcases div_pos_iff.mp hp with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact hnum
    · linarith

end RigidityBubbles.Winding

#print axioms RigidityBubbles.Winding.regular_simple_loop_normal_crosscut
#print axioms RigidityBubbles.Winding.regular_parameter_local_sides
