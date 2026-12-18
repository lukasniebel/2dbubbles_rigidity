module

public import RigidityBubbles.Geometry.GreenDomainBridge
public import RigidityBubbles.Geometry.Winding.Topology.NormalWindingJump
public import RigidityBubbles.Geometry.Winding.Topology.Orientation
public import RigidityBubbles.Geometry.GreenNormalCrosscut

/-! # Orientation of a model boundary

Short outward-normal rays avoid the transported boundary and interior.
Across a local normal crosscut the winding number jumps by one, so the
interior winding is positive. This proves
`JordanInterior.green_positive_orientation` without assumptions of convexity
or star-shapedness.
-/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- A sufficiently short positive normal ray lies outside both the closure
and the frontier of the model interior. -/
theorem JordanInterior.outward_ray_avoids_frontier (D : JordanInterior) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      D.curve t + (r : ℂ) * D.normal t ∉ closure D.interior ∧
      D.curve t + (r : ℂ) * D.normal t ∉ frontier D.interior := by
  obtain ⟨ε, hε, hout⟩ := D.outward t
  refine ⟨ε, hε, ?_⟩
  intro r hr hre
  have h := hout r hr hre
  change D.curve t + (r : ℂ) * D.normal t ∉ closure D.interior at h
  exact ⟨h, fun hf => h (frontier_subset_closure hf)⟩

/-- Transporting an outward-ray point preserves avoidance of the Green curve
and of the transported model interior. -/
theorem JordanInterior.green_outward_ray_avoids (D : JordanInterior) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      greenPlaneHomeomorph (D.curve t + (r : ℂ) * D.normal t) ∉ range D.greenPeriod ∧
      greenPlaneHomeomorph (D.curve t + (r : ℂ) * D.normal t) ∉
        greenPlaneHomeomorph '' D.interior := by
  obtain ⟨ε, hε, hout⟩ := D.outward_ray_avoids_frontier t
  refine ⟨ε, hε, ?_⟩
  intro r hr hre
  obtain ⟨hcl, hfront⟩ := hout r hr hre
  constructor
  · rw [D.greenPeriod_range]
    rintro ⟨z, hz, heq⟩
    exact hfront (greenPlaneHomeomorph.injective heq ▸ hz)
  · rintro ⟨z, hz, heq⟩
    exact hcl (subset_closure (greenPlaneHomeomorph.injective heq ▸ hz))

/-- A sufficiently short outward normal point avoids the bounded Jordan
component as well as the curve itself. -/
theorem JordanInterior.green_outward_ray_avoids_jordanInterior (D : JordanInterior) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      greenPlaneHomeomorph (D.curve t + (r : ℂ) * D.normal t) ∉ range D.greenPeriod ∧
      greenPlaneHomeomorph (D.curve t + (r : ℂ) * D.normal t) ∉
        Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior) := by
  obtain ⟨ε, hε, h⟩ := D.green_outward_ray_avoids t
  refine ⟨ε, hε, ?_⟩
  intro r hr hre
  have hh := h r hr hre
  rw [← D.greenInterior_eq]
  exact hh

/-- Green's coordinate homeomorphism is inverse to the standard oriented
plane-to-complex linear isometry. -/
theorem planeComplex_greenPlaneHomeomorph (z : ℂ) :
    Winding.planeComplex (greenPlaneHomeomorph z) = z := by
  apply Complex.ext <;>
    simp [Winding.planeComplex_apply, greenPlaneHomeomorph,
      UniformEquiv.toHomeomorph_apply, ← UniformEquiv.coe_symm_toEquiv,
      UniformEquiv.finTwoArrow, finTwoArrowEquiv_symm_apply]

/-- The Green coordinate map is the inverse real-linear isometry. -/
theorem greenPlaneHomeomorph_eq_planeComplex_symm (z : ℂ) :
    greenPlaneHomeomorph z = Winding.planeComplex.symm z := by
  apply Winding.planeComplex.injective
  rw [planeComplex_greenPlaneHomeomorph, Winding.planeComplex.apply_symm_apply]

/-- The tangent of the transported curve is the transported original tangent. -/
theorem JordanInterior.greenCurve_hasDerivAt (D : JordanInterior) (t : ℝ) :
    HasDerivAt (D.greenCurve : ℝ → Winding.Plane)
      (Winding.planeComplex.symm (deriv D.curve t)) t := by
  have h := Winding.planeComplex.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (D.curve_C1.differentiable (by norm_num) t).hasDerivAt
  have hfun : D.greenCurve = Winding.planeComplex.symm ∘ D.curve := by
    funext z
    exact greenPlaneHomeomorph_eq_planeComplex_symm (D.curve z)
  rw [hfun]
  with_unfolding_all exact h

/-- The transported tangent never vanishes. -/
theorem JordanInterior.greenCurve_tangent_ne_zero (D : JordanInterior) (t : ℝ) :
    Winding.planeComplex.symm (deriv D.curve t) ≠ 0 := by
  intro h
  have hd : deriv D.curve t = 0 := Winding.planeComplex.symm.map_eq_zero_iff.mp h
  have hn := D.unit_speed t
  simp [hd] at hn

/-- The right normal agrees with the negative oriented quarter-turn of the
transported tangent. -/
theorem JordanInterior.green_outward_normal (D : JordanInterior) (t r : ℝ) :
    greenPlaneHomeomorph (D.curve t + (r : ℂ) * D.normal t) =
      D.greenCurve t - r • Winding.quarterTurn
        (Winding.planeComplex.symm (deriv D.curve t)) := by
  apply Winding.planeComplex.injective
  simp only [planeComplex_greenPlaneHomeomorph, map_sub, map_smul,
    Winding.planeComplex_quarterTurn, Winding.planeComplex.apply_symm_apply,
    JordanInterior.greenCurve, Function.comp_apply, JordanInterior.normal,
    Complex.real_smul]
  ring

/-- A positive winding jump across a point known to be on the exterior side
forces winding one throughout the bounded Jordan component. -/
theorem JordanInterior.green_winding_one_of_outward_jump (D : JordanInterior)
    {p q : Green.Point} (hp : p ∉ range D.greenPeriod) (hq : q ∉ range D.greenPeriod)
    (hqout : q ∉ Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior))
    (hjump : Green.curveWinding D.length_pos.le D.greenPeriod p -
      Green.curveWinding D.length_pos.le D.greenPeriod q = 1) :
    ∀ z ∈ Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior),
      Green.curveWinding D.length_pos.le D.greenPeriod z = 1 := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hUb, hVb, hdis, hcover,
    _, _, hcompU, hcompV⟩ := Green.jordan_separation D.greenBoundary_isJordan
  have hUavoid : U ⊆ (range D.greenPeriod)ᶜ := by
    rw [D.greenPeriod_range]
    exact Set.subset_union_left.trans hcover.subset
  have hVavoid : V ⊆ (range D.greenPeriod)ᶜ := by
    rw [D.greenPeriod_range]
    exact Set.subset_union_right.trans hcover.subset
  have hUin : U ⊆ Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · change z ∈ (greenPlaneHomeomorph '' frontier D.interior)ᶜ
      rw [← hcover]
      exact Set.mem_union_left V hz
    · rw [hcompU z hz]
      exact hUb
  have hIntU : Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior) ⊆ U := by
    intro z hz
    have hzUV : z ∈ U ∪ V := by rw [hcover]; exact hz.1
    rcases hzUV with hzU | hzV
    · exact hzU
    · exact False.elim (hVb (by simpa only [hcompV z hzV] using hz.2))
  have hqV : q ∈ V := by
    have hqUV : q ∈ U ∪ V := by rw [hcover, ← D.greenPeriod_range]; exact hq
    rcases hqUV with hqU | hqV
    · exact False.elim (hqout (hUin hqU))
    · exact hqV
  have hVzero {z : Green.Point} (hz : z ∈ V) :
      Green.curveWinding D.length_pos.le D.greenPeriod z = 0 := by
    apply Green.curveWinding_eq_zero_of_unbounded_component D.length_pos.le
      D.greenPeriod_closed.1 D.greenPeriod_closed.2 (hVavoid hz)
    rw [D.greenPeriod_range, hcompV z hz]
    exact hVb
  have hpU : p ∈ U := by
    have hpUV : p ∈ U ∪ V := by rw [hcover, ← D.greenPeriod_range]; exact hp
    rcases hpUV with hpU | hpV
    · exact hpU
    · rw [hVzero hpV, hVzero hqV] at hjump
      norm_num at hjump
  have hpone : Green.curveWinding D.length_pos.le D.greenPeriod p = 1 := by
    simpa [hVzero hqV] using hjump
  intro z hz
  exact (Winding.curveWinding_eq_on_preconnected_complement D.length_pos.le
    D.greenPeriod_closed.1 D.greenPeriod_closed.2 hUc.isPreconnected hUavoid
    (hIntU hz) hpU).trans hpone

/-- The previously established geometric path data package into a positively
oriented parametrisation once winding one on the bounded component is proved. -/
theorem JordanInterior.green_orientation_of_winding_one (D : JordanInterior)
    (hwind : ∀ p ∈ Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior),
      Green.curveWinding D.length_pos.le D.greenPeriod p = 1) :
    Green.IsOrientedJordanParametrization D.length_pos.le
      (greenPlaneHomeomorph '' frontier D.interior) true D.greenPeriod := by
  refine ⟨D.length_pos, D.greenBoundary_isJordan, D.greenPeriod_closed.1,
    D.greenPeriod_range, D.greenPeriod_closed.2, D.greenPeriod_injOn, ?_⟩
  simpa using hwind

/-- The unit-speed boundary is counterclockwise in Green's winding convention. -/
theorem JordanInterior.green_positive_orientation (D : JordanInterior) :
    Green.IsOrientedJordanParametrization D.length_pos.le
      (greenPlaneHomeomorph '' frontier D.interior) true D.greenPeriod := by
  let c : ℝ := D.length / 2
  have hc : c ∈ Ioo (0 : ℝ) D.length := by dsimp [c]; constructor <;> linarith [D.length_pos]
  let ct : Icc (0 : ℝ) D.length := ⟨c, hc.1.le, hc.2.le⟩
  let v : Green.Point := Winding.planeComplex.symm (deriv D.curve c)
  have hd : HasDerivAt D.greenCurve v c := D.greenCurve_hasDerivAt c
  have hv : v ≠ 0 := D.greenCurve_tangent_ne_zero c
  obtain ⟨δ, hδ, hsec, α₀, hα₀, hcross⟩ :=
    Winding.regular_simple_loop_normal_crosscut D.length_pos hc
      D.greenCurve_continuous.continuousOn D.greenCurve_period.symm
      D.greenCurve_injOn hd hv
  obtain ⟨ε, hε, hout⟩ := D.green_outward_ray_avoids_jordanInterior c
  let α : ℝ := min α₀ ε / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₀' : α < α₀ := by dsimp [α]; have := min_le_left α₀ ε; linarith
  have hαε : α < ε := by dsimp [α]; have := min_le_right α₀ ε; linarith
  let p : Green.Point := D.greenPeriod ct + α • Winding.quarterTurn v
  let q : Green.Point := D.greenPeriod ct - α • Winding.quarterTurn v
  have hcross' : ∀ t : Icc (0 : ℝ) D.length, ∀ u : ℝ, |u| ≤ α →
      D.greenPeriod t = D.greenPeriod ct + u • Winding.quarterTurn v → t = ct ∧ u = 0 := by
    intro t u hu he
    have hh := hcross t t.property u (le_trans hu hα₀'.le) he
    exact ⟨Subtype.ext hh.1, hh.2⟩
  have hside := Winding.regular_parameter_local_sides ct.property hd hv
  have hjump : Green.curveWinding D.length_pos.le D.greenPeriod p -
      Green.curveWinding D.length_pos.le D.greenPeriod q = 1 := by
    exact Winding.curveWinding_normal_jump D.length_pos D.greenPeriod_closed.1
      D.greenPeriod_closed.2 ct hc v hv hα hcross' hside
  have hp : p ∉ range D.greenPeriod := by
    rintro ⟨t, ht⟩
    have hh := hcross' t α (by rw [abs_of_pos hα]) ht
    exact hα.ne' hh.2
  have hqeq : q = greenPlaneHomeomorph (D.curve c + (α : ℂ) * D.normal c) := by
    simpa [q, ct, JordanInterior.greenPeriod, v] using (D.green_outward_normal c α).symm
  have hqout := hout α hα hαε
  rw [← hqeq] at hqout
  apply D.green_orientation_of_winding_one
  exact D.green_winding_one_of_outward_jump hp hqout.1 hqout.2 hjump

#print axioms JordanInterior.green_positive_orientation

end RigidityBubbles

#print axioms RigidityBubbles.JordanInterior.outward_ray_avoids_frontier
#print axioms RigidityBubbles.JordanInterior.green_outward_ray_avoids_jordanInterior
