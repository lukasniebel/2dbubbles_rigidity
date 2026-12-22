module

public import RigidityBubbles.Branches.BranchRegion
public import RigidityBubbles.Branches.BranchArea
public import RigidityBubbles.Branches.BranchJump
public import RigidityBubbles.Conformal.ExteriorBoundaryPotential
public import RigidityBubbles.Geometry.UnitCirclePotential

/-! # From the regular exterior map to a stationary bubble

Use the exterior inverse logarithmic potential and the local inverse along
each outward ray. The signed tangent derivative and normal derivative hold
pointwise before passing to the model's almost-everywhere statements.
-/

@[expose] public section

noncomputable section

open Set InnerProductSpace

namespace RigidityBubbles

/-- Transfer the logarithmic potential to the domain identified by the omitted set. -/
theorem cw_potential {E : Set ℂ} (F : ExteriorMap E) (D : JordanInterior)
    (he : E = closure D.interior) :
    ∃ u : ℂ → ℝ, Continuous u ∧ HarmonicOnNhd u D.exterior ∧
      (∀ z ∈ exteriorDisk, u (F.φ z) = Real.log ‖z‖) ∧
      (∀ w ∉ D.exterior, u w = 0) ∧
      (∃ C R : ℝ, ∀ w ∈ D.exterior, R ≤ ‖w‖ →
        |u w - Real.log ‖w‖| ≤ C) := by
  subst E
  obtain ⟨J, u, _, hj, _, hc, hh, hu, h0, hi⟩ := rigidity_exterior_inverse_log_potential D F
  refine ⟨u, hc, hh, ?_, h0, hi⟩
  intro z hz
  rw [(hu _ (F.bijective.mapsTo hz)).1, hj z hz]

/-- The geometric, area and jump identities suffice for the full trace model. -/
theorem cw_solution_of_jump {E : Set ℂ} (F : ExteriorMap E) (hf : CWRegular F.φ)
    (We p : ℝ) (hw : 0 ≤ We) (ha : planarArea (interior E) = ENNReal.ofReal Real.pi)
    (hj : ∀ z : ℂ, ‖z‖ = 1 → cwCurvature F.φ z - We / 2 * (‖deriv F.φ z‖⁻¹)^2 = p) :
    ∃ sol : BubbleSolution, sol.weber = We ∧ sol.pressure = p ∧
      Set.range sol.domain.curve = F.φ '' Metric.sphere (0 : ℂ) 1 ∧
      ∀ z ∈ exteriorDisk, sol.ψ (F.φ z) = Real.log ‖z‖ := by
  let D := cwDomain F hf
  obtain ⟨u, hc, hh, hu, h0, hi⟩ := cw_potential F D (cw_omitted_filled F hf)
  have hnormal (s : ℝ) : D.normal s = cwNormal F.φ (cwPoint F.φ s) := hf.normal_eq s
  let sol : BubbleSolution :=
    { domain := D
      ψ := u
      weber := We
      pressure := p
      curvature := fun s => cwCurvature F.φ (cwPoint F.φ s)
      normalDerivative := fun s => ‖deriv F.φ (cwPoint F.φ s)‖⁻¹
      area := ha
      weber_nonneg := hw
      ψ_C2 := fun z hz => (hh z hz).1.contDiffWithinAt
      harmonic := fun z hz => harmonicAt_coordinate_sum u z (hh z hz)
      zero_trace := by
        intro s ε hε
        have hs : D.curve s ∈ frontier D.interior := by
          rw [D.boundary_eq]
          exact Set.mem_range_self s
        have hz : u (D.curve s) = 0 := h0 _ (fun h => h (frontier_subset_closure hs))
        obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := D.curve s)) ε hε
        refine ⟨δ, hδ, fun z _ hnear => ?_⟩
        simpa [Real.dist_eq, hz] using h (by rwa [dist_eq_norm] : dist z (D.curve s) < δ)
      infinity := hi
      curvature_ae := by
        apply Filter.Eventually.of_forall
        intro s
        rw [hnormal]
        exact hf.tangent_deriv s
      normal_trace_ae := by
        apply Filter.Eventually.of_forall
        intro s ε hε
        obtain ⟨δ, hδ, h⟩ := hf.normal_approach (cwPoint_norm F.φ s) ε hε
        refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
        obtain ⟨w, hw, he, ht⟩ := h r hr hrδ
        rw [hnormal]
        change |u (F.φ (cwPoint F.φ s) + (r : ℂ) * cwNormal F.φ (cwPoint F.φ s)) / r -
          ‖deriv F.φ (cwPoint F.φ s)‖⁻¹| < ε
        rw [← he, hu w hw]
        exact ht
      jump_ae := Filter.Eventually.of_forall fun s => hj _ (cwPoint_norm F.φ s) }
  exact ⟨sol, rfl, rfl, hf.curve_range, hu⟩

/-- For every `0 ≤ b < b_m^*` the curve `S_{m,b}` and the potential given by
`ψ (Φ̂_{m,b} (ζ)) = log |ζ|` solve the free-boundary problem with the Weber number
`We_m(b)` from `eq:CW-normalised-Weber-number` and the constant `cwPressure m b`. -/
theorem cw_branch_solution (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 ≤ b)
    (ht : b < branchThreshold m) :
    ∃ sol : BubbleSolution, sol.weber = branchWeber m b ∧ sol.pressure = cwPressure m b ∧
      Set.range sol.domain.curve = normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1 ∧
      ∀ z ∈ exteriorDisk, sol.ψ (normalisedBranchMap m b z) = Real.log ‖z‖ := by
  let F := cwExteriorMap m hm b hb ht
  have hf : CWRegular F.φ := normalisedBranchMap_cwRegular m hm b hb ht
  exact cw_solution_of_jump F hf _ (cwPressure m b) (branchWeber_pos m hm b hb ht).le
    (cw_normalised_area m hm b hb ht (cwDomain F hf) (cw_omitted_filled F hf))
    (fun _ hz => cw_jump m hm b hb ht hz)

end RigidityBubbles
