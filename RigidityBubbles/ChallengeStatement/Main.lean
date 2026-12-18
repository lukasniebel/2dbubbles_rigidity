module

public import RigidityBubbles.ChallengeStatement.Statement
public import RigidityBubbles.MainTheorem
public import RigidityBubbles.Variational.Threshold

/-!
# Transfer of Theorems 1.1 and 1.2 to the independent challenge

The challenge and the library declare their own Jordan interiors and
bubble solutions. The proof of `globalRigidity_iff` transports the
domain, solution data and hypotheses field by field. The variational
definitions agree by reduction. Together these identifications yield
`rigidity_bubbles_main` for `thm:globalWe3` and `thm:exact-threshold`.
-/

@[expose] public section

namespace RigidityBubbles.ChallengeStatement

/-- The two formulations of Theorem 1.1 quantify over the same solution data. -/
theorem globalRigidity_iff : RigidityBubblesChallenge.GlobalRigidity ↔ GlobalRigidity := by
  constructor <;> intro h b hnc <;>
    let D := b.domain <;>
    exact h
      ⟨⟨D.interior, D.length, D.curve, D.length_pos, D.curve_C1, D.tangent_lipschitz,
        D.unit_speed, D.periodic, D.simple, D.interior_open, D.interior_connected,
        D.interior_bounded, D.boundary_eq, D.outward⟩,
        b.ψ, b.weber, b.pressure, b.curvature, b.normalDerivative, b.area, b.weber_nonneg,
        b.ψ_C2, b.harmonic, b.zero_trace, b.infinity, b.curvature_ae, b.normal_trace_ae,
        b.jump_ae⟩ hnc

/-- Theorem 1.2 uses identical admissibility, perimeter and energy definitions. -/
theorem exactVariationalThreshold_iff :
    RigidityBubblesChallenge.ExactVariationalThreshold ↔ ExactVariationalThreshold := by
  rfl

/-- Global rigidity and the exact variational threshold in the challenge formulation. -/
theorem rigidity_bubbles_main :
    RigidityBubblesChallenge.GlobalRigidity ∧ RigidityBubblesChallenge.ExactVariationalThreshold :=
  ⟨globalRigidity_iff.mpr global_rigidity_holds,
    exactVariationalThreshold_iff.mpr exact_variational_threshold_holds⟩

end RigidityBubbles.ChallengeStatement
