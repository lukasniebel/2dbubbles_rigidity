module

public import RigidityBubbles.Variational.Basic
public import RigidityBubbles.Variational.Ellipses
public import RigidityBubbles.Variational.Minimality
public import RigidityBubbles.Variational.ConvexJordan

/-! # The sharp variational threshold

Theorem 1.2 (`thm:exact-threshold`). The proof of
`exact_variational_threshold_holds` uses Proposition 5.6 on convex
bodies with rectifiable Jordan boundary and the competing ellipses
of Proposition 5.7 above the threshold.
-/

@[expose] public section

namespace RigidityBubbles

/-- Theorem 1.2 (`thm:exact-threshold`): the exact variational threshold is 3. -/
theorem exact_variational_threshold_holds : ExactVariationalThreshold := by
  intro We hWe
  constructor
  · intro hmin
    by_contra h
    obtain ⟨δ, hδ, hlower⟩ := ellipse_lowers_energy We (lt_of_not_ge h)
    have ht : 0 < |δ / 2| ∧ |δ / 2| < δ := by
      rw [abs_of_pos (half_pos hδ)]
      exact ⟨half_pos hδ, half_lt_self hδ⟩
    exact (not_lt_of_ge (hmin.1 _ (ellipse_admissible (δ / 2))))
      (hlower _ ht.1 ht.2)
  · intro hWe3
    exact ⟨fun E hE => (disk_minimiser We hWe hWe3 E hE.toJordanAreaAdmissible).1,
      fun E hE => (disk_minimiser We hWe hWe3 E hE.toJordanAreaAdmissible).2.mp⟩

#print axioms exact_variational_threshold_holds

end RigidityBubbles
