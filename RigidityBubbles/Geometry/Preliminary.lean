module

public import RigidityBubbles.MainTheorem
public import RigidityBubbles.Geometry.PreliminaryDirect

/-! # Preliminary rigidity

Proposition 2.1 (`prop:globalWe2`) states the weaker threshold for every
noncircular solution. `preliminary_global_rigidity` follows the manuscript:
the flux identity (2.2), the integrated jump law (2.3), the pressure formula
(2.6) from Lemmas 2.2 and 2.3, the second flux identity (2.7),
Cauchy–Schwarz and the sharp isoperimetric inequality. The argument is in
`Geometry.PreliminaryDirect` and does not use Theorem 1.1.

`preliminary_global_rigidity_of_global` records the second route: the weaker
statement is also a consequence of the stronger estimate of Theorem 1.1.
Remark 2.4 observes that the proof uses the sharp constants in those
inequalities; it does not add a theorem here.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- Proposition 2.1 (`prop:globalWe2`): a noncircular solution has Weber
number greater than two. The proof is the manuscript's Section 2 argument. -/
theorem preliminary_global_rigidity (b : BubbleSolution)
    (h : ¬ IsCircle (Set.range b.domain.curve)) : 2 < b.weber :=
  preliminary_global_rigidity_direct b h

/-- Proposition 2.1 as a corollary of Theorem 1.1. -/
theorem preliminary_global_rigidity_of_global (b : BubbleSolution)
    (h : ¬ IsCircle (Set.range b.domain.curve)) : 2 < b.weber :=
  lt_trans (by norm_num : (2 : ℝ) < 3) (global_rigidity_holds b h)

#print axioms preliminary_global_rigidity
#print axioms preliminary_global_rigidity_of_global

end RigidityBubbles
