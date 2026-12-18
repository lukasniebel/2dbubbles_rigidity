module

/-!
# Standing conventions

The complex plane carries its usual Euclidean norm and two-dimensional
Lebesgue measure. A bubble has area `π`; its Weber number is nonnegative.
The paper's pressure `λ` is called `BubbleSolution.pressure`. Boundary curves
are anticlockwise, periodic and parametrised by arc length. Curvature is
positive on the unit circle, and the right-hand normal points into the exterior.

For the `C¹,¹` boundary in `eq:ofbvp`, zero stream-function trace is continuous
from the exterior. Curvature, the one-sided exterior normal difference quotient
and the jump condition are imposed almost everywhere with respect to arc length.
`rigidity_pullback_normal_derivative` relates this quotient to the exterior
conformal map. Section A1 of `DEVIATIONS.md` explains the trace convention.

Logarithmic energy uses an extended nonnegative shifted kernel with an infinite
diagonal, then subtracts the shift. Capacity and perimeter use extended values.
Finiteness proofs justify the conversion to real values. The functional at
Weber number zero is defined directly as perimeter. These choices avoid
totalised real logarithms and zero times infinity at exceptional sets.

The unit disc in the variational problem is closed. Equality is up to translation.
The geometric statement uses the boundary circle, permitting an arbitrary centre
and positive radius before the area normalisation determines the radius.

Lemma 3.1 uses a filled Jordan domain for the exterior map.
`JordanAreaAdmissible.toFilledRectifiableJordanSet` proves filledness for
the variational class from the positive area and Jordan boundary hypotheses.
-/

@[expose] public section

namespace RigidityBubbles

end RigidityBubbles
