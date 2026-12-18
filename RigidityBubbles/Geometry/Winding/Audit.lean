module

public import RigidityBubbles.Geometry.Winding.Topology.Orientation

/-!
# Winding source-port axiom audit

Reports the dependencies of the normal jump and the two orientation existence results.
These upstream results do not establish orientation for the project's JordanInterior.
-/

@[expose] public section

#print axioms RigidityBubbles.Winding.curveWinding_normal_jump
#print axioms RigidityBubbles.Winding.RectifiableJordan.exists_orientation_arclength
#print axioms RigidityBubbles.Winding.RectifiableJordan.exists_orientation
