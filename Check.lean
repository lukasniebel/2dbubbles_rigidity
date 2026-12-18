module

import RigidityBubbles

/-! # Public statement checks

Check the manuscript results, the transfer to the independent challenge
and the definitions used in both formulations through the library root.
-/

-- The fifteen numbered results
#check RigidityBubbles.global_rigidity_holds
#check RigidityBubbles.exact_variational_threshold_holds
#check RigidityBubbles.preliminary_global_rigidity
#check RigidityBubbles.pohozaev_identity
#check RigidityBubbles.minkowski_identities
#check RigidityBubbles.exterior_area
#check RigidityBubbles.crowdy_wegmann_univalent
#check RigidityBubbles.large_weber_solution
#check RigidityBubbles.perimeter_capacity_estimate
#check RigidityBubbles.one_le_capacity
#check RigidityBubbles.perimeter_hardy
#check RigidityBubbles.hardy_bergman_estimate
#check RigidityBubbles.perimeter_capacity_log
#check RigidityBubbles.disk_minimiser
#check RigidityBubbles.ellipse_lowers_energy

-- Challenge transfer
#check RigidityBubbles.ChallengeStatement.globalRigidity_iff
#check RigidityBubbles.ChallengeStatement.exactVariationalThreshold_iff
#check RigidityBubbles.ChallengeStatement.rigidity_bubbles_main

-- The twenty-one definitions in the library formulation
#check RigidityBubbles.JordanInterior
#check RigidityBubbles.JordanInterior.exterior
#check RigidityBubbles.JordanInterior.normal
#check RigidityBubbles.planarArea
#check RigidityBubbles.BubbleSolution
#check RigidityBubbles.energyScale
#check RigidityBubbles.shiftedLogKernel
#check RigidityBubbles.supportedProbabilities
#check RigidityBubbles.measureLogEnergy
#check RigidityBubbles.logEnergy
#check RigidityBubbles.logCapacity
#check RigidityBubbles.planarDivergence
#check RigidityBubbles.PerimeterTestField
#check RigidityBubbles.deGiorgiPerimeter
#check RigidityBubbles.bubbleFunctional
#check RigidityBubbles.IsCircle
#check RigidityBubbles.GlobalRigidity
#check RigidityBubbles.ConvexAdmissible
#check RigidityBubbles.unitClosedDisk
#check RigidityBubbles.UniqueDiskMinimiser
#check RigidityBubbles.ExactVariationalThreshold

-- Section 2 route, sharpness, branch expansion, uniqueness and the Euler derivation
#check RigidityBubbles.preliminary_global_rigidity_direct
#check RigidityBubbles.branchWeber_expansion
#check RigidityBubbles.branchWeber_two_expansion
#check RigidityBubbles.branchWeber_initially_increases
#check RigidityBubbles.branchWeber_initially_decreases
#check RigidityBubbles.noncircular_solutions_near_three
#check RigidityBubbles.noncircular_weber_isGLB
#check RigidityBubbles.exteriorMap_unique
#check RigidityBubbles.StationaryBubbleFlow
#check RigidityBubbles.HollowVortexSolution
#check RigidityBubbles.StationaryBubbleFlow.toHollowVortex
#check RigidityBubbles.HollowVortexSolution.nondimensionalise
#check RigidityBubbles.StationaryBubbleFlow.toBubbleSolution
