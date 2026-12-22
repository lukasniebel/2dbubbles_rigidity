# The module map

This map follows Lukas Niebel’s *Global rigidity of two-dimensional bubbles*, [arXiv:2510.17557v3](https://arxiv.org/abs/2510.17557v3). The [blueprint](../blueprint/src/content.tex) gives the statements and proof arguments. The [correspondence table](../CORRESPONDENCE.md) indexes the paper’s numbered results and the [deviation log](../DEVIATIONS.md) records differences in scope, formulation and proof.

## The shape of the proof

Arrows point from an input to a result that uses it. The diagram groups the intermediate estimates and omits routine imports.

```mermaid
flowchart TD
    A["Exterior map · 3.1"] --> B["Boundary energy and gap"]
    I["Pohozaev and Minkowski · 2.2–2.3"] --> K["Formula for λ · (2.6)"]
    K --> B
    B --> T["Rigidity · 1.1"]
    S["Isoperimetric inequality"] --> T
    K --> P["We > 2 · 2.1"]
    S --> P
    A --> P
    V --> N["Sharpness at three"]
    T --> N
    A --> Q2["Euler equations to (1.2)"]
    C["Boundary trace and argument principle"] --> U["Univalence · 4.1"]
    U --> V["Branch solution and Weber range"]
    A --> V
    V --> W["Bubbles for We ≥ 10 · 4.2"]
    A --> H["Capacity and norms · 5.2–5.3"]
    H --> Q["Perimeter bound · 5.1"]
    F["Burbea’s inequality · 5.4"] --> Q
    Q --> L["Logarithmic bound · 5.5"]
    L --> D["Disc minimality · 5.6"]
    H --> E["Ellipses · 5.7"]
    L --> E
    D --> M["Convex threshold · 1.2"]
    E --> M
```

The two main proofs share Lemma 3.1. Theorem 1.2 uses the rectifiable Jordan boundary of a convex body. It needs no assertion that a constrained minimiser solves the stationary equations. Proposition 2.1 has its own proof and does not use Theorem 1.1. The exterior map enters it only through the total curvature of the free boundary. The derivation of (1.2) from the Euler equations uses the exterior map. The sharpness at three uses the two-fold branch and its expansion.

## Entry points

The [root import](../RigidityBubbles.lean) exposes the library. [Challenge.lean](../Challenge.lean) states the two claims independently with one deliberate proof hole. [Solution.lean](../Solution.lean) proves the same statement through the library. [Check.lean](../Check.lean) checks public declarations and [CheckDecls.lean](../CheckDecls.lean) checks the names exported by the blueprint.

The tables below cover all 216 modules under `RigidityBubbles/`. Each link gives the full Lean module name and opens its source. The axiom audit is a separate driver.

| Role | Modules |
| --- | --- |
| Conventions and rigidity statement | [`RigidityBubbles.Conventions`](../RigidityBubbles/Conventions.lean), [`RigidityBubbles.Main`](../RigidityBubbles/Main.lean) |
| Theorem 1.1, `thm:globalWe3` | [`RigidityBubbles.MainTheorem`](../RigidityBubbles/MainTheorem.lean) |
| Theorem 1.2, `thm:exact-threshold` | [`RigidityBubbles.Variational.Basic`](../RigidityBubbles/Variational/Basic.lean), [`RigidityBubbles.Variational.Threshold`](../RigidityBubbles/Variational/Threshold.lean) |
| Independent statement and transfer of both results | [`RigidityBubbles.ChallengeStatement.Statement`](../RigidityBubbles/ChallengeStatement/Statement.lean), [`RigidityBubbles.ChallengeStatement.Main`](../RigidityBubbles/ChallengeStatement/Main.lean) |
| Transitive axiom report | [`RigidityBubbles.AxiomAudit`](../RigidityBubbles/AxiomAudit.lean) |

## §1. The two models

The plane is the complex plane with its Euclidean norm and Lebesgue measure. The stationary boundary uses a periodic arc-length parameter. The energy uses the extended logarithmic kernel, and the perimeter is a supremum over test fields.

| Role | Modules |
| --- | --- |
| Stationary problem, `eq:ofbvp` | [`RigidityBubbles.Geometry.Basic`](../RigidityBubbles/Geometry/Basic.lean) |
| Stationary Euler equations and (1.1) `eq:hollowvortex` | [`RigidityBubbles.Euler.Model`](../RigidityBubbles/Euler/Model.lean) |
| Stream function, Bernoulli's law and the jump equation | [`RigidityBubbles.Euler.StreamFunction`](../RigidityBubbles/Euler/StreamFunction.lean), [`RigidityBubbles.Euler.HollowVortex`](../RigidityBubbles/Euler/HollowVortex.lean) |
| Nondimensionalisation from (1.1) to (1.2) | [`RigidityBubbles.Euler.Nondimensional`](../RigidityBubbles/Euler/Nondimensional.lean) |
| Unit circle and its logarithmic potential | [`RigidityBubbles.Geometry.UnitCircle`](../RigidityBubbles/Geometry/UnitCircle.lean), [`RigidityBubbles.Geometry.UnitCirclePotential`](../RigidityBubbles/Geometry/UnitCirclePotential.lean), [`RigidityBubbles.Geometry.Circle`](../RigidityBubbles/Geometry/Circle.lean) |
| Translation of the solution and the radius of any circular solution | [`RigidityBubbles.Geometry.TranslatedCircle`](../RigidityBubbles/Geometry/TranslatedCircle.lean) |
| Rectifiability, closure of an interior and filling a Jordan set of area π | [`RigidityBubbles.Geometry.Rectifiable`](../RigidityBubbles/Geometry/Rectifiable.lean), [`RigidityBubbles.Geometry.FilledClosure`](../RigidityBubbles/Geometry/FilledClosure.lean), [`RigidityBubbles.Geometry.JordanFill`](../RigidityBubbles/Geometry/JordanFill.lean) |
| Logarithmic energy, capacity and the divergence definition of perimeter | [`RigidityBubbles.Potential.Basic`](../RigidityBubbles/Potential/Basic.lean), [`RigidityBubbles.Potential.Perimeter`](../RigidityBubbles/Potential/Perimeter.lean) |
| Signed kernel and finite values on compact sets of positive area | [`RigidityBubbles.Potential.SignedEnergy`](../RigidityBubbles/Potential/SignedEnergy.lean), [`RigidityBubbles.Potential.AreaEnergy`](../RigidityBubbles/Potential/AreaEnergy.lean) |
| Translation invariance and the finite real energy formula | [`RigidityBubbles.Potential.Translation`](../RigidityBubbles/Potential/Translation.lean), [`RigidityBubbles.Potential.FiniteEnergy`](../RigidityBubbles/Potential/FiniteEnergy.lean) |
| Jordan competitors and convex boundary geometry, `eq:infconvF` | [`RigidityBubbles.Variational.Admissible`](../RigidityBubbles/Variational/Admissible.lean), [`RigidityBubbles.Variational.ConvexJordan`](../RigidityBubbles/Variational/ConvexJordan.lean) |

## §2. Integral identities and isoperimetry

The modules follow the order of the paper: far field and flux, Pohozaev and Minkowski identities, the formula for λ, and Proposition 2.1.

| Role | Modules |
| --- | --- |
| Arc-length integrals and their measure on the boundary | [`RigidityBubbles.Geometry.Integrals`](../RigidityBubbles/Geometry/Integrals.lean), [`RigidityBubbles.Geometry.ArclengthMeasure`](../RigidityBubbles/Geometry/ArclengthMeasure.lean) |
| Exterior harmonicity, complex partials and decay at infinity | [`RigidityBubbles.Geometry.PohozaevProof`](../RigidityBubbles/Geometry/PohozaevProof.lean), [`RigidityBubbles.Geometry.PohozaevAnalytic`](../RigidityBubbles/Geometry/PohozaevAnalytic.lean) |
| Pohozaev field and its divergence, `eq:pohozaev-vector` and `eq:pohozaev` | [`RigidityBubbles.Geometry.PohozaevField`](../RigidityBubbles/Geometry/PohozaevField.lean) |
| Complex form of the field, its far field and the primitive after subtracting the pole | [`RigidityBubbles.Geometry.PohozaevStress`](../RigidityBubbles/Geometry/PohozaevStress.lean), [`RigidityBubbles.Geometry.PohozaevPrimitive`](../RigidityBubbles/Geometry/PohozaevPrimitive.lean) |
| Uniform tangent discs and choice of side | [`RigidityBubbles.Geometry.TangentDisks`](../RigidityBubbles/Geometry/TangentDisks.lean), [`RigidityBubbles.Geometry.TangentDiskSides`](../RigidityBubbles/Geometry/TangentDiskSides.lean) |
| Poisson estimates, collar limits and the boundary gradient | [`RigidityBubbles.Geometry.TangentDiskPoisson`](../RigidityBubbles/Geometry/TangentDiskPoisson.lean), [`RigidityBubbles.Geometry.CollarLimit`](../RigidityBubbles/Geometry/CollarLimit.lean), [`RigidityBubbles.Geometry.PohozaevBoundary`](../RigidityBubbles/Geometry/PohozaevBoundary.lean) |
| Curves close to the boundary, winding and boundary limit | [`RigidityBubbles.Geometry.PohozaevOffsets`](../RigidityBubbles/Geometry/PohozaevOffsets.lean), [`RigidityBubbles.Geometry.PohozaevContours`](../RigidityBubbles/Geometry/PohozaevContours.lean) |
| Far field and flux identity, `eq:far-field-derivatives` and `eq:fluxL1` | [`RigidityBubbles.Geometry.ExteriorFlux`](../RigidityBubbles/Geometry/ExteriorFlux.lean) |
| Lemma 2.2, `lem:pohozaev` | [`RigidityBubbles.Geometry.Pohozaev`](../RigidityBubbles/Geometry/Pohozaev.lean) |
| Real coordinates, normal crosscut and positive orientation | [`RigidityBubbles.Geometry.GreenDomainBridge`](../RigidityBubbles/Geometry/GreenDomainBridge.lean), [`RigidityBubbles.Geometry.GreenNormalCrosscut`](../RigidityBubbles/Geometry/GreenNormalCrosscut.lean), [`RigidityBubbles.Geometry.GreenOrientationBridge`](../RigidityBubbles/Geometry/GreenOrientationBridge.lean) |
| Signed area, tangential derivative and Lemma 2.3, `lem:minkowski` | [`RigidityBubbles.Geometry.GreenMinkowskiArea`](../RigidityBubbles/Geometry/GreenMinkowskiArea.lean), [`RigidityBubbles.Geometry.MinkowskiCurvature`](../RigidityBubbles/Geometry/MinkowskiCurvature.lean), [`RigidityBubbles.Geometry.Minkowski`](../RigidityBubbles/Geometry/Minkowski.lean) |
| Isoperimetric inequality with equality case | [`RigidityBubbles.Geometry.Isoperimetric`](../RigidityBubbles/Geometry/Isoperimetric.lean), [`RigidityBubbles.Geometry.IsoperimetricDomain`](../RigidityBubbles/Geometry/IsoperimetricDomain.lean) |
| The formula for λ, `eq:lambda-global-three` | [`RigidityBubbles.Geometry.PressureFormula`](../RigidityBubbles/Geometry/PressureFormula.lean) |
| Closed curves of constant curvature, the case We = 0 | [`RigidityBubbles.Geometry.ConstantCurvature`](../RigidityBubbles/Geometry/ConstantCurvature.lean) |
| Total curvature, `eq:jumpGB`, `eq:fluxL2` and Proposition 2.1, `prop:globalWe2` | [`RigidityBubbles.Geometry.Preliminary`](../RigidityBubbles/Geometry/Preliminary.lean) |

## §3. Exterior mapping and stationary rigidity

Lemma 3.1 (`lem:exterior-area`) uses compact exterior level sets. Their energies and areas converge to those of the omitted set. For Theorem 1.1 the map is extended to the unit circle with two derivatives, and the remaining modules follow the steps of the paper’s proof.

| Role | Modules |
| --- | --- |
| Jordan boundary, filled set and normalised exterior map, `eq:exterior-conformal-map` | [`RigidityBubbles.Conformal.Basic`](../RigidityBubbles/Conformal/Basic.lean) |
| Riemann mapping, disc automorphisms and analytic inversion | [`RigidityBubbles.Conformal.RiemannMapping`](../RigidityBubbles/Conformal/RiemannMapping.lean), [`RigidityBubbles.Conformal.UnitDiscShift`](../RigidityBubbles/Conformal/UnitDiscShift.lean), [`RigidityBubbles.Conformal.AnalyticInverse`](../RigidityBubbles/Conformal/AnalyticInverse.lean) |
| Inverted domain and Laurent normalisation at infinity | [`RigidityBubbles.Conformal.ExteriorTopology`](../RigidityBubbles/Conformal/ExteriorTopology.lean), [`RigidityBubbles.Conformal.ExteriorAnalytic`](../RigidityBubbles/Conformal/ExteriorAnalytic.lean) |
| Regular part of the Laurent series and compact exterior levels | [`RigidityBubbles.Conformal.ExteriorAreaProof`](../RigidityBubbles/Conformal/ExteriorAreaProof.lean), [`RigidityBubbles.Conformal.ExteriorLevelSets`](../RigidityBubbles/Conformal/ExteriorLevelSets.lean) |
| Shifted logarithmic kernel and constant potential of the circle measure | [`RigidityBubbles.Conformal.AreaCapacityBridge`](../RigidityBubbles/Conformal/AreaCapacityBridge.lean), [`RigidityBubbles.Conformal.ExteriorLevelPotential`](../RigidityBubbles/Conformal/ExteriorLevelPotential.lean) |
| Compactness of measures, Gaussian approximation and continuity under decreasing intersections | [`RigidityBubbles.Potential.ProbabilityCompactness`](../RigidityBubbles/Potential/ProbabilityCompactness.lean), [`RigidityBubbles.Potential.LogEnergyApproximation`](../RigidityBubbles/Potential/LogEnergyApproximation.lean), [`RigidityBubbles.Potential.LogEnergyContinuity`](../RigidityBubbles/Potential/LogEnergyContinuity.lean) |
| Annular Jacobian, Parseval and the limit at the unit circle | [`RigidityBubbles.Conformal.ExteriorAnnulus`](../RigidityBubbles/Conformal/ExteriorAnnulus.lean), [`RigidityBubbles.Conformal.ExteriorAreaBoundaryLimit`](../RigidityBubbles/Conformal/ExteriorAreaBoundaryLimit.lean) |
| Affine ellipses in the large-radius area comparison | [`RigidityBubbles.Conformal.ExteriorEllipseBasic`](../RigidityBubbles/Conformal/ExteriorEllipseBasic.lean), [`RigidityBubbles.Conformal.ExteriorEllipseTopology`](../RigidityBubbles/Conformal/ExteriorEllipseTopology.lean), [`RigidityBubbles.Conformal.ExteriorAreaAsymptotics`](../RigidityBubbles/Conformal/ExteriorAreaAsymptotics.lean) |
| Level identities, exterior existence and Lemma 3.1 | [`RigidityBubbles.Conformal.ExteriorAreaDecomposition`](../RigidityBubbles/Conformal/ExteriorAreaDecomposition.lean), [`RigidityBubbles.Conformal.Exterior`](../RigidityBubbles/Conformal/Exterior.lean) |
| Uniqueness of the normalised exterior map | [`RigidityBubbles.Conformal.ExteriorUniqueness`](../RigidityBubbles/Conformal/ExteriorUniqueness.lean) |
| The affine case of a vanishing Laurent tail | [`RigidityBubbles.Conformal.AffineExterior`](../RigidityBubbles/Conformal/AffineExterior.lean) |
| Inverse logarithmic potential and extension across a boundary collar | [`RigidityBubbles.Conformal.ExteriorBoundaryPotential`](../RigidityBubbles/Conformal/ExteriorBoundaryPotential.lean), [`RigidityBubbles.Conformal.ExteriorBoundaryExtension`](../RigidityBubbles/Conformal/ExteriorBoundaryExtension.lean) |
| Removable singularities of bounded harmonic functions | [`RigidityBubbles.Analytic.HarmonicRemovable`](../RigidityBubbles/Analytic/HarmonicRemovable.lean) |
| Boundary traces of Φ and Φ′, potential and `eq:conformal-boundary-identities-global-three` | [`RigidityBubbles.Conformal.RigidityBoundary`](../RigidityBubbles/Conformal/RigidityBoundary.lean) |
| Logarithm of Φ′, its phase and the regularity of Φ″ up to the circle | [`RigidityBubbles.Conformal.BoundaryPhase`](../RigidityBubbles/Conformal/BoundaryPhase.lean), [`RigidityBubbles.Conformal.BoundarySmoothness`](../RigidityBubbles/Conformal/BoundarySmoothness.lean) |
| Fourier multiplier Λ and curvature formula, `eq:fourier-frac` and `eq:curvature-conformal-global-three` | [`RigidityBubbles.Analytic.FourierMultiplier`](../RigidityBubbles/Analytic/FourierMultiplier.lean), [`RigidityBubbles.Conformal.BoundaryCurvature`](../RigidityBubbles/Conformal/BoundaryCurvature.lean) |
| Parseval identities on the circle | [`RigidityBubbles.Conformal.BoundaryParseval`](../RigidityBubbles/Conformal/BoundaryParseval.lean) |
| Boundary energy and square root, `eq:boundary-energy-global-three` to `eq:weighted-F-global-three` | [`RigidityBubbles.Conformal.RigidityEnergy`](../RigidityBubbles/Conformal/RigidityEnergy.lean) |
| The gap D_Φ and its estimate, `eq:square-gap-global-three` and `eq:hardy-gap-global-three` | [`RigidityBubbles.Conformal.RigidityGap`](../RigidityBubbles/Conformal/RigidityGap.lean) |
| The final scalar implication for Theorem 1.1 | [`RigidityBubbles.Algebra.WeberThreshold`](../RigidityBubbles/Algebra/WeberThreshold.lean) |

## §4. The Crowdy–Wegmann branches

The collision criterion gives the first pinching parameter, and the argument principle gives univalence before it. The rational map is then turned into a solution of the free-boundary problem.

| Role | Modules |
| --- | --- |
| Rational map, derivative and divided difference, `eq:CW-map` | [`RigidityBubbles.Branches.Basic`](../RigidityBubbles/Branches/Basic.lean), [`RigidityBubbles.Branches.Collision`](../RigidityBubbles/Branches/Collision.lean) |
| Chebyshev extrema and scalar pinching bound, `eq:CW-pinch-parameter` | [`RigidityBubbles.Branches.Threshold`](../RigidityBubbles/Branches/Threshold.lean), [`RigidityBubbles.Branches.PinchThreshold`](../RigidityBubbles/Branches/PinchThreshold.lean) |
| Collision criterion and both boundary cases, `eq:CW-pinching-criterion` | [`RigidityBubbles.Branches.CircleCollision`](../RigidityBubbles/Branches/CircleCollision.lean), [`RigidityBubbles.Branches.BoundaryCollision`](../RigidityBubbles/Branches/BoundaryCollision.lean) |
| Argument principle and univalence from the boundary values | [`RigidityBubbles.Analytic.ArgumentPrinciple`](../RigidityBubbles/Analytic/ArgumentPrinciple.lean), [`RigidityBubbles.Conformal.BoundaryCorrespondence`](../RigidityBubbles/Conformal/BoundaryCorrespondence.lean) |
| Lemma 4.1, `lem:CW-univalence` | [`RigidityBubbles.Branches.Univalence`](../RigidityBubbles/Branches/Univalence.lean) |
| The test parameter and the range on each interval, `eq:CW-large-Weber-test-point` | [`RigidityBubbles.Branches.TestThreshold`](../RigidityBubbles/Branches/TestThreshold.lean), [`RigidityBubbles.Branches.WeberRange`](../RigidityBubbles/Branches/WeberRange.lean) |
| Regular map, Laurent coefficients and area, `eq:CW-area-factor` | [`RigidityBubbles.Branches.BranchExterior`](../RigidityBubbles/Branches/BranchExterior.lean), [`RigidityBubbles.Branches.BranchArea`](../RigidityBubbles/Branches/BranchArea.lean) |
| Inverse arc length, outward normal and signed curvature | [`RigidityBubbles.Branches.BranchArclength`](../RigidityBubbles/Branches/BranchArclength.lean), [`RigidityBubbles.Branches.BranchNormal`](../RigidityBubbles/Branches/BranchNormal.lean), [`RigidityBubbles.Branches.BranchCurvature`](../RigidityBubbles/Branches/BranchCurvature.lean) |
| Jordan region, jump equation and construction of a solution | [`RigidityBubbles.Branches.BranchRegion`](../RigidityBubbles/Branches/BranchRegion.lean), [`RigidityBubbles.Branches.BranchJump`](../RigidityBubbles/Branches/BranchJump.lean), [`RigidityBubbles.Branches.BranchSolution`](../RigidityBubbles/Branches/BranchSolution.lean) |
| Two radii, rotational symmetry and Proposition 4.2, `prop:CW-large-Weber` | [`RigidityBubbles.Branches.BranchNoncircle`](../RigidityBubbles/Branches/BranchNoncircle.lean), [`RigidityBubbles.Branches.Existence`](../RigidityBubbles/Branches/Existence.lean) |
| Expansion at the bifurcation point and initial directions | [`RigidityBubbles.Branches.Bifurcation`](../RigidityBubbles/Branches/Bifurcation.lean) |
| Noncircular solutions near three and sharpness of Theorem 1.1 | [`RigidityBubbles.Branches.NearThree`](../RigidityBubbles/Branches/NearThree.lean) |

## §5. The variational threshold

The perimeter identity below holds for rectifiable Jordan boundaries. The final comparison restricts to convex competitors and exhibits an energy decrease along small ellipses when the Weber number exceeds three.

| Role | Modules |
| --- | --- |
| Lemma 5.2, `lem:unit-area-capacity` | [`RigidityBubbles.Conformal.CapacityBound`](../RigidityBubbles/Conformal/CapacityBound.lean) |
| Coefficient function and the area norm identity | [`RigidityBubbles.Conformal.HardyCoefficients`](../RigidityBubbles/Conformal/HardyCoefficients.lean) |
| Small crosscuts and injectivity of the circle extension | [`RigidityBubbles.Conformal.ShortCrosscut`](../RigidityBubbles/Conformal/ShortCrosscut.lean), [`RigidityBubbles.Conformal.JordanCrosscut`](../RigidityBubbles/Conformal/JordanCrosscut.lean), [`RigidityBubbles.Conformal.JordanInjection`](../RigidityBubbles/Conformal/JordanInjection.lean) |
| Carathéodory extension | [`RigidityBubbles.Conformal.HardyBoundary`](../RigidityBubbles/Conformal/HardyBoundary.lean) |
| Functions with boundary values of bounded variation, and the reciprocal map in Lemma 5.3 | [`RigidityBubbles.Conformal.HardyPoisson`](../RigidityBubbles/Conformal/HardyPoisson.lean), [`RigidityBubbles.Conformal.HardyReciprocal`](../RigidityBubbles/Conformal/HardyReciprocal.lean) |
| L¹ boundary values and absolute continuity | [`RigidityBubbles.Conformal.HardyTrace`](../RigidityBubbles/Conformal/HardyTrace.lean) |
| Flux supremum and Lemma 5.3, `lem:perimeter-hardy` | [`RigidityBubbles.Conformal.HardyPerimeter`](../RigidityBubbles/Conformal/HardyPerimeter.lean), [`RigidityBubbles.Conformal.Hardy`](../RigidityBubbles/Conformal/Hardy.lean) |
| Equality of perimeter and Hausdorff length | [`RigidityBubbles.Conformal.BoundaryLength`](../RigidityBubbles/Conformal/BoundaryLength.lean) |
| Hardy and Bergman definitions, including real exponents | [`RigidityBubbles.Analytic.Basic`](../RigidityBubbles/Analytic/Basic.lean), [`RigidityBubbles.Analytic.HardyGeneral`](../RigidityBubbles/Analytic/HardyGeneral.lean) |
| Taylor series and analytic square roots | [`RigidityBubbles.Analytic.DiskSeries`](../RigidityBubbles/Analytic/DiskSeries.lean), [`RigidityBubbles.Analytic.LocalRoots`](../RigidityBubbles/Analytic/LocalRoots.lean), [`RigidityBubbles.Analytic.SquareRoot`](../RigidityBubbles/Analytic/SquareRoot.lean) |
| Series operations and the product factorisation of the quadratic quotient | [`RigidityBubbles.Analytic.Series`](../RigidityBubbles/Analytic/Series.lean), [`RigidityBubbles.Analytic.HardyProduct`](../RigidityBubbles/Analytic/HardyProduct.lean) |
| Coefficient sums and normalisations | [`RigidityBubbles.Analytic.CoefficientBasics`](../RigidityBubbles/Analytic/CoefficientBasics.lean), [`RigidityBubbles.Analytic.CoefficientNorms`](../RigidityBubbles/Analytic/CoefficientNorms.lean) |
| Angular and area integrals, then the radial limits | [`RigidityBubbles.Analytic.CoefficientIntegral`](../RigidityBubbles/Analytic/CoefficientIntegral.lean), [`RigidityBubbles.Analytic.BergmanIntegral`](../RigidityBubbles/Analytic/BergmanIntegral.lean), [`RigidityBubbles.Analytic.CoefficientLimits`](../RigidityBubbles/Analytic/CoefficientLimits.lean) |
| Removing the low modes and identifying the norms | [`RigidityBubbles.Analytic.CoefficientTail`](../RigidityBubbles/Analytic/CoefficientTail.lean), [`RigidityBubbles.Analytic.Coefficients`](../RigidityBubbles/Analytic/Coefficients.lean) |
| Burbea’s product inequality with its equality case | [`RigidityBubbles.Analytic.Convolution`](../RigidityBubbles/Analytic/Convolution.lean), [`RigidityBubbles.Analytic.BurbeaProduct`](../RigidityBubbles/Analytic/BurbeaProduct.lean) |
| Lemma 5.4, `lem:hardy-bergman-estimate` | [`RigidityBubbles.Analytic.HardyBergman`](../RigidityBubbles/Analytic/HardyBergman.lean) |
| Proposition 5.1, `prop:critical-three` | [`RigidityBubbles.Variational.PerimeterCapacity`](../RigidityBubbles/Variational/PerimeterCapacity.lean) |
| Scalar logarithmic comparison | [`RigidityBubbles.Algebra.LogCapacityBound`](../RigidityBubbles/Algebra/LogCapacityBound.lean) |
| Lemma 5.5, `lem:critical-three-log`, and Proposition 5.6, `prop:disk-minimiser-up-to-three` | [`RigidityBubbles.Variational.LogBound`](../RigidityBubbles/Variational/LogBound.lean), [`RigidityBubbles.Variational.Minimality`](../RigidityBubbles/Variational/Minimality.lean) |
| Area preservation, admissibility and the two-term exterior map | [`RigidityBubbles.Variational.EllipseMap`](../RigidityBubbles/Variational/EllipseMap.lean), [`RigidityBubbles.Variational.EllipseGeometry`](../RigidityBubbles/Variational/EllipseGeometry.lean), [`RigidityBubbles.Variational.EllipseCapacity`](../RigidityBubbles/Variational/EllipseCapacity.lean) |
| Perimeter integral `eq:P-integral` and expansions | [`RigidityBubbles.Variational.EllipsePerimeter`](../RigidityBubbles/Variational/EllipsePerimeter.lean), [`RigidityBubbles.Variational.EllipseExpansion`](../RigidityBubbles/Variational/EllipseExpansion.lean) |
| Proposition 5.7, `prop:localvar` | [`RigidityBubbles.Variational.Ellipses`](../RigidityBubbles/Variational/Ellipses.lean) |

## Planar topology for §§3–5

The separation argument identifies the bounded side of a Jordan boundary. The grid construction supplies the simple connectedness needed after inversion.

| Role | Modules |
| --- | --- |
| Arcs, counting, Brouwer and Jordan separation | [`RigidityBubbles.Topology.JordanArcs`](../RigidityBubbles/Topology/JordanArcs.lean), [`RigidityBubbles.Topology.JordanCounting`](../RigidityBubbles/Topology/JordanCounting.lean), [`RigidityBubbles.Topology.JordanBrouwer`](../RigidityBubbles/Topology/JordanBrouwer.lean), [`RigidityBubbles.Topology.JordanCurve`](../RigidityBubbles/Topology/JordanCurve.lean) |
| Connected components, their frontiers, and the bounded and unbounded component | [`RigidityBubbles.Topology.JordanSeparation`](../RigidityBubbles/Topology/JordanSeparation.lean), [`RigidityBubbles.Topology.JordanFrontier`](../RigidityBubbles/Topology/JordanFrontier.lean), [`RigidityBubbles.Topology.JordanRegions`](../RigidityBubbles/Topology/JordanRegions.lean) |
| Removing one point from a planar domain | [`RigidityBubbles.Topology.PuncturedPlaneDomain`](../RigidityBubbles/Topology/PuncturedPlaneDomain.lean), [`RigidityBubbles.Topology.PuncturedDomainSeparation`](../RigidityBubbles/Topology/PuncturedDomainSeparation.lean) |
| Loop contraction and gluing over a rectangular grid | [`RigidityBubbles.Topology.PlanarContraction`](../RigidityBubbles/Topology/PlanarContraction.lean), [`RigidityBubbles.Topology.PlanarGrid`](../RigidityBubbles/Topology/PlanarGrid.lean) |
| Coordinate cells, edges and vertices | [`RigidityBubbles.Topology.PlanarGridCoordinates`](../RigidityBubbles/Topology/PlanarGridCoordinates.lean), [`RigidityBubbles.Topology.GridEdges`](../RigidityBubbles/Topology/GridEdges.lean) |
| Three-sided retractions and incidences | [`RigidityBubbles.Topology.GridOpenings`](../RigidityBubbles/Topology/GridOpenings.lean), [`RigidityBubbles.Topology.GridIncidence`](../RigidityBubbles/Topology/GridIncidence.lean), [`RigidityBubbles.Topology.GridFacing`](../RigidityBubbles/Topology/GridFacing.lean) |
| Concrete grid construction and transport | [`RigidityBubbles.Topology.GridConstruction`](../RigidityBubbles/Topology/GridConstruction.lean), [`RigidityBubbles.Topology.RectangularGrid`](../RigidityBubbles/Topology/RectangularGrid.lean), [`RigidityBubbles.Topology.GridTransport`](../RigidityBubbles/Topology/GridTransport.lean) |
| Fine mesh and simple connectedness | [`RigidityBubbles.Topology.GridCompactWitness`](../RigidityBubbles/Topology/GridCompactWitness.lean), [`RigidityBubbles.Topology.PlanarGridSimplyConnected`](../RigidityBubbles/Topology/PlanarGridSimplyConnected.lean) |

## Signed area and length for §2

These sources supply the Stieltjes integral, winding number and Green area theorem used in the geometric argument. The module names keep the structure of the sources, from which only the declarations used here are retained.

| Role | Modules |
| --- | --- |
| Planar coordinates | [`RigidityBubbles.Geometry.Green.Geometry.Plane`](../RigidityBubbles/Geometry/Green/Geometry/Plane.lean) |
| Bounded variation | [`RigidityBubbles.Geometry.Green.Analysis.BoundedVariation`](../RigidityBubbles/Geometry/Green/Analysis/BoundedVariation.lean) |
| Stieltjes integrals and Riemann sums | [`RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Integral`](../RigidityBubbles/Geometry/Green/Analysis/Stieltjes/Integral.lean), [`RigidityBubbles.Geometry.Green.Analysis.Stieltjes.RiemannSums`](../RigidityBubbles/Geometry/Green/Analysis/Stieltjes/RiemannSums.lean), [`RigidityBubbles.Geometry.Green.Analysis.Stieltjes.Continuous`](../RigidityBubbles/Geometry/Green/Analysis/Stieltjes/Continuous.lean) |
| Absolute continuity and densities | [`RigidityBubbles.Geometry.Green.Analysis.Stieltjes.AbsoluteContinuity`](../RigidityBubbles/Geometry/Green/Analysis/Stieltjes/AbsoluteContinuity.lean), [`RigidityBubbles.Geometry.Green.Analysis.Stieltjes.DensityIntegration`](../RigidityBubbles/Geometry/Green/Analysis/Stieltjes/DensityIntegration.lean) |
| Curve area, null range and chain rule | [`RigidityBubbles.Geometry.Green.Curve.Area`](../RigidityBubbles/Geometry/Green/Curve/Area.lean), [`RigidityBubbles.Geometry.Green.Curve.NullRange`](../RigidityBubbles/Geometry/Green/Curve/NullRange.lean), [`RigidityBubbles.Geometry.Green.Curve.StieltjesChainRule`](../RigidityBubbles/Geometry/Green/Curve/StieltjesChainRule.lean) |
| Jordan domain and separation | [`RigidityBubbles.Geometry.Green.Curve.Jordan.Basic`](../RigidityBubbles/Geometry/Green/Curve/Jordan/Basic.lean), [`RigidityBubbles.Geometry.Green.Curve.Jordan.Separation`](../RigidityBubbles/Geometry/Green/Curve/Jordan/Separation.lean) |
| Winding kernels and lifts | [`RigidityBubbles.Geometry.Green.Curve.Jordan.WindingKernel`](../RigidityBubbles/Geometry/Green/Curve/Jordan/WindingKernel.lean), [`RigidityBubbles.Geometry.Green.Curve.Jordan.WindingLifts`](../RigidityBubbles/Geometry/Green/Curve/Jordan/WindingLifts.lean) |
| Winding and local constancy | [`RigidityBubbles.Geometry.Green.Curve.Jordan.Winding`](../RigidityBubbles/Geometry/Green/Curve/Jordan/Winding.lean), [`RigidityBubbles.Geometry.Green.Curve.Jordan.WindingLocalConstancy`](../RigidityBubbles/Geometry/Green/Curve/Jordan/WindingLocalConstancy.lean) |
| Orientation and signed area | [`RigidityBubbles.Geometry.Green.Curve.Jordan.Orientation`](../RigidityBubbles/Geometry/Green/Curve/Jordan/Orientation.lean), [`RigidityBubbles.Geometry.Green.Curve.Jordan.SignedArea`](../RigidityBubbles/Geometry/Green/Curve/Jordan/SignedArea.lean) |
| Classical Green formula | [`RigidityBubbles.Geometry.Green.Classical.Area`](../RigidityBubbles/Geometry/Green/Classical/Area.lean) |
| Bounded variation and interval partitions | [`RigidityBubbles.Geometry.Green.ForMathlib.BoundedVariation`](../RigidityBubbles/Geometry/Green/ForMathlib/BoundedVariation.lean), [`RigidityBubbles.Geometry.Green.ForMathlib.Order.IntervalPartition`](../RigidityBubbles/Geometry/Green/ForMathlib/Order/IntervalPartition.lean) |
| Complex disc integrals | [`RigidityBubbles.Geometry.Green.ForMathlib.Analysis.Complex.DiskIntegral`](../RigidityBubbles/Geometry/Green/ForMathlib/Analysis/Complex/DiskIntegral.lean) |
| Angle lifts and arctangent | [`RigidityBubbles.Geometry.Green.ForMathlib.Analysis.SpecialFunctions.AngleLift`](../RigidityBubbles/Geometry/Green/ForMathlib/Analysis/SpecialFunctions/AngleLift.lean), [`RigidityBubbles.Geometry.Green.ForMathlib.Analysis.SpecialFunctions.Arctan`](../RigidityBubbles/Geometry/Green/ForMathlib/Analysis/SpecialFunctions/Arctan.lean) |
| Angles and ordered intervals | [`RigidityBubbles.Geometry.Green.ForMathlib.Topology.Angle`](../RigidityBubbles/Geometry/Green/ForMathlib/Topology/Angle.lean), [`RigidityBubbles.Geometry.Green.ForMathlib.Topology.Order.Interval`](../RigidityBubbles/Geometry/Green/ForMathlib/Topology/Order/Interval.lean) |
| Arc length | [`RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.Hausdorff.Arclength`](../RigidityBubbles/Geometry/Green/ForMathlib/MeasureTheory/Hausdorff/Arclength.lean) |
| Stieltjes transport and densities of vector measures | [`RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.StieltjesDensity`](../RigidityBubbles/Geometry/Green/ForMathlib/MeasureTheory/StieltjesDensity.lean), [`RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.StieltjesTransport`](../RigidityBubbles/Geometry/Green/ForMathlib/MeasureTheory/StieltjesTransport.lean), [`RigidityBubbles.Geometry.Green.ForMathlib.MeasureTheory.VectorMeasure.WithDensity`](../RigidityBubbles/Geometry/Green/ForMathlib/MeasureTheory/VectorMeasure/WithDensity.lean) |

## Loop isoperimetry for §§2–3

Proposition 2.1 and Theorem 1.1 use the loop inequality and its equality case. The winding modules determine the orientation of the boundary curve.

| Role | Modules |
| --- | --- |
| Plane, loops and area | [`RigidityBubbles.Geometry.Winding.Analysis.Planar`](../RigidityBubbles/Geometry/Winding/Analysis/Planar.lean), [`RigidityBubbles.Geometry.Winding.Analysis.Loop`](../RigidityBubbles/Geometry/Winding/Analysis/Loop.lean), [`RigidityBubbles.Geometry.Winding.Analysis.Area`](../RigidityBubbles/Geometry/Winding/Analysis/Area.lean) |
| Wirtinger inequality and completion of the square | [`RigidityBubbles.Geometry.Winding.Analysis.Wirtinger`](../RigidityBubbles/Geometry/Winding/Analysis/Wirtinger.lean), [`RigidityBubbles.Geometry.Winding.Analysis.CompletionSquare`](../RigidityBubbles/Geometry/Winding/Analysis/CompletionSquare.lean) |
| Rotation equation and circular images | [`RigidityBubbles.Geometry.Winding.Analysis.Rotation`](../RigidityBubbles/Geometry/Winding/Analysis/Rotation.lean), [`RigidityBubbles.Geometry.Winding.Analysis.RotationalODE`](../RigidityBubbles/Geometry/Winding/Analysis/RotationalODE.lean), [`RigidityBubbles.Geometry.Winding.Analysis.CircularImage`](../RigidityBubbles/Geometry/Winding/Analysis/CircularImage.lean) |
| Regular points, changes of argument and winding | [`RigidityBubbles.Geometry.Winding.Topology.RegularPoint`](../RigidityBubbles/Geometry/Winding/Topology/RegularPoint.lean), [`RigidityBubbles.Geometry.Winding.Topology.ArgumentJump`](../RigidityBubbles/Geometry/Winding/Topology/ArgumentJump.lean), [`RigidityBubbles.Geometry.Winding.Topology.NormalWindingJump`](../RigidityBubbles/Geometry/Winding/Topology/NormalWindingJump.lean), [`RigidityBubbles.Geometry.Winding.Topology.Orientation`](../RigidityBubbles/Geometry/Winding/Topology/Orientation.lean) |
| Stieltjes densities | [`RigidityBubbles.Geometry.Winding.StieltjesDensity`](../RigidityBubbles/Geometry/Winding/StieltjesDensity.lean) |
| The Euclidean plane of the winding modules | [`RigidityBubbles.Geometry.Winding.Statement`](../RigidityBubbles/Geometry/Winding/Statement.lean) |
