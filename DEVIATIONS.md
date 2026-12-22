# Deviations from the paper

This document compares Lukas Niebel’s *Global rigidity of two-dimensional bubbles*, [Arch. Ration. Mech. Anal. 250, 104 (2026)](https://doi.org/10.1007/s00205-026-02262-9), in the version [arXiv:2510.17557v3](https://arxiv.org/abs/2510.17557v3), with its Lean formalisation. [CORRESPONDENCE.md](CORRESPONDENCE.md) gives the status and location of each result.

## Overview

All fifteen numbered results are proved, and the proofs follow the paper’s arguments. The differences are of four kinds.

1. **Formulation.** Boundary data of a solution are given in arc length, almost everywhere (A1). Energy, capacity, norms and perimeter take extended values first (A2–A4). Lemma 3.1 states the filled domain of the preceding paragraph as a hypothesis (C3.1). The converse at the beginning of §4 is stated for maps which are analytic across the unit circle (C4.2b).
2. **Cited theorems.** Mathlib does not contain most of the theorems which the paper cites. They are proved here in the form that is needed. For the regularity up to the boundary (C3.2) and the total curvature of the free boundary (C2.1) the proof uses the jump condition or the conformal map and is not the one in the literature. The others are the capacity and area formulas for exterior maps (C3.1a), the theorems on rectifiable boundaries (C5.3a), Burbea’s product inequality (C5.4), the area and boundary law of the Crowdy–Wegmann maps (C4.2b), the exterior mapping theorem (E1, E2), the isoperimetric inequality (E6) and planar topology (E3, E4).
3. **Form of an argument.** The divergence theorem in the exterior is used in its complex form (C2.2).
4. **Scope.** Remarks 2.4, 4.3 and 5.8 and the background in part D are not formalised.

No statement of the paper turned out to be false. Two places needed a detail that the text leaves to the reader: the hypothesis of Lemma 3.1 read in isolation (C3.1), and the bounded component of the complement in the argument principle of Lemma 4.1 (C4.1).

## How to read an entry

**Paper** identifies the source statement or argument. **Lean** identifies the declarations and the mathematical choice made there. **Effect** says what changes: the form of the statement, the scope, or the proof. *Same route* means that the steps of the paper’s proof are carried out in the paper’s order. *Cited fact proved* means that the paper refers to the literature at this point and the proof here is self-contained. A result marked **not formalised** has no proof here.

The correspondence tables use the same stable identifiers as these entries. Letter suffixes distinguish arguments from statements under the same printed number. Paths are relative to the folder [RigidityBubbles](RigidityBubbles) unless a file at the repository root is specified. The main namespace is `RigidityBubbles`. 

## A. Standing conventions and modelling choices

### A0. Source and review

**Paper** The LaTeX labels and printed numbers refer to arXiv:2510.17557v3. The formalisation was carried out on a source file whose SHA-256 digest, 29d553205f0648c188a7bc37263e20f9676b5c7ed065f8ff3964e13ae5fe9d33, equals that of the arXiv v3 source. The development records are omitted from the release.

**Lean** The formalisation was done by AI agents (Codex, Claude and Antigravity) under the supervision of Lukas Niebel, with attributed source ports listed in part E. Lukas Niebel reviewed the formal statement. Independent AI reviews checked the statements and their core definitions against the manuscript.

**Effect** Process choice. No external peer review is claimed.

### A1. Boundary data at initial regularity · (1.2) `eq:ofbvp`

**Paper** A closed C¹,¹ Jordan curve encloses area π. The stream function is harmonic in the exterior, vanishes on the curve and differs from log ‖x‖ by a bounded term at infinity. The paper writes the curvature jump law on the curve without specifying an initial trace convention.

**Lean** `JordanInterior` and `BubbleSolution` in `Geometry/Basic.lean` use the complex plane with Lebesgue area. The curve is periodic, simple on a half-open period and parametrised by arc length with Lipschitz tangent. Short rays in the right normal direction enter the exterior. The potential is C² there, with zero sum of coordinate second derivatives and a uniform bound on ψ − log ‖z‖ at infinity. Values of the ambient function off the exterior do not enter the trace. The zero trace is continuous from outside. The tangent equation τ′ = −κn, the outward quotient limit ψ(γ(s) + rn(s))/r as r decreases to zero, and the jump law hold almost everywhere in arc length.

**Effect** Different form. Theorems about solutions refer to this interpretation. `BubbleSolution.harmonicAt_exterior` in `Geometry/PohozaevProof.lean` and `rigidity_pullback_normal_derivative` in `Conformal/RigidityBoundary.lean` connect the coordinate equation and quotient to the analytic proof. No general equivalence with other weak notions of solution is claimed.

### A2. Logarithmic energy and capacity · §1, before (1.3) `eq:infconvF`

**Paper** The energy is the infimum of the double integral of −log ‖x−y‖ over probability measures with full mass on E. Capacity is exp(−I(E)).

**Lean** In `Potential/Basic.lean`, `energyScale` gives R = max(1, diam E) on nonempty compact sets. `shiftedLogKernel` is log(R/‖x−y‖) for distinct points of E and +∞ on the diagonal. `measureLogEnergy` subtracts log R once from the iterated nonnegative integral. `logEnergy` takes the infimum over `supportedProbabilities` and `logCapacity` uses the extended exponential. At zero Weber number `bubbleFunctional` in `Potential/Perimeter.lean` returns perimeter directly.

**Effect** Different form. Unit total mass accounts for the single shift. `shiftedLogPairIntegral_eq_prod` and `measureLogEnergy_eq_signed` in `Potential/SignedEnergy.lean` prove the product-integral and signed-kernel identities, including the case of atoms. `logEnergy_finite_of_capacity` and `bubbleFunctional_eq_real_of_finite` in `Potential/FiniteEnergy.lean` recover the finite real formulas on the sets used in §5, using the bounds of Proposition 5.1. E9 records a separate proof of finiteness for arbitrary positive-area compact sets.

### A3. Analytic norms and domains · §5, (5.1)–(5.3)

**Paper** Hardy means use normalised angular measure and the Bergman integral uses planar measure divided by π. Functions are defined on the open unit disc.

**Lean** `hardyH1`, `hardyH2Sq` and `bergmanA2Sq` in `Analytic/Basic.lean` take extended nonnegative values. Membership includes analyticity and finiteness. `hardyNormReal` and `hardyPowerReal_nat` in `Analytic/HardyGeneral.lean` cover real exponents and identify the natural powers. `quadraticQuotient` assigns q″(0)/2 at zero. Analyticity and equality concern the disc even though the functions have type `ℂ → ℂ`.

**Effect** Different form. Finiteness accompanies the real norm estimates. The equality case q = 0 imposes no restriction outside the disc.

### A4. Two uses of perimeter · §2 `sec:global` and §5 `sec:var`

**Paper** The solution perimeter is L = ℋ¹(S). The functional uses the perimeter of E.

**Lean** `boundaryIntegral` in `Geometry/Integrals.lean` integrates over one period of the unit-speed curve. For arbitrary competitors `deGiorgiPerimeter` in `Potential/Perimeter.lean` takes the supremum of divergence integrals over compactly supported C¹ vector fields with norm at most one. For the conformal boundary trace, `exterior_perimeter_eq_boundary_speed` in `Conformal/HardyPerimeter.lean` and `exterior_boundary_velocity` in `Conformal/HardyTrace.lean` identify perimeter and total variation with the same speed integral.

**Effect** Different form. `FilledRectifiableJordanSet.deGiorgiPerimeter_eq_hausdorffMeasure` in `Conformal/BoundaryLength.lean` identifies the supremum with the Hausdorff length of the frontier for every filled rectifiable Jordan set. C2.3 gives the corresponding identification of the unit-speed period.

## B. The main theorems, clause by clause

### B1. Standalone Challenge · Theorems 1.1 `thm:globalWe3` and 1.2 `thm:exact-threshold`

**Paper** The two results are stated separately.

**Lean** `RigidityBubblesChallenge.rigidity_bubbles_main` in the root file `Challenge.lean` states their conjunction using its own copies of the definitions and only Mathlib imports. The file deliberately leaves that theorem unproved. `ChallengeStatement/Statement.lean` reproduces the independent definitions. In `ChallengeStatement/Main.lean`, `ChallengeStatement.globalRigidity_iff` transports the two structures field by field and `ChallengeStatement.exactVariationalThreshold_iff` holds by reduction. The root `Solution.lean` uses `ChallengeStatement.rigidity_bubbles_main` to supply the joint proof.

**Effect** Different form. The transfer is a theorem in the library. The solution imports that proof independently of the challenge placeholder.

### B2. Solution quantifier · Theorem 1.1 `thm:globalWe3`

**Paper** The implication applies to every solution of (1.2), including Weber number zero.

**Lean** `GlobalRigidity` in `Main.lean` quantifies over `BubbleSolution` from `Geometry/Basic.lean` with A1. The exterior map, derivative trace and arc coordinate are constructed inside `global_rigidity_holds` in `MainTheorem.lean`.

**Effect** Different form. No convexity, symmetry, proximity to a circle, choice of centre or additional boundary regularity enters as a hypothesis.

### B3. Noncircularity and the strict bound · Theorem 1.1 `thm:globalWe3`

**Paper** If S is not a circle then We > 3.

**Lean** `IsCircle` in `Main.lean` asks for equality of the boundary image with a metric sphere of arbitrary centre and positive radius. `global_rigidity_holds` in `MainTheorem.lean` concludes `3 < b.weber` under the negation of this predicate.

**Effect** Same implication. `BubbleSolution.radius_eq_one` in `Geometry/TranslatedCircle.lean` separately proves that the area condition forces the radius to be one.

### B4. Parameter and competitors · Theorem 1.2 `thm:exact-threshold`, (1.3) `eq:infconvF`

**Paper** The unit disc is the unique minimiser up to translation among compact convex sets of area π if and only if 0 ≤ We ≤ 3. Section 1 sets We ≥ 0.

**Lean** `ExactVariationalThreshold` in `Variational/Basic.lean` places `0 ≤ We` before the equivalence. `ConvexAdmissible` requires compactness, real convexity and volume π. `ConvexAdmissible.toJordanAreaAdmissible` in `Variational/ConvexJordan.lean` proves the boundary hypothesis used in §5.

**Effect** Different form. The equivalence has the paper’s parameter domain. It makes no claim for negative coefficients.

### B5. Minimality, uniqueness and failure above three · Theorem 1.2 `thm:exact-threshold`

**Paper** Translations of the unit disc exhaust the minimisers in the stated range. Above three a better competitor exists.

**Lean** `UniqueDiskMinimiser` in `Variational/Basic.lean` combines comparison with every admissible set and the implication from equality to being a closed unit ball. `disk_minimiser` in `Variational/Minimality.lean` proves both directions of the equality criterion for admissible Jordan sets. `exact_variational_threshold_holds` in `Variational/Threshold.lean` applies that result and, above three, contradicts minimality with the ellipse at half the radius of the interval in Proposition 5.7.

**Effect** Same threshold and uniqueness class. `translated_unit_disk_admissible` in `Geometry/TranslatedCircle.lean` and `bubbleFunctional_add` in `Potential/Translation.lean` verify the translation class. Above three the proof gives a strictly lower value without needing existence of a minimiser.

## C. Section by section

### §1. Introduction

#### Statements

##### C1.1. The circular examples · after (1.2) `eq:ofbvp`

**Paper** Every unit circle centred at x₀ gives a solution with pressure 1 − We/2.

**Lean** `circular_solution_exists` in `Geometry/Circle.lean` constructs a solution centred at zero for every We ≥ 0. `translated_circular_solution_exists` in `Geometry/TranslatedCircle.lean` supplies the example for an arbitrary centre and explicitly records the boundary, potential, curvature, normal derivative and pressure.

**Effect** Additional explicit witnesses. The construction establishes non-vacuity of the trace model at every nonnegative Weber number.

#### Arguments

##### C1.2. Convex competitors · Theorem 1.2 `thm:exact-threshold`, proof in §5

**Paper** The proof uses the rectifiability of the Jordan boundary of a planar convex body of positive area.

**Lean** `ConvexAdmissible.toJordanAreaAdmissible` in `Variational/ConvexJordan.lean` moves an interior point to the origin and uses a gauge homeomorphism from the disc onto the body. Its Lipschitz bound on the circle gives finite Hausdorff length.

**Effect** Cited fact proved, for area π. The last step uses Propositions 5.6 and 5.7 as in the paper. The proof of Theorem 1.1 is compared under §3.

##### C1.3. From the Euler equations to (1.1) and (1.2) · §1, before (1.1) `eq:hollowvortex`

**Paper** For a stationary bubble with irrotational outer flow, the stream function with U = ∇⊥ψ solves (1.1). The logarithmic asymptotics are imposed, Bernoulli's law gives the jump equation, and (1.1) is nondimensionalised to (1.2) with We = ρα²/(σR).

**Lean** `StationaryBubbleFlow` in `Euler/Model.lean` records the stationary problem in the conventions of A1: C¹ velocity and pressure in the fluid, velocity continuous up to the interface, ρ(U·∇)U + ∇P = 0, ∇·U = 0, curl U = 0, U·n = 0 on the interface, −P = σκ as a limit from the fluid almost everywhere, and U = αx⊥/|x|² + o(1/|x|) at infinity. `StationaryBubbleFlow.exists_stream_function` in `Euler/StreamFunction.lean` constructs ψ with ∇⊥ψ = U. `StationaryBubbleFlow.toHollowVortex` in `Euler/HollowVortex.lean` proves (1.1) (`HollowVortexSolution`) with Bernoulli's law. `HollowVortexSolution.nondimensionalise` and `StationaryBubbleFlow.toBubbleSolution` in `Euler/Nondimensional.lean` give a `BubbleSolution` of (1.2) with the stated Weber number.

**Effect** Additional formal derivation. The paper introduces ψ directly; Lean proves its existence on the non-simply-connected fluid domain. The conjugate velocity is holomorphic; pulled back by the exterior conformal map, ζ·conj(U(Φ(ζ)))·Φ′(ζ) is bounded, tends to −iα, and has zero real part on |ζ| = 1 by U·n = 0, so by the maximum principle it equals −iα (`StationaryBubbleFlow.pullback_velocity`). Hence the flux of U around the bubble vanishes as a consequence of the kinematic condition, and ψ = α log|Φ⁻¹|. The far field is imposed on the velocity, as the paper imposes it on ψ; the relation of α to the total circulation 2πα is not stated separately.

### §2. Pohozaev and geometric identities · `sec:global`

#### Statements

##### C2.3. Boundary integrals and period · Lemmas 2.2 and 2.3 `lem:pohozaev`, `lem:minkowski`

**Paper** The integrals use dℋ¹. The right side of the second Minkowski identity is the perimeter of the interior.

**Lean** `pohozaev_identity` in `Geometry/Pohozaev.lean` uses `boundaryFluxIntegral`. `minkowski_identities` in `Geometry/Minkowski.lean` uses `boundaryIntegral` and returns 2π and the period of the curve. Both integrals are defined in `Geometry/Integrals.lean`.

**Effect** Different form under A1 and A4. `JordanInterior.arclength_map_eq_hausdorffMeasure` in `Geometry/ArclengthMeasure.lean` shows that the curve pushes Lebesgue measure on [0,L) to ℋ¹ restricted to the boundary. `JordanInterior.hausdorffMeasure_frontier_eq_length` there identifies L with the total length.

#### Arguments

##### C2.1. The preliminary threshold · Proposition 2.1 `prop:globalWe2`, (2.2), (2.3), (2.6), (2.7)

**Paper** For We = 0 the curvature is constant, and a Jordan curve of constant curvature is a circle. For We > 0 the proof combines the flux identity (2.2), the integrated jump condition (2.3) with the Gauss–Bonnet theorem, the formula (2.6) for λ, the second flux identity (2.7), the Cauchy–Schwarz inequality and the isoperimetric inequality.

**Lean** `preliminary_global_rigidity` in `Geometry/Preliminary.lean` has the same steps. `BubbleSolution.isCircle_of_weber_eq_zero` there is the case We = 0 and applies `JordanInterior.isCircle_of_constant_curvature` in `Geometry/ConstantCurvature.lean`. For We > 0 the steps are `BubbleSolution.normal_flux` in `Geometry/ExteriorFlux.lean` for (2.2), `BubbleSolution.total_curvature` and `BubbleSolution.integrated_jump` for (2.3), `BubbleSolution.pressure_formula` in `Geometry/PressureFormula.lean` for (2.6), and `BubbleSolution.second_flux`, `BubbleSolution.flux_cauchy_schwarz` and `preliminary_gap_factorisation` for (2.7) and the final display. `BubbleSolution.two_pi_lt_length` in `Geometry/IsoperimetricDomain.lean` is the strict isoperimetric inequality.

**Effect** Same route. The Gauss–Bonnet theorem for closed plane curves is a cited fact and is not in Mathlib. `BubbleSolution.total_curvature` proves ∫κ = 2π for the free boundary: in the exterior conformal angle, curvature times boundary speed is one plus the derivative of a periodic function, the phase of Φ′ (`rigidity_phase_curvature` in `Conformal/BoundaryPhase.lean`). Theorem 1.1 is not used.

##### C2.2. The divergence theorem in the exterior · Lemma 2.2 `lem:pohozaev`, (2.1), (2.2), (2.4), (2.5)

**Paper** The Fourier expansion of ψ at infinity gives the far field (2.1). The divergence theorem on the exterior truncated at a large circle gives (2.2) and, for the divergence-free Pohozaev field X, Lemma 2.2. The flux of X at infinity is π, and its flux through S is computed from ∇ψ = (∂ₙψ)n.

**Lean** `pohozaevField` and `pohozaev_field_divergence` in `Geometry/PohozaevField.lean` are (2.4) and (2.5) in every dimension. `BubbleSolution.far_field_derivatives` in `Geometry/ExteriorFlux.lean` is (2.1). It is obtained from the removable singularity of the rescaled gradient after inversion (`BubbleSolution.pohozaev_remainder_partial_decay` in `Geometry/PohozaevAnalytic.lean`). The divergence theorem is used in its complex form: for a planar field which is free of divergence and curl, the conjugate field is holomorphic and the flux through a curve is the imaginary part of its line integral. For 2X this holomorphic function is z(ψₓ − iψᵧ)² (`mul_partial_sq_eq_star_pohozaevField`). `JordanInterior.pohozaev_offset_flux_limit` in `Geometry/ExteriorFlux.lean` states that a holomorphic function with far field 1/z + O(|z|⁻²) has flux 2π through S. `pohozaev_field_normal_flux` computes the integrand on S. `BubbleSolution.pohozaev_flux` in `Geometry/Pohozaev.lean` combines them.

**Effect** Same argument in complex form. The contribution 2π of the pole 1/z is the flux through the large circle in the limit, which for X is the paper’s π. The rest of the function has a primitive (`JordanInterior.pohozaev_primitive_sub_pole` in `Geometry/PohozaevPrimitive.lean`) and contributes nothing. The curve S is approached from the exterior, with the boundary values of ∇ψ from E8, since the smoothness of S is not an input (C3.2).

##### C2.3a. Orientation and regularity · Lemma 2.3 `lem:minkowski`

**Paper** The first identity is the divergence theorem for the position field. The second follows by integrating the derivative 1 − κ(γ·n) of γ·γ′ over a period.

**Lean** `JordanInterior.minkowski_area_identity` in `Geometry/GreenMinkowskiArea.lean` applies the divergence theorem to the position field in the form of Green’s area formula (E5). `JordanInterior.green_positive_orientation` in `Geometry/GreenOrientationBridge.lean` proves that the curve is positively oriented if its right normal points outwards. `minkowski_curvature_identity` in `Geometry/MinkowskiCurvature.lean` integrates the derivative of γ·γ′, which exists almost everywhere, using the absolute continuity of this function.

**Effect** Same route. The orientation and the regularity needed for a C¹,¹ curve are proved explicitly.

### §3. Global rigidity · `sec:globalWe3`

#### Statements

##### C3.1. The omitted set · Lemma 3.1 `lem:exterior-area`, (3.1)–(3.2)

**Paper** The paragraph defining (3.1) takes E to be the closure of a bounded Jordan domain. The lemma says that E is compact with rectifiable Jordan boundary and refers back to (3.1). The boundary condition alone would also allow just the curve. For the unit circle alone the area is zero, and the full complement is disconnected.

**Lean** `FilledRectifiableJordanSet` in `Conformal/Basic.lean` requires compactness, equality with the closure of the interior, a connected interior and rectifiable Jordan boundary. `exterior_area` in `Conformal/Exterior.lean` takes this condition and an `ExteriorMap`, and includes summability of the weighted squares. `JordanAreaAdmissible.toFilledRectifiableJordanSet` in `Geometry/JordanFill.lean` proves filling for the positive-area competitors of §5.

**Effect** The filled-set hypothesis makes the preceding context explicit. It is narrower than the isolated boundary wording. No filling assumption is added to the main theorems. The underlying `exteriorMap_gronwall_area` in `Conformal/ExteriorAreaDecomposition.lean` even works with compactness and an exterior map alone.

#### Arguments

##### C3.1a. Capacity and area on exterior levels · Lemma 3.1 `lem:exterior-area`

**Paper** The proof cites the literature for c = cap(E) and for the area computation in the proof of Grönwall’s theorem.

**Lean** For r > 1 let E_r be the compact set omitted by the image of |ζ| > r. `exteriorLevel_const_shiftedPotential` in `Conformal/ExteriorLevelPotential.lean` shows with Jensen’s formula that the image of the circle measure has constant potential −log(cr) on E_r. `exteriorMap_logEnergy` in `Conformal/ExteriorAreaDecomposition.lean` concludes I(E_r) = −log(cr) and lets r decrease to one. For the area, `exteriorLevel_area_identity` in that file integrates |Φ′|² over annuli with Parseval’s identity. `exteriorLevel_area_asymptotic` in `Conformal/ExteriorAreaAsymptotics.lean` fixes the additive constant by comparison with ellipses at large radius, and `gronwall_area_boundary_limit` in `Conformal/ExteriorAreaBoundaryLimit.lean` takes the limit r → 1.

**Effect** Cited facts proved. No extension of Φ to the unit circle is assumed. The energy argument uses E7.

##### C3.2. The conformal map on the boundary · Theorem 1.1 `thm:globalWe3`, (3.3) `eq:conformal-boundary-identities-global-three`

**Paper** The free boundary is smooth by a theorem of Koch, Leoni and Morini, and Φ extends smoothly with nonzero derivative to the unit circle by the Kellogg–Warschawski theorem. The bounded harmonic function ψ∘Φ − log|ζ| has a removable singularity after inversion and vanishes by the maximum principle. This gives (3.3).

**Lean** `rigidity_pullback_potential` in `Conformal/RigidityBoundary.lean` is the paper’s argument for ψ∘Φ = log|ζ|, with `harmonic_removable_singularity` in `Analytic/HarmonicRemovable.lean`. `rigidity_arc_coordinate_exists`, `rigidity_arc_speed_mean` and `rigidity_pullback_normal_derivative` in the same file give the two identities (3.3). The two regularity theorems are replaced by direct proofs of the regularity that the argument needs. First, `rigidity_exterior_trace_exists` extends Φ and Φ′ continuously to the circle, with Φ′ ≠ 0 there. It uses tangent discs of the C¹,¹ curve and the Poisson formula (E8). Second, the jump condition expresses the derivative of the phase of Φ′ through |Φ′|. Parseval’s identity for difference quotients turns this into Σ n|ℓₙ| < ∞ for the Taylor coefficients ℓₙ of the logarithm of Φ′(1/z) (`rigidity_summable_degree` in `Conformal/BoundarySmoothness.lean`), so Φ″ extends continuously to the circle as well (`RigidityLogarithm.second_derivative_tendsto` in `Conformal/BoundaryCurvature.lean`).

**Effect** Same route for the potential. The two cited regularity theorems are not formalised (D3). Two derivatives of Φ up to the circle suffice for every later step. The second identity of (3.3) holds for almost every t, because the normal derivative of a solution is given almost everywhere (A1).

##### C3.3. Curvature, boundary energy and square root · Theorem 1.1 `thm:globalWe3`, (3.4)–(3.8)

**Paper** The function G(z) = Φ′(1/z) has an analytic logarithm L with L(0) = log c. With the Fourier multiplier Λ the curvature of the conformal parametrisation is (3.5). Inserted into the jump condition, multiplied by |Φ′|² and averaged, it gives (3.6). The square root F = exp(L/2) has F(0) = √c and no linear coefficient, and Parseval’s identity gives (3.7) and (3.8).

**Lean** `rigidity_logarithm_data` in `Conformal/BoundaryCurvature.lean` constructs L with L(0) = log c. `fourierLambda` in `Analytic/FourierMultiplier.lean` is Λ, and `fourierLambda_angleMode` is (3.4). In `Conformal/BoundaryCurvature.lean`, `RigidityLogarithm.second_derivative_curve` is the formula for γ″/γ′, `RigidityLogarithm.lambda_log_speed` that for Λ log|Φ′|, `rigidity_curvature_formula` is (3.5) and `rigidity_jump_conformal` the jump condition in the conformal coordinate. In `Conformal/RigidityEnergy.lean`, `rigidity_boundary_energy` is (3.6), `rigidity_square_root_series` constructs F, `rigidity_perimeter_parseval` is (3.7) and `rigidity_weighted_parseval` is (3.8).

**Effect** Same route. `fourierLambda` is defined by the Fourier series with coefficients multiplied by |k| and is evaluated on absolutely convergent series, which C3.2 provides. The curvature identities hold for almost every t, because the curvature of a solution is given almost everywhere (A1).

##### C3.4. The gap D_Φ and the conclusion · Theorem 1.1 `thm:globalWe3`, (3.9)–(3.11)

**Paper** Subtracting the area identity from Parseval’s identity for Φ′ gives (3.9). The gap D_Φ vanishes if and only if Φ′ is constant, which means that S is a unit circle. Cauchy’s inequality gives (3.10). Division by D_Φ > 0 gives (3.11), and the isoperimetric inequality concludes.

**Lean** `rigiditySquaredSpeedGap` in `Conformal/RigidityEnergy.lean` is D_Φ. In `Conformal/RigidityGap.lean`, `rigidity_gap_laurent_sum` and `rigidity_gap_term_eq_convolution` give (3.9), `rigidity_gap_eq_zero_iff_const` and `rigidity_gap_eq_zero_iff_circle` the two equivalences, `rigidity_gap_positive` the sign, and `rigidity_gap_term_le` and `rigidity_gap_majorant_sum` the estimate (3.10). `global_rigidity_holds` in `MainTheorem.lean` divides by D_Φ, proves (3.11) and applies `BubbleSolution.two_pi_lt_length` in `Geometry/IsoperimetricDomain.lean`.

**Effect** Same route.

### §4. The Crowdy–Wegmann branches · `sec:cw`

#### Statements

##### C4.2. The branch witness · Proposition 4.2 `prop:CW-large-Weber`

**Paper** For every We ≥ 10 there exists a noncircular Crowdy–Wegmann bubble of area π with this Weber number.

**Lean** `large_weber_solution` in `Branches/Existence.lean` gives a `BubbleSolution` with the stated Weber number and noncircular boundary, together with m ≥ 2 and 0 < b < bₘ∗ such that `branchWeber m b = We` and the boundary is the image of the unit circle under `normalisedBranchMap m b`. The two formulas are in `Branches/Basic.lean`.

**Effect** Stronger form. The branch and the parameter, which the paper chooses in the proof, are part of the statement. `cw_branch_solution` in `Branches/BranchSolution.lean` records the potential and the constant λ of the branch solution as well.

#### Arguments

##### C4.1. The argument principle · Lemma 4.1 `lem:CW-univalence`, (4.6), (4.7)

**Paper** The factorisation (4.6) and the criterion (4.7) show that the boundary trace is injective before bₘ∗ and that two boundary points collide at bₘ∗. There are no poles or critical points in the closed exterior, and Φ(ζ) = ζ + O(|ζ|¹⁻ᵐ). By the argument principle Φ maps the exterior disc conformally onto the unbounded component of the complement of its boundary curve.

**Lean** `crowdyWegmann_sub_eq_collision_numerator` in `Branches/Collision.lean` and `branch_collision_numerator_on_circle` in `Branches/CircleCollision.lean` give (4.6). `branch_pinch_equation_of_circle_collision` and `branch_circle_collision_of_pinch_equation` in `Branches/CircleCollision.lean` are the two directions of (4.7). `crowdyWegmann_circle_inj_of_lt_threshold` and `crowdyWegmann_circle_collision_at_threshold` in `Branches/BoundaryCollision.lean` are the statements about the boundary trace. `argument_principle` in `Analytic/ArgumentPrinciple.lean` counts zeros in a disc. `exterior_univalent_of_boundary` in `Conformal/BoundaryCorrespondence.lean` applies it to the equation Φ(ζ) = w after inversion. `crowdyWegmann_bijOn_unbounded_component` and `crowdy_wegmann_univalent` in `Branches/Univalence.lean` state the conclusions.

**Effect** Same route, with one detail added. The number of solutions of Φ(ζ) = w in |ζ| > 1 is constant on each component of the complement of the boundary curve. It is one on the unbounded component. The paper does not comment on the bounded component, where it has to be zero. This holds if Φ omits some value. Here the omitted value is zero: Φ(ζ) = 0 means ζᵐ = −b(m+1)²/(m−1), and `branchThreshold_le` in `Branches/Univalence.lean` shows bₘ∗ ≤ (m−1)/(m+1)², because at b = (m−1)/(m+1)² the m roots of ζᵐ = −1 are all mapped to zero.

##### C4.2a. The test parameter · Proposition 4.2 `prop:CW-large-Weber`, (4.8)–(4.9)

**Paper** The trigonometric form (4.8) and the equation for a stationary point reduce Mₘ ≤ 3(m+1) for m ≥ 4 to a quadratic inequality in sin²θ with negative discriminant. Hence bₘ∗ ≥ (3−√5)/(2(m+1)) > 1/(3(m+1)) = b₀. For m ≥ 10 the value Weₘ(b₀)² is (4.9) and is less than m², because the coefficients of Q(n+10) are positive. Continuity gives all values in [m, m+1).

**Lean** In `Branches/TestThreshold.lean`, `branchD_trig` is (4.8), `branchD_stationary` and `branchD_stationary_sq` are the condition at a maximiser and the elimination of cos mθ and sin mθ, `branchD_quadratic_pos` is the quadratic inequality, `branchMaximum_le_three` the bound for Mₘ, and `branchThreshold_ge` and `branch_test_lt_threshold` the bounds for bₘ∗. In `Branches/WeberRange.lean`, `branchWeber_test_sq` is (4.9), `branch_test_polynomial_pos` is Q > 0, `branchWeber_test_lt` is Weₘ(b₀) < m, `branchWeber_continuousAt` the continuity and `branchWeber_cover` the covering of [10, ∞).

**Effect** Same route. `branch_test_polynomial_pos` holds for real arguments x ≥ 10 instead of integers.

##### C4.2b. The branch solutions · §4 before Lemma 4.1, (4.1)–(4.3)

**Paper** A map which is univalent in |ζ| > 1, extends C²-smoothly to the unit circle with nonzero derivative and has injective boundary trace gives a solution of (1.2) if the enclosed area is π and the jump condition holds. For the maps (4.1) the paper takes the area (4.2) and the boundary law with (4.3) from Wegmann and Crowdy.

**Lean** `cw_solution_of_jump` in `Branches/BranchSolution.lean` is the general statement, for maps which satisfy `CWRegular` in `Branches/BranchExterior.lean`: analytic at every point of |ζ| ≥ 1, with nonzero derivative, and injective on |ζ| ≥ 1. `crowdyWegmannExteriorMap` in `Branches/BranchExterior.lean` is the map (4.1) with its Laurent expansion. `crowdyWegmann_area` in `Branches/BranchArea.lean` proves (4.2) with Lemma 3.1, and `branchArea_pos` there deduces 𝔞ₘ(b) > 0 for 0 ≤ b < bₘ∗. `CWRegular.tangent_deriv` in `Branches/BranchCurvature.lean` and `CWRegular.normal_approach` in `Branches/BranchNormal.lean` give the curvature and the normal derivative, and `cw_jump` in `Branches/BranchJump.lean` the jump condition with the explicit constant `cwPressure`. `branchWeber_pos` there shows Weₘ(b) > 0. `cw_branch_solution` in `Branches/BranchSolution.lean` is the resulting solution for all m ≥ 2 and 0 ≤ b < bₘ∗.

**Effect** The facts cited for the branches are proved, without further hypotheses. The general statement `cw_solution_of_jump` is narrower than the paper’s: it assumes an analytic continuation across the circle in place of a C² extension. The maps (4.1) have this property, so nothing changes for the branches. In `CWRegular` the injectivity on |ζ| > 1 and on |ζ| = 1 is stated jointly.

##### C4.2c. The branch curves are not circles · Proposition 4.2 `prop:CW-large-Weber`

**Paper** The curves with b > 0 are called noncircular without proof.

**Lean** `cw_not_circle` in `Branches/BranchNoncircle.lean`. The curve is invariant under the rotation by 2π/m, so the centre of a circle would be zero. The points with ζᵐ = 1 and ζᵐ = −1 have images of different modulus.

**Effect** Additional argument, for all m ≥ 2 and 0 < b < bₘ∗.

##### C4.3. Initial branch directions · after (4.3) `eq:CW-normalised-Weber-number`

**Paper** Expanding (4.3), in agreement with a formula of Wegmann and Crowdy, shows that the branches with m = 2, 3, 4 initially move towards larger Weber numbers and those with m ≥ 5 towards smaller ones. In particular We₂(b) = 3 + 60b² + O(b⁴).

**Lean** `branchWeber_expansion` in `Branches/Bifurcation.lean` proves Weₘ(b) = (m+1) + sₘb² + O(b⁴) as b → 0 with sₘ = `branchSlope m` = 2m(m+1)(4m − m² + 1)/(m − 1). `branchWeber_two_expansion` is the case m = 2. `branchSlope_pos` and `branchSlope_neg` give the signs, and `branchWeber_initially_increases` and `branchWeber_initially_decreases` the directions for small nonzero b.

**Effect** Same statement and route. The coefficient sₘ is written out for every m. The expansion is the first-order Taylor expansion in b² of an analytic function (`branchWeberSq_analyticAt`, `branchWeberSq_hasDerivAt`).

##### C4.4. Sharpness of Theorem 1.1 · abstract and §1, after Theorem 1.1

**Paper** The two-fold Crowdy–Wegmann branch contains noncircular solutions with We > 3 arbitrarily close to 3. In §4 this follows from We₂(b) = 3 + 60b² + O(b⁴).

**Lean** `noncircular_solutions_near_three` in `Branches/NearThree.lean` gives δ > 0 such that every We ∈ (3, 3 + δ) is the Weber number of a noncircular `BubbleSolution` on the two-fold branch. It uses the expansion (C4.3), continuity and We₂(0) = 3. `noncircular_solution_weber_near_three` is the statement in the abstract. `noncircular_weber_isGLB` combines it with Theorem 1.1: three is the greatest lower bound of the Weber numbers of noncircular solutions.

**Effect** Same route, stronger conclusion. The file also evaluates b₂∗ = 1/9 (`branchThreshold_two`).

### §5. Variational problem · `sec:var`

#### Statements

##### C5.1. The admissible class and finite quantities · Proposition 5.1 `prop:critical-three`

**Paper** The estimate and its equality case apply to compact sets of area π with rectifiable Jordan boundary.

**Lean** `JordanAreaAdmissible` in `Variational/Admissible.lean` requires exactly these conditions, using `RectifiableJordanBoundary` from `Conformal/Basic.lean`. `perimeter_capacity_estimate` in `Variational/PerimeterCapacity.lean` first supplies positive finite capacity and finite perimeter, then the real inequality and the characterisation of equality by translated unit discs.

**Effect** Stronger explicit conclusion about finiteness. Lemmas 5.2 and 5.5 and Proposition 5.6 use the same class.

##### C5.3. Filled sets and coefficient data · Lemma 5.3 `lem:perimeter-hardy`, (5.1)–(5.2)

**Paper** Assume the hypotheses of Proposition 5.1 and that zero lies in the interior. Define q by the differentiated Laurent series.

**Lean** `perimeter_hardy` in `Conformal/Hardy.lean` takes a filled set of area π containing zero in its interior and an exterior map. It includes summability, analyticity, Hardy and Bergman membership and finite perimeter alongside the identities. `JordanAreaAdmissible.toFilledRectifiableJordanSet` in `Geometry/JordanFill.lean` and `exteriorMap_exists` in `Conformal/Exterior.lean` supply the geometric inputs.

**Effect** Different form. The explicit inputs are available under the paper’s hypotheses. The powers of z start at two and the positive Laurent indices start at one.

#### Arguments

##### C5.1a. Translation and equality · Proposition 5.1 `prop:critical-three`

**Paper** Translate an interior point to zero, solve the scalar inequality for M and use q = 0 to identify the equality case.

**Lean** In `Variational/PerimeterCapacity.lean`, `perimeter_add` proves the translation invariance of the perimeter, and the private lemma `perimeter_hardy_translated` applies Lemma 5.3 to the translated set. The private lemma `perimeter_capacity_scalar` solves the scalar inequality as in the paper. `ExteriorMap.closedBall_of_coeff_zero` in `Conformal/AffineExterior.lean` identifies the disc from the affine exterior map. `logCapacity_unit_disk` and `deGiorgiPerimeter_unit_disk` in `Variational/PerimeterCapacity.lean` give the converse.

**Effect** Same route. The translation invariance and the values for discs are proved.

##### C5.3a. Boundary values and H¹ · Lemma 5.3 `lem:perimeter-hardy`

**Paper** Φ extends to the boundary by Carathéodory’s theorem. With f(z) = 1/Φ(1/z) and h(z) = zΦ(1/z) one has c(1−q) = h²f′. The function f maps the disc onto a Jordan domain with rectifiable boundary, so f′ ∈ H¹ by Theorem 3.12 in Duren’s book, and h is bounded, so 1−q ∈ H¹. The boundary map is absolutely continuous by Theorem 3.11 there, with derivative given by the radial boundary values.

**Lean** `exterior_jordan_extension` in `Conformal/HardyBoundary.lean` is Carathéodory’s theorem in this setting, proved with short crosscuts. In `Conformal/HardyReciprocal.lean`, `exterior_reciprocal_factor` constructs f and h with c(1−q) = h²f′, and `exterior_hardy_of_boundary_variation` concludes 1−q ∈ H¹. The theorem of Duren is `memHardyH1_deriv_of_boundedVariation` in `Conformal/HardyPoisson.lean`: a function which is analytic in the disc, continuous on its closure and of bounded variation on the circle has derivative in H¹. In `Conformal/HardyTrace.lean`, `exterior_tangent_L1_limit` gives the boundary values of Φ′ as a strong L¹ limit along circles, and `exterior_boundary_velocity` shows that the boundary parametrisation is absolutely continuous with this derivative.

**Effect** Same route, cited facts proved. The boundary values of 1−q are obtained as an L¹ limit and not as pointwise radial limits. Since 1−q has no zeros it has a square root in H², and Parseval’s identity gives the limit in L² of the square root. The theorem on radial limits of arbitrary Hardy functions is not needed (D5).

##### C5.3b. The perimeter of E · Lemma 5.3 `lem:perimeter-hardy`, (5.2)

**Paper** The perimeter is the integral of the speed of the boundary parametrisation.

**Lean** The perimeter in the functional is De Giorgi’s (A4). In `Conformal/HardyPerimeter.lean`, `exteriorLevel_integral_divergence_eq_flux` is the divergence theorem for the levels |ζ| = r > 1, `exterior_integral_divergence_eq_boundary_flux` its limit r → 1, and `exterior_boundary_flux_sup_eq_speed` approximates the unit normal by smooth fields of norm at most one. `exterior_perimeter_eq_boundary_speed` concludes that the perimeter is the integral of the boundary speed.

**Effect** Additional argument for the definition in A4.

##### C5.4. Burbea’s product inequality · Lemma 5.4 `lem:hardy-bergman-estimate`, (5.3)

**Paper** Write g² = 1 − q and g = 1 + z²v. Then q/z² = −(g+1)v. Apply Burbea’s inequality ‖uw‖_A² ≤ ‖u‖_H² ‖w‖_H² to the factors g+1 and v. In the case of equality both are multiples of one kernel 1/(1 − ζ̄z), and the vanishing linear coefficient of g+1 gives ζ = 0 and v = 0.

**Lean** `hardy_bergman_estimate` in `Analytic/HardyBergman.lean` has the same steps. `burbea_product_le` and `burbea_product_eq` in `Analytic/BurbeaProduct.lean` are the inequality and its equality case for two nonzero functions.

**Effect** Same route, cited fact proved. Burbea’s theorem covers more general products. Here it is proved for two factors in H², from the Cauchy–Schwarz inequality for the Taylor coefficients in each degree (`weightedCoeffSqSum_convolution_le` and `weightedCoeffSqSum_convolution_eq_geometric` in `Analytic/Convolution.lean`).

##### C5.5. Logarithmic comparison · Lemma 5.5 `lem:critical-three-log`

**Paper** The derivative of F(c) = √(5c²−1) − c − 1 − (3/2) log c is factored with a positive cubic polynomial. Equality forces c = 1 and P = 2π, hence equality in Proposition 5.1.

**Lean** In `Algebra/LogCapacityBound.lean`, `deriv_logCapacityDefect_eq` is the factorisation, `logCapacityCubic_pos` the sign of the cubic factor and `log_capacity_scalar_bound` the scalar inequality with its equality case. `perimeter_capacity_log` in `Variational/LogBound.lean` deduces the lemma.

**Effect** Same route.

##### C5.6. Minimality of the disc · Proposition 5.6 `prop:disk-minimiser-up-to-three`

**Paper** The functional is split as (P − 3π log c) + (3−We)π log c and estimated with Lemmas 5.5 and 5.2. The perimeter and the capacity of the unit disc are taken from the literature.

**Lean** `disk_minimiser` in `Variational/Minimality.lean` uses the same splitting. `bubbleFunctional_unit_disk` there computes the value 2π from `logCapacity_unit_disk` and `deGiorgiPerimeter_unit_disk` in `Variational/PerimeterCapacity.lean`.

**Effect** Same route. The hypothesis 0 ≤ We is not needed, so the statement assumes only We ≤ 3. The equality case is stated as an equivalence.

##### C5.7. Expansions for ellipses · Proposition 5.7 `prop:localvar`, (5.4) `eq:P-integral`

**Paper** The capacity of the ellipse is taken from a table. The expansions of log cosh t and of the perimeter integral (5.4) give the expansion of the functional.

**Lean** `logCapacity_ellipse` in `Variational/EllipseCapacity.lean` computes the capacity with Lemma 3.1 and the explicit exterior map `ellipseExteriorMap`. `deGiorgiPerimeter_ellipse` in `Variational/EllipsePerimeter.lean` is (5.4). In `Variational/EllipseExpansion.lean`, `log_cosh_expansion`, `ellipse_perimeter_expansion` and `ellipse_energy_expansion` are the three expansions with their O(t⁴) remainders. `ellipse_lowers_energy` in `Variational/Ellipses.lean` concludes.

**Effect** Same route, cited fact proved.

## D. Material not formalised

### D1. Physical and variational background · §1, (1.1) `eq:hollowvortex`

**Paper** The introduction describes the moving Euler system, Bernoulli’s law, circulation and the dimensional scaling. It discusses the Hadamard variation, the unrestricted two-disc example, earlier work and local rigidity.

**Lean** The stationary problem, Bernoulli's law and the scaling are formalised (C1.3). `bubbleFunctional` in `Potential/Perimeter.lean` defines the variational problem directly.

**Effect** Not formalised: the time-dependent free-boundary system and its stationary reduction, the identification of 2πα with the circulation as a separate statement, the Euler–Lagrange (Hadamard) identification, the ill-posedness without the geometric constraint and the implicit-function argument for local rigidity. The two main theorems have separate proofs.

### D2. Remark 2.4 · §2 `sec:global`

**Paper** Remark 2.4, without a LaTeX label, observes that the estimate of Proposition 2.1 uses only the sharp constants in the isoperimetric and Cauchy–Schwarz inequalities.

**Lean** No declaration. The two inequalities are `JordanInterior.area_le_length_sq` in `Geometry/IsoperimetricDomain.lean` and `BubbleSolution.flux_cauchy_schwarz` in `Geometry/Preliminary.lean`.

**Effect** Not formalised. The remark comments on a proof and makes no mathematical claim of its own.

### D3. Smoothness of the free boundary · §2 `sec:global` and §3 `sec:globalWe3`

**Paper** Every solution has a smooth boundary by the theorem of Koch, Leoni and Morini, and the conformal map is smooth up to the boundary by the Kellogg–Warschawski theorem.

**Lean** For every solution, Φ, Φ′ and Φ″ extend continuously to the unit circle, with Φ′ ≠ 0 there (C3.2).

**Effect** Not formalised: smoothness of all orders of S and of Φ, and the two theorems in their general form. The paper uses the smoothness only inside the proofs of Proposition 2.1 and Theorem 1.1, and these proofs need only the derivatives listed here.

### D4. Remark 4.3 · §4 `sec:cw`, Remark 4.3 `rem:noncircular`

**Paper** Remark 4.3 describes a Mathematica investigation suggesting that the branches cover all We > 3 except possibly two intervals with endpoints near 8.183, 8.375 and 9, 9.069.

**Lean** The expansion and initial directions (C4.3) and the noncircular solutions near three (C4.4) are formalised. `branchWeber_cover` covers We ≥ 10.

**Effect** Not formalised, by decision of the author: neither the coverage of 3 < We < 10 outside the two intervals nor the existence of gaps. The claim is numerical evidence; a rigorous version would need certified bounds on bₘ∗ and Weₘ for m = 2, …, 9.

### D5. General Hardy space theory and Remark 5.8 · §5 `sec:var`

**Paper** Section 5 recalls that functions in Hᵖ have radial limits almost everywhere. Remark 5.8, without a LaTeX label, asks about minimisers and other critical sets above three and reports numerical shapes.

**Lean** The boundary values needed for Lemma 5.3 are obtained as in C5.3a.

**Effect** Not formalised: the theorem on radial limits for general Hardy functions, and Burbea’s inequality beyond two factors in H² (C5.4). Remark 5.8 is not formalised, by decision of the author: its open problems have no proof, and its numerical shapes are observations.

### D6. Choice of parametrisation · (1.2) `eq:ofbvp`

**Paper** Section 1 starts with a C¹,¹ Jordan curve and §2 chooses a positively oriented arc-length parametrisation.

**Lean** `JordanInterior` in `Geometry/Basic.lean` takes the oriented unit-speed parametrisation as data. `JordanInterior.greenInterior_eq` in `Geometry/GreenDomainBridge.lean` identifies the bounded Jordan component. `rigidity_arc_ae` in `Conformal/RigidityBoundary.lean` transfers the a.e. assumptions used in the proof.

**Effect** Not formalised in full generality. The proof starts with this standard representation and A1. It does not construct it from every regular parametrisation or prove a general invariance theorem for alternative trace conventions. C2.3 gives the measure identity for the chosen parametrisation.

## E. Material added by the formalisation

### E1. Riemann mapping · (3.1) `eq:exterior-conformal-map`

**Paper** Invoke the exterior Riemann mapping theorem.

**Lean** `riemann_mapping` in `Conformal/RiemannMapping.lean` exposes the disc mapping theorem for a proper open simply connected domain with a chosen point. This file and `Conformal/UnitDiscShift.lean` adapt the attributed Mathlib source from PR 33505.

**Effect** Additional infrastructure. The source is in the project. Mathlib remains the only direct Lake dependency.

### E2. The exterior normalisation · (3.1) `eq:exterior-conformal-map`

**Paper** The map fixes infinity and has positive leading coefficient c.

**Lean** `exteriorMap_exists` in `Conformal/Exterior.lean` inverts about an interior point, adds zero and applies E1. In `Conformal/ExteriorAnalytic.lean`, `exists_disk_bijOn_positive_deriv` rotates the disc coordinate. `exists_analytic_exterior_regular_part` removes the pole and `exists_disk_taylor_tail` supplies the Laurent coefficients.

**Effect** Cited fact proved. `ExteriorMap` in `Conformal/Basic.lean` stores a bijection on the finite exterior and a convergent Laurent expansion. Its existence is proved independently of the capacity and area identities. `exteriorMap_laurent_tail_bound` in `Conformal/ExteriorLevelSets.lean` bounds the remainder in Φ(ζ)/c after ζ + β₀ + β₁/ζ by C/‖ζ‖² for ‖ζ‖ ≥ 2. This is stronger than the leading-coefficient limit Φ(ζ)/ζ → c needed in (3.1).

### E3. Jordan separation and filling · (3.1), Proposition 5.1 `prop:critical-three`

**Paper** The exposition uses the two complementary regions of a Jordan curve and passes to the filled set in the positive-area case.

**Lean** `jordan_curve_periodic_two_regions` in `Topology/JordanSeparation.lean` adapts the attributed JordanPick proof in `Topology/JordanCurve.lean`. `jordan_periodic_component_frontier` in `Topology/JordanFrontier.lean` identifies the frontier. `planar_volume_zero_of_finite_length` in `Geometry/JordanFill.lean` excludes boundary-only sets of positive area. `JordanInterior.filled_rectifiable_closure` in `Geometry/FilledClosure.lean` handles the solution domain using its outward rays.

**Effect** Additional infrastructure. These arguments justify both uses of the filled-set condition in C3.1.

### E4. Simple connectedness by finite grids · (3.1) `eq:exterior-conformal-map`

**Paper** The exterior mapping theorem incorporates the needed planar topology.

**Lean** `simplyConnected_of_bounded_connected_complement_grid` in `Topology/PlanarGridSimplyConnected.lean` constructs a fine rectangular grid around a compact loop. `grid_contract_loop` in `Topology/PlanarGrid.lean` uses retractions across cells, ordered using connectedness of the complement, to transport a contraction into the domain.

**Effect** Additional infrastructure. The proof constructs the grid used for the inverted domain, without a grid hypothesis in the exterior mapping theorem.

### E5. Green’s theorem and winding · Lemmas 2.2 `lem:pohozaev` and 2.3 `lem:minkowski`

**Paper** The normal is oriented out of the bubble. The area proof invokes the divergence theorem.

**Lean** The attributed MovingSofa port supplies `Green.curveArea_eq_jordanInterior_area` in `Geometry/Green/Curve/Jordan/SignedArea.lean`. The winding arguments use attributed sources from the repository kim-em/isoperimetric. `Winding.regular_simple_loop_normal_crosscut` in `Geometry/GreenNormalCrosscut.lean` and `JordanInterior.green_positive_orientation` in `Geometry/GreenOrientationBridge.lean` relate the crossing sign to the exterior normal.

**Effect** Additional infrastructure. The sign is proved for the solution curve and used in the area and contour arguments.

### E6. Sharp isoperimetry · Theorem 1.1 `thm:globalWe3`

**Paper** The area constraint implies L ≥ 2π with equality only for a circle.

**Lean** `Winding.ACLoop.signedArea_le_energy` in `Geometry/Isoperimetric.lean` combines completion of the square with Wirtinger’s inequality. `JordanInterior.area_le_length_sq` and `JordanInterior.circle_of_area_equality` in `Geometry/IsoperimetricDomain.lean` transfer the inequality and rotational equality case to the unit-speed model.

**Effect** Cited fact proved for C¹,¹ Jordan curves. `BubbleSolution.two_pi_lt_length` there is the strict inequality for a noncircle, which Proposition 2.1 and Theorem 1.1 use.

### E7. Comparing singular energies · Lemma 3.1 `lem:exterior-area`

**Paper** The capacity identification is cited.

**Lean** `shiftedLogKernel_iSup_truncations` and `shiftedLogPairIntegral_comparison` in `Potential/LogEnergyApproximation.lean` use bounded truncations and Gaussian convolution. `measureLogEnergy_restrict_scale` there shows that increasing the compact set does not change the energy of a probability supported by the smaller one. `supportedProbabilities_isCompact` in `Potential/ProbabilityCompactness.lean` and `measureLogEnergy_lowerSemicontinuous` in `Potential/LogEnergyContinuity.lean` yield `logEnergy_iInter_of_isCompact` for decreasing compact sets.

**Effect** Additional infrastructure. The constant-potential comparison and compact limit in C3.1a concern the infimum defined in A2.

### E8. Tangent discs and harmonic estimates · Lemma 2.2 `lem:pohozaev` and Theorem 1.1 `thm:globalWe3`

**Paper** The smooth trace and far-field expansion are available before integration.

**Lean** `JordanInterior.pohozaev_tangent_disks` in `Geometry/PohozaevBoundary.lean` uses uniform chord bounds and a nearest-point argument for the interior side. `rigidity_tangent_disk_gradient_trace` in `Geometry/TangentDiskPoisson.lean` uses the Poisson formula. `BubbleSolution.pohozaev_offset_partial_trace` in `Geometry/PohozaevBoundary.lean` identifies the coefficient by the normal quotient. Separately, `pohozaev_harmonic_disk_partial_bound` in `Geometry/PohozaevAnalytic.lean` uses Cauchy’s estimate for the exponential of an analytic primitive.

**Effect** Additional infrastructure, in place of the smoothness of S (D3). The trace argument applies without convexity.

### E9. Finiteness and translation · §1, (1.3) `eq:infconvF`

**Paper** The logarithmic energy is used on compact sets of positive area. The value of the functional is unchanged by translating a competitor.

**Lean** `area_probability_finite_energy` and `logEnergy_lt_top_of_volume_pos` in `Potential/AreaEnergy.lean` test the normalised area measure and dominate the logarithmic singularity by an integrable inverse radius. `logEnergy_lower_bound` in `Potential/SignedEnergy.lean` gives the other bound. `logEnergy_add`, `logCapacity_add`, `planarArea_add` and `bubbleFunctional_add` in `Potential/Translation.lean` transport the data under translation.

**Effect** Additional infrastructure. The finiteness argument applies without a Jordan hypothesis. Translation invariance covers the extended functional, including its value at We = 0.

### E10. Uniqueness of the exterior map · (3.1) `eq:exterior-conformal-map`

**Paper** The normalised exterior conformal map is unique.

**Lean** `exteriorMap_unique` in `Conformal/ExteriorUniqueness.lean`: two `ExteriorMap`s of the same set agree on the exterior of the unit disc and have the same leading and Laurent coefficients. For maps F and G, k(w) = 1/G⁻¹(F(1/w)) maps the disc into itself with k(0) = 0 and k′(0) = c_G/c_F. The Schwarz lemma and symmetry give c_F = c_G, and the maximum modulus principle applied to k(w)/w gives k = id.

**Effect** Additional result. No hypothesis on the set is needed beyond the existence of the two maps. The other results quantify over an arbitrary exterior map and do not use it.
