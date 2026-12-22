# Deviations from the paper

This document compares Lukas Niebel’s *Global rigidity of two-dimensional bubbles*, [Arch. Ration. Mech. Anal. 250, 104 (2026)](https://doi.org/10.1007/s00205-026-02262-9), in the version [arXiv:2510.17557v3](https://arxiv.org/abs/2510.17557v3), with its Lean formalisation. Both main theorems use the paper’s nonnegative Weber number and area π. The chief question of interpretation is the boundary trace in (1.2). Lemma 3.1 uses the filled domain from the preceding paragraph of the manuscript. [CORRESPONDENCE.md](CORRESPONDENCE.md) gives the status and location of each result.

## How to read an entry

**Paper** identifies the source statement or argument. **Lean** identifies the declarations and the mathematical choice made there. **Effect** distinguishes a change of statement or scope from a change of proof. A different route preserves the stated conclusion. A stronger witness records additional data. A result marked **not formalised** has no independent proof here.

The correspondence tables use the same stable identifiers as these entries. Letter suffixes distinguish arguments from statements under the same printed number. Paths are relative to `RigidityBubbles/` unless a file at the repository root is specified. The main namespace is `RigidityBubbles`. The entries distinguish what the proofs establish from possible extensions to other settings.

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

### B1. Standalone Challenge · Theorems 1.1 `thm:globalWe3` and 1.2 `thm:exact-threshold`

**Paper** The two results are stated separately.

**Lean** `RigidityBubblesChallenge.rigidity_bubbles_main` in the root file `Challenge.lean` states their conjunction using its own copies of the definitions and only Mathlib imports. The file deliberately leaves that theorem unproved. `ChallengeStatement/Statement.lean` reproduces the independent definitions. In `ChallengeStatement/Main.lean`, `ChallengeStatement.globalRigidity_iff` transports the two structures field by field and `ChallengeStatement.exactVariationalThreshold_iff` holds by reduction. The root `Solution.lean` uses `ChallengeStatement.rigidity_bubbles_main` to supply the joint proof.

**Effect** Different form. The transfer is a theorem in the library. The solution imports that proof independently of the challenge placeholder.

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

**Effect** Additional argument for the case of area π. The last step uses Propositions 5.6 and 5.7 as in the paper. The proof of Theorem 1.1 is compared under §3.

##### C1.3. From the Euler equations to (1.1) and (1.2) · §1, before (1.1) `eq:hollowvortex`

**Paper** For a stationary bubble with irrotational outer flow, the stream function with U = ∇⊥ψ solves (1.1). The logarithmic asymptotics are imposed, Bernoulli's law gives the jump equation, and (1.1) is nondimensionalised to (1.2) with We = ρα²/(σR).

**Lean** `StationaryBubbleFlow` in `Euler/Model.lean` records the stationary problem in the conventions of A1: C¹ velocity and pressure in the fluid, velocity continuous up to the interface, ρ(U·∇)U + ∇P = 0, ∇·U = 0, curl U = 0, U·n = 0 on the interface, −P = σκ as a limit from the fluid almost everywhere, and U = αx⊥/|x|² + o(1/|x|) at infinity. `StationaryBubbleFlow.exists_stream_function` in `Euler/StreamFunction.lean` constructs ψ with ∇⊥ψ = U. `StationaryBubbleFlow.toHollowVortex` in `Euler/HollowVortex.lean` proves (1.1) (`HollowVortexSolution`) with Bernoulli's law. `HollowVortexSolution.nondimensionalise` and `StationaryBubbleFlow.toBubbleSolution` in `Euler/Nondimensional.lean` give a `BubbleSolution` of (1.2) with the stated Weber number.

**Effect** Additional formal derivation. The paper introduces ψ directly; Lean proves its existence on the non-simply-connected fluid domain. The conjugate velocity is holomorphic; pulled back by the exterior conformal map, ζ·conj(U(Φ(ζ)))·Φ′(ζ) is bounded, tends to −iα, and has zero real part on |ζ| = 1 by U·n = 0, so by the maximum principle it equals −iα (`StationaryBubbleFlow.pullback_velocity`). Hence the flux of U around the bubble vanishes as a consequence of the kinematic condition, and ψ = α log|Φ⁻¹|. Reason: a period argument for closed forms on the Jordan exterior would need planar topology absent from Mathlib; the conformal map and its boundary trace are already available. The far field is imposed on the velocity, as the paper imposes it on ψ; the relation of α to the total circulation 2πα is not stated separately.

### §2. Pohozaev and geometric identities · `sec:global`

#### Statements

##### C2.3. Boundary integrals and period · Lemmas 2.2 and 2.3 `lem:pohozaev`, `lem:minkowski`

**Paper** The integrals use dℋ¹. The right side of the second Minkowski identity is the perimeter of the interior.

**Lean** `pohozaev_identity` in `Geometry/Pohozaev.lean` uses `boundaryFluxIntegral`. `minkowski_identities` in `Geometry/Minkowski.lean` uses `boundaryIntegral` and returns 2π and the period `b.domain.length`. Both integrals are defined in `Geometry/Integrals.lean`.

**Effect** Different form under A1 and A4. `JordanInterior.arclength_map_eq_hausdorffMeasure` in `Geometry/ArclengthMeasure.lean` shows that the curve pushes Lebesgue measure on [0,L) to ℋ¹ restricted to the boundary. `JordanInterior.hausdorffMeasure_frontier_eq_length` there identifies L with the total length.

#### Arguments

##### C2.1. The preliminary threshold · Proposition 2.1 `prop:globalWe2`

**Paper** The proof treats We = 0 separately. For We > 0 it uses flux, Gauss–Bonnet, pressure, Cauchy–Schwarz and sharp isoperimetry.

**Lean** `preliminary_global_rigidity` in `Geometry/Preliminary.lean` is `preliminary_global_rigidity_direct` in `Geometry/PreliminaryDirect.lean`, which follows the paper: `BubbleSolution.normal_flux` (2.2), `BubbleSolution.total_curvature` and `BubbleSolution.integrated_jump` (2.3), `BubbleSolution.pressure_formula` (2.6) from Lemmas 2.2 and 2.3, `BubbleSolution.second_flux` (2.7), `BubbleSolution.flux_cauchy_schwarz` and `preliminary_gap_factorisation`, and strict isoperimetry. None of these uses Theorem 1.1. `preliminary_global_rigidity_of_global` in `Geometry/Preliminary.lean` keeps the corollary of Theorem 1.1 as a second route.

**Effect** Same route, with two different proofs of auxiliary identities. (a) The flux identity (2.2) and the total curvature ∫κ = 2π are proved by changing variables to the exterior conformal angle: there ∂ₙψ is the reciprocal boundary speed (C3.2), and curvature times speed is one plus the derivative of the periodic phase of Φ′ (C3.3). Reason: the divergence theorem on the region between the curve and a large circle and the rotation index theorem for C¹,¹ curves are not in Mathlib, while the boundary-trace results of C3.2–C3.3 are already proved here. (b) At We = 0 the paper classifies curves of constant curvature; Lean uses the same integrated jump and pressure identities, which give L = 2π and contradict strict isoperimetry. Reason: this avoids a separate ODE argument for constant curvature. The Laurent coefficients, the square root of Φ′ and the gap estimate of Theorem 1.1 are not used.

##### C2.2. Complex stress and offset contours · Lemma 2.2 `lem:pohozaev`, (2.1) `eq:far-field-derivatives`

**Paper** The proof differentiates the expansion at infinity and integrates the divergence-free Pohozaev field over a truncated exterior.

**Lean** `pohozaevStress` in `Geometry/PohozaevAnalytic.lean` is z(ψₓ − iψᵧ)². Inversion and removal of a singularity give a rescaled derivative for ψ − log ‖z‖. Boundedness on a ray and single-valuedness on a circle eliminate its constant term. `BubbleSolution.pohozaev_remainder_partial_decay` gives inverse-square decay. For p in the interior, `BubbleSolution.pohozaev_stress_primitive` in `Geometry/PohozaevPrimitive.lean` constructs a primitive after subtracting 1/(z−p). `BubbleSolution.pohozaev_offset_stress_limit` and `JordanInterior.pohozaev_offset_winding_limit` in `Geometry/PohozaevContours.lean` pass from exterior offsets to the boundary.

**Effect** Different route. The winding of the simple pole supplies the factor 2π. E8 describes the boundary trace needed in this limit.

##### C2.3a. Orientation and the curvature integral · Lemma 2.3 `lem:minkowski`

**Paper** Apply the divergence theorem to the position field and integrate the derivative of γ·γ′.

**Lean** `JordanInterior.green_positive_orientation` in `Geometry/GreenOrientationBridge.lean` selects the sign by a local normal crossing. `JordanInterior.minkowski_area_identity` in `Geometry/GreenMinkowskiArea.lean` converts a signed Stieltjes area to the support integral. `minkowski_curvature_identity` in `Geometry/MinkowskiCurvature.lean` uses absolute continuity of the tangential support function and its derivative almost everywhere.

**Effect** Different route for area and an explicit regularity argument for curvature. The normal and curvature signs agree with (1.2).

### §3. Global rigidity · `sec:globalWe3`

#### Statements

##### C3.1. The omitted set · Lemma 3.1 `lem:exterior-area`, (3.1)–(3.2)

**Paper** The paragraph defining (3.1) takes E to be the closure of a bounded Jordan domain. The lemma says that E is compact with rectifiable Jordan boundary and refers back to (3.1). The boundary condition alone would also allow just the curve. For the unit circle alone the area is zero, and the full complement is disconnected.

**Lean** `FilledRectifiableJordanSet` in `Conformal/Basic.lean` requires compactness, equality with the closure of the interior, a connected interior and rectifiable Jordan boundary. `exterior_area` in `Conformal/Exterior.lean` takes this condition and an `ExteriorMap`, and includes summability of the weighted squares. `JordanAreaAdmissible.toFilledRectifiableJordanSet` in `Geometry/JordanFill.lean` proves filling for the positive-area competitors of §5.

**Effect** The filled-set hypothesis makes the preceding context explicit. It is narrower than the isolated boundary wording. No filling assumption is added to the main theorems. The underlying `exteriorMap_gronwall_area` in `Conformal/ExteriorAreaDecomposition.lean` even works with compactness and an exterior map alone.

#### Arguments

##### C3.1a. Capacity and area on exterior levels · Lemma 3.1 `lem:exterior-area`

**Paper** The proof cites the normalised exterior capacity theorem and the Grönwall area formula.

**Lean** For r > 1, the compact set omitted by the image of ‖ζ‖ > r has energy −log(cr). `exteriorLevel_const_shiftedPotential` in `Conformal/ExteriorLevelPotential.lean` uses the circle measure and Jensen’s formula. `exteriorMap_logEnergy` in `Conformal/ExteriorAreaDecomposition.lean` passes to a decreasing sequence of compact sets. For area, `exteriorLevel_area_identity` in that file integrates the Jacobian over annuli using Parseval. `exteriorLevel_area_asymptotic` in `Conformal/ExteriorAreaAsymptotics.lean` fixes the additive constant by comparison with ellipses at large radius. `gronwall_area_boundary_limit` in `Conformal/ExteriorAreaBoundaryLimit.lean` takes the limit at one.

**Effect** Different route. Neither calculation assumes an extension to the unit circle. The energy argument uses E7.

##### C3.2. Conformal boundary data · Theorem 1.1 `thm:globalWe3`, (3.3) `eq:conformal-boundary-identities-global-three`

**Paper** The paper invokes smoothness of the free boundary and smooth Kellogg–Warschawski extension. A removable singularity at infinity and the maximum principle identify the potential.

**Lean** `rigidity_exterior_trace_exists` in `Conformal/RigidityBoundary.lean` obtains a boundary bijection and a continuous, nonzero derivative trace from the inverse potential. Tangent discs give a positive normal gradient, and estimates at nearest boundary points extend the limits. `rigidity_pullback_potential` uses comparison of multiples of the signed difference with a growing potential on truncated exteriors. `rigidity_angular_trace_deriv`, `rigidity_arc_coordinate_exists` and `rigidity_arc_ae` give the derivative, the positively oriented arc coordinate and transfer of null sets. `rigidity_pullback_normal_derivative` gives the reciprocal-speed formula almost everywhere.

**Effect** Different route. The proof uses first-derivative boundary data and a.e. identities. The pullback of ψ is stated on the open exterior. The zero trace handles the boundary separately.

##### C3.3. Phase and weighted Parseval · Theorem 1.1 `thm:globalWe3`, (3.4)–(3.8)

**Paper** The paper normalises the analytic logarithm by L(0) = log c and the square root by F(0) = √c. The operator Λ multiplies Fourier modes by their absolute frequency. The smooth curvature formula and two boundary Parseval identities yield the weighted energy of the square root.

**Lean** In `Conformal/RigidityEnergy.lean`, `rigidity_logarithm_exists` constructs the continuous lift with the normalised base value, then drops that condition from its conclusion. It only requires exp L = G, leaving L(0) free up to multiples of 2πi. `rigidity_square_root_series` proves the linear coefficient vanishes, independently of the sign at zero. `rigidity_phase_curvature` gives an absolutely continuous phase α(t) = Im L(exp(−it)) with α′ = κs′ − 1 almost everywhere. `rigidity_phase_jump` identifies its derivative with a continuous expression. `rigidity_radial_phase_limit` uses rotational differences and the harmonic maximum principle. `rigidity_weighted_parseval` passes to the limit after polarising Parseval on inner circles.

**Effect** Different route. The quantity −α′ takes the place of Λ log ‖Φ′‖ in the mean. `rigidity_boundary_energy` in `Conformal/RigidityEnergy.lean` and the weighted sum have the same constants as the paper.

##### C3.4. Pressure and strictness · Theorem 1.1 `thm:globalWe3`, (2.6), (3.9)–(3.11)

**Paper** The proof uses the pressure formula, identifies the zero gap with the circular case and divides by the positive gap for a noncircle.

**Lean** `rigidity_flux_change_of_variables` in `Conformal/RigidityBoundary.lean` obtains the equality by evaluating the physical integral with Lemma 2.2 and the conformal mean with `rigidity_conformal_flux_mean`. Its nonzero value forces integrability. `rigidity_pressure_of_flux` applies Lemma 2.3 and the jump. In `Conformal/RigidityGap.lean`, `rigidity_gap_positive` deduces strict positivity for a noncircle by using `ExteriorMap.closedBall_of_coeff_zero` from `Conformal/AffineExterior.lean`. `global_rigidity_holds` in `MainTheorem.lean` combines the coefficient majorant with strict isoperimetry.

**Effect** Different route to the pressure input. Only the needed implication for the gap is extracted. The same lower bound We/2 ≥ p + 1/(2p) holds with p = L/(2π) > 1.

### §4. The Crowdy–Wegmann branches · `sec:cw`

#### Statements

##### C4.2. The branch witness · Proposition 4.2 `prop:CW-large-Weber`

**Paper** For every We ≥ 10 there exists a noncircular Crowdy–Wegmann bubble of area π with this Weber number.

**Lean** `large_weber_solution` in `Branches/Existence.lean` gives a `BubbleSolution` from `Geometry/Basic.lean` of the stated Weber number, a noncircular boundary, m ≥ 2 and 0 < b < bₘ∗ with `branchWeber m b = We`. Its boundary must be exactly the image of the unit circle under `normalisedBranchMap m b`. The two formulas are in `Branches/Basic.lean`.

**Effect** Stronger explicit witness. The solution carries the area and PDE data. The existential conclusion records the selected branch and parameter but does not name the potential and pressure formulas separately.

#### Arguments

##### C4.1. Exterior injectivity · Lemma 4.1 `lem:CW-univalence`

**Paper** The Chebyshev collision equation gives the first boundary collision. The argument principle yields exterior univalence before that parameter.

**Lean** `crowdyWegmann_circle_inj_of_lt_threshold` and `crowdyWegmann_circle_collision_at_threshold` in `Branches/BoundaryCollision.lean` implement the boundary criterion. In `Branches/ExteriorContinuation.lean`, `crowdyWegmann_closedExterior_inj_of_circle_inj` rules out a collision along the parameter interval from zero. Reciprocal coordinates make the collision condition closed by compactness. A local inverse makes an interior collision persist, giving openness. At zero the map is the identity.

**Effect** Different route. The intermediate injectivity on the closed exterior also excludes a collision between a boundary point and an exterior point. `crowdy_wegmann_univalent` in `Branches/Univalence.lean` states the original conclusions.

##### C4.2a. Selecting the test parameter · Proposition 4.2 `prop:CW-large-Weber`, (4.8)–(4.9)

**Paper** An interior extremum gives Mₘ ≤ 3(m+1) for m ≥ 4. The proof bounds bₘ∗ below using √5, tests b₀ = 1/(3(m+1)) for m ≥ 10 and uses continuity from Weₘ(0) = m+1.

**Lean** `branchD_trig_mul` and `branchD_stationary_sq` in `Branches/TestThreshold.lean` clear the sine and use a determinant to eliminate the two multiple-angle terms. `branch_test_lt_threshold` derives b₀ < bₘ∗ directly from the maximum bound. In `Branches/WeberRange.lean`, `branchArea_pos_test` establishes positivity on the test interval by real inequalities. `branch_test_polynomial_pos` treats every real argument ≥ 10. `branchWeber_cover` chooses m as the integer part of We and applies the intermediate value theorem.

**Effect** Different route for the strict parameter bound and a stronger polynomial estimate. No monotonicity of the branch Weber number is required.

##### C4.2b. Geometry, area and jump · Proposition 4.2 `prop:CW-large-Weber`, (4.1)–(4.3)

**Paper** The converse in the second paragraph of §4, before (4.1), assumes an exterior univalent map with a C² extension to the circle, nonzero boundary derivative and injective boundary trace. After dilation the remaining condition is the jump. For the explicit branches the paper cites the unscaled area and boundary law.

**Lean** `CWRegular` in `Branches/BranchExterior.lean` asks for analyticity, nonvanishing derivative and injectivity on the entire closed exterior. `cw_solution_of_jump` in `Branches/BranchSolution.lean` takes an exterior map with this regularity, area π, a nonnegative Weber number and the pointwise jump identity. For the explicit map, `cwBeta_laurent` in `Branches/BranchExterior.lean` isolates the inverse powers with exponents m(k+1) − 1. `cw_normalised_area` in `Branches/BranchArea.lean` sums their weighted squares and invokes Lemma 3.1. `cwDomain` in `Branches/BranchRegion.lean` uses the omitted interior and the inverse of integrated angular speed. `CWRegular.normal_approach` in `Branches/BranchNormal.lean` lifts outward rays by a local analytic inverse. `CWRegular.tangent_deriv` in `Branches/BranchCurvature.lean` gives signed curvature. `cw_jump` in `Branches/BranchJump.lean` cancels the angular terms and gives the constant `cwPressure`. `cw_branch_solution` in `Branches/BranchSolution.lean` assembles the potential and all solution fields.

**Effect** Narrower auxiliary converse and a different construction. Analytic continuation near each boundary point is stronger than C² extension. Joint injectivity explicitly excludes collisions between the boundary and the open exterior. The branch lemma also takes positivity of the area factor and nonnegativity of Weₘ(b). Proposition 4.2 verifies all these conditions, including area and jump, on the selected branch. Its Weber range is unchanged.

##### C4.2c. Excluding a translated circle · Proposition 4.2 `prop:CW-large-Weber`

**Paper** The existence proof uses noncircularity of the selected positive-parameter branches.

**Lean** `cw_not_circle` in `Branches/BranchNoncircle.lean` uses invariance under a nonidentity rotation to force any proposed centre to be zero. The radii at phases zᵐ = 1 and zᵐ = −1 lie on opposite sides of the dilation factor.

**Effect** Additional argument for m ≥ 10 and 0 < b ≤ b₀. This is the interval used by the existence proof.

##### C4.3. Initial branch directions · after (4.3) `eq:CW-normalised-Weber-number`

**Paper** Expanding (4.3) shows that the branches with m = 2, 3, 4 initially move towards larger Weber numbers and those with m ≥ 5 towards smaller ones; We₂(b) = 3 + 60b² + O(b⁴).

**Lean** `branchWeber_expansion` in `Branches/Bifurcation.lean` proves Weₘ(b) = (m+1) + sₘb² + O(b⁴) as b → 0 with sₘ = `branchSlope m` = 2m(m+1)(4m − m² + 1)/(m − 1). `branchWeber_two_expansion` is the case m = 2. `branchSlope_pos` and `branchSlope_neg` give the signs, and `branchWeber_initially_increases` and `branchWeber_initially_decreases` the directions for small nonzero b.

**Effect** Same statement. With u = b², the square of Weₘ(b)/(m+1) differs from (1 + sₘu/(m+1))² by u² times an explicit rational function regular at u = 0 (`branch_square_identity`). Reason: an exact algebraic remainder avoids a general Taylor theorem with square roots.

##### C4.4. Sharpness of Theorem 1.1 · abstract and §1, after Theorem 1.1

**Paper** The two-fold Crowdy–Wegmann branch contains noncircular solutions with We > 3 arbitrarily close to 3.

**Lean** `noncircular_solutions_near_three` in `Branches/NearThree.lean` gives δ > 0 such that every We ∈ (3, 3 + δ) is the Weber number of a noncircular `BubbleSolution` on the two-fold branch. `noncircular_solution_weber_near_three` is the form in the abstract, and `noncircular_weber_isGLB` combines it with Theorem 1.1: three is the greatest lower bound of the Weber numbers of noncircular solutions.

**Effect** Stronger conclusion. The proof is explicit rather than via the expansion: b₂∗ = 1/9 (`branchThreshold_two`), the area factor is positive and the boundary noncircular on 0 < b ≤ 1/20 (`cw_not_circle_of_small` in `Branches/BranchNoncircle.lean`), and We₂(b) > 3 there because ((1 − 9u)(1 − u))² − (1 + 3u)²((1 − u)² − 64u(1 + u)) = 8u(81u³ + 99u² + 71u + 5) with u = b² (`three_lt_branchWeber_two`). The intermediate value theorem and We₂(0) = 3 conclude. Reason: the explicit inequality covers a whole parameter interval, not only small b.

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

**Paper** Translate an interior point to zero, solve the scalar inequality and use q = 0 to identify the equality case.

**Lean** In `Variational/PerimeterCapacity.lean`, `perimeter_add` and the private lemma `perimeter_hardy_translated` transport test fields and change only the constant Laurent coefficient. `exterior_coeff_zero_iff_disk` uses the nonnegative weighted coefficient sum and the affine-map lemma in `Conformal/AffineExterior.lean`. The converse uses an explicit translated exterior map.

**Effect** Additional arguments. No origin condition survives in Proposition 5.1.

##### C5.3a. Boundary extension and the Hardy trace · Lemma 5.3 `lem:perimeter-hardy`

**Paper** Use Carathéodory extension, the Hardy derivative theorem for rectifiable boundaries, absolute continuity and the boundary norm theorem.

**Lean** `exterior_jordan_extension` in `Conformal/HardyBoundary.lean` uses short crosscuts and small boundary arcs. Injectivity follows by ruling out a chord with equal endpoint images, using the maximum principle on a product of rotated differences. `exterior_circle_speed_le_boundary_variation` in `Conformal/HardyPoisson.lean` uses Poisson smoothing with a correction for the Laurent pole. In `Conformal/HardyTrace.lean` the square root has an L² limit. `exterior_tangent_L1_limit` gives strong L¹ convergence of tangents along the exterior levels and `exterior_boundary_velocity` identifies the limiting derivative and variation.

**Effect** Different route. The proof obtains the required trace and norm identities for these maps without a general radial boundary-value theorem for all Hardy functions.

##### C5.3b. Recovering the perimeter · Lemma 5.3 `lem:perimeter-hardy`, (5.2)

**Paper** The perimeter is the integral of the speed of the boundary parametrisation.

**Lean** In `Conformal/HardyPerimeter.lean`, `exteriorLevel_integral_divergence_eq_flux` applies Green’s formula in logarithmic coordinates. Periodicity cancels two sides of the rectangle. `exterior_integral_divergence_eq_boundary_flux` passes to the limit. `exterior_boundary_flux_sup_eq_speed` approximates the normal by smooth fields, rescaling with w ↦ 2w/(1+‖w‖²) to keep their norm at most one.

**Effect** Different route under A4. The divergence supremum recovers the actual speed integral, including its normalisation.

##### C5.4. Sharp Hardy–Bergman estimate · Lemma 5.4 `lem:hardy-bergman-estimate`, (5.3)

**Paper** Write g² = 1 − q and g = 1 + z²v. Apply Burbea’s product inequality and classify the equality cases for the factors g+1 and v.

**Lean** `hardy_bergman_estimate` in `Analytic/HardyBergman.lean` uses the same factorisation. In `Analytic/Convolution.lean`, `weightedCoeffSqSum_convolution_le` sums degreewise inequalities. `weightedCoeffSqSum_convolution_eq_forces_zero` uses equality on the degree-two antidiagonal and then on all degrees to force v = 0.

**Effect** Different route. The exact bound (M−1)(M+3) and the if-and-only-if equality case on the disc are preserved. The general classification of extremising pairs is outside this argument.

##### C5.5. Logarithmic comparison · Lemma 5.5 `lem:critical-three-log`

**Paper** The proof rationalises the derivative of the scalar defect and factors its numerator. Equality first forces c = 1 and P = 2π, so Proposition 5.1 identifies the disc.

**Lean** `logCapacityDefect_deriv_pos` in `Algebra/LogCapacityBound.lean` compares the squares of 10c² and (2c+3)√(5c²−1) for c > 1 using the same positive cubic. In `Variational/LogBound.lean`, `perimeter_capacity_log` observes that equality at the ends of the two inequalities already forces equality in Proposition 5.1. For the converse it builds the affine exterior map ζ ↦ ζ+a of a disc centred at a, obtains c = 1 from Lemma 3.1 and applies the scalar equality.

**Effect** Different route. The logarithmic bound and the full equality characterisation are unchanged.

##### C5.6. The energy of translated discs · Proposition 5.6 `prop:disk-minimiser-up-to-three`

**Paper** A unit disc has perimeter 2π and capacity one. The proof compares the functional with the logarithmic inequality in Lemma 5.5.

**Lean** In `Variational/Minimality.lean` the private lemma `bubbleFunctional_eq_two_pi_of_disk` computes capacity using an affine exterior map and recovers perimeter from equality in `perimeter_capacity_log` in `Variational/LogBound.lean`. `disk_minimiser` includes the zero Weber case and proves the reverse implication for all admissible translated discs.

**Effect** Different route to the disc value. The comparison and equality criterion agree with the paper.

##### C5.7. Strict decrease for ellipses · Proposition 5.7 `prop:localvar`, (5.4) `eq:P-integral`

**Paper** The capacity formula and second-order expansions of perimeter and energy give a negative leading term for We > 3.

**Lean** `logCapacity_ellipse` in `Variational/EllipseCapacity.lean` applies Lemma 3.1 to the explicit exterior map. In `Variational/Ellipses.lean` set c = cosh t and k = tanh t. The private lemma `ellipse_perimeter_bound` applies Lemma 5.3 and a harmonic majorant to bound P/(2πc) by 1 + k²/(4(1−|k|)). Together with log c ≥ (c−1)/c, the sufficient condition is 2c + (c+1)/(2(1−|k|)) < We. Its left side tends to three at zero.

**Effect** Different route. `ellipse_lowers_energy` in `Variational/Ellipses.lean` proves strict decrease for every sufficiently small nonzero t, of either sign. It does not assert a fourth-order remainder.

## D. Material not formalised

### D1. Physical and variational background · §1, (1.1) `eq:hollowvortex`

**Paper** The introduction describes the moving Euler system, Bernoulli’s law, circulation and the dimensional scaling. It discusses the Hadamard variation, the unrestricted two-disc example, earlier work and local rigidity.

**Lean** The stationary problem, Bernoulli's law and the scaling are formalised (C1.3). `bubbleFunctional` in `Potential/Perimeter.lean` defines the variational problem directly.

**Effect** Not formalised: the time-dependent free-boundary system and its stationary reduction, the identification of 2πα with the circulation as a separate statement, the Euler–Lagrange (Hadamard) identification, the ill-posedness without the geometric constraint and the implicit-function argument for local rigidity. The two main theorems have separate proofs.

### D2. The general Pohozaev identity and Remark 2.4 · §2 `sec:global`

**Paper** Equations (2.4)–(2.5) give the Pohozaev vector field and its divergence in every dimension. Remark 2.4, without a LaTeX label, comments on sharp constants.

**Lean** (2.2), (2.3), (2.7) and the factorised Cauchy–Schwarz gap are formalised (C2.1). Lemma 2.2 uses the planar complex stress (C2.2).

**Effect** Not formalised: the d-dimensional vector identity (2.4)–(2.5) and the remark about the sharp constants.

### D3. Smoothness and the Fourier operator · §2 `sec:global` and §3 `sec:globalWe3`

**Paper** The manuscript invokes smoothness of every solution and smooth boundary regularity of the map. Equation (3.4) `eq:fourier-frac` specifies Λ on Fourier modes.

**Lean** `exteriorMap_exists` in `Conformal/Exterior.lean` constructs a map for the filled rectifiable class and `exteriorMap_unique` (E10) proves it unique. The trace and phase results in `Conformal/RigidityBoundary.lean` and `Conformal/RigidityEnergy.lean` use first-derivative boundary data.

**Effect** Not formalised: the smooth free-boundary bootstrap of Koch–Leoni–Morini, the smooth Kellogg–Warschawski extension and a general theory of Λ. C3.2–C3.3 describe the substitutes.

### D4. Remark 4.3 · §4 `sec:cw`, Remark 4.3 `rem:noncircular`

**Paper** Remark 4.3 describes a Mathematica investigation suggesting that the branches cover all We > 3 except possibly two intervals with endpoints near 8.183, 8.375 and 9, 9.069.

**Lean** The expansion and initial directions (C4.3) and the noncircular solutions near three (C4.4) are formalised. `branchWeber_cover` covers We ≥ 10.

**Effect** Not formalised, by decision of the author: neither the coverage of 3 < We < 10 outside the two intervals nor the existence of gaps. The claim is numerical evidence; a rigorous version would need certified bounds on bₘ∗ and Weₘ for m = 2, …, 9.

### D5. General boundary theory, expansions and Remark 5.8 · §5 `sec:var`

**Paper** Section 5 recalls radial limits for arbitrary Hᵖ functions and invokes the full product equality classification. It also displays the ellipse perimeter integral (5.4) and expansions at zero. Remark 5.8, without a LaTeX label, asks about minimisers and other critical sets above three and reports numerical shapes.

**Lean** `perimeter_hardy` in `Conformal/Hardy.lean`, `hardy_bergman_estimate` in `Analytic/HardyBergman.lean` and `ellipse_lowers_energy` in `Variational/Ellipses.lean` establish the specific estimates in C5.3–C5.7.

**Effect** Not formalised separately: a general radial limit theorem, the classification of all product extremisers and the displayed perimeter expansion. Remark 5.8 is not formalised, by decision of the author: its open problems have no proof, and its numerical shapes are observations.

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

**Effect** Different route. `ExteriorMap` in `Conformal/Basic.lean` stores a bijection on the finite exterior and a convergent Laurent expansion. Its existence is proved independently of the capacity and area identities. `exteriorMap_laurent_tail_bound` in `Conformal/ExteriorLevelSets.lean` bounds the remainder in Φ(ζ)/c after ζ + β₀ + β₁/ζ by C/‖ζ‖² for ‖ζ‖ ≥ 2. This is stronger than the leading-coefficient limit Φ(ζ)/ζ → c needed in (3.1).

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

**Lean** The attributed MovingSofa port supplies `Green.curveArea_eq_jordanInterior_area` in `Geometry/Green/Curve/Jordan/SignedArea.lean`. The winding arguments use attributed sources from `kim-em/isoperimetric`. `Winding.regular_simple_loop_normal_crosscut` in `Geometry/GreenNormalCrosscut.lean` and `JordanInterior.green_positive_orientation` in `Geometry/GreenOrientationBridge.lean` relate the crossing sign to the exterior normal.

**Effect** Additional infrastructure. The sign is proved for the solution curve and used in the area and contour arguments.

### E6. Sharp isoperimetry · Theorem 1.1 `thm:globalWe3`

**Paper** The area constraint implies L ≥ 2π with equality only for a circle.

**Lean** `Winding.ACLoop.signedArea_le_energy` in `Geometry/Isoperimetric.lean` combines completion of the square with Wirtinger’s inequality. `JordanInterior.area_le_length_sq` and `JordanInterior.circle_of_area_equality` in `Geometry/IsoperimetricDomain.lean` transfer the inequality and rotational equality case to the unit-speed model.

**Effect** Additional infrastructure. This supplies the strict inequality for a noncircle used at the end of Theorem 1.1.

### E7. Comparing singular energies · Lemma 3.1 `lem:exterior-area`

**Paper** The capacity identification is cited.

**Lean** `shiftedLogKernel_iSup_truncations` and `shiftedLogPairIntegral_comparison` in `Potential/LogEnergyApproximation.lean` use bounded truncations and Gaussian convolution. `measureLogEnergy_restrict_scale` there shows that increasing the compact set does not change the energy of a probability supported by the smaller one. `supportedProbabilities_isCompact` in `Potential/ProbabilityCompactness.lean` and `measureLogEnergy_lowerSemicontinuous` in `Potential/LogEnergyContinuity.lean` yield `logEnergy_iInter_of_isCompact` for decreasing compact sets.

**Effect** Additional infrastructure. The constant-potential comparison and compact limit in C3.1a concern the infimum defined in A2.

### E8. Tangent discs and harmonic estimates · Lemma 2.2 `lem:pohozaev` and Theorem 1.1 `thm:globalWe3`

**Paper** The smooth trace and far-field expansion are available before integration.

**Lean** `JordanInterior.pohozaev_tangent_disks` in `Geometry/PohozaevBoundary.lean` uses uniform chord bounds and a nearest-point argument for the interior side. `rigidity_tangent_disk_gradient_trace` in `Geometry/TangentDiskPoisson.lean` uses the Poisson formula. `BubbleSolution.pohozaev_offset_partial_trace` in `Geometry/PohozaevBoundary.lean` identifies the coefficient by the normal quotient. Separately, `pohozaev_harmonic_disk_partial_bound` in `Geometry/PohozaevAnalytic.lean` uses Cauchy’s estimate for the exponential of an analytic primitive.

**Effect** Additional infrastructure. The signed trace argument applies without convexity. The separate half-plane bound `pohozaev_halfPlane_deriv` is available in `Geometry/PohozaevBoundary.lean`. The offset trace proof itself uses the tangent-disc argument.

### E9. Finiteness and translation · §1, (1.3) `eq:infconvF`

**Paper** The logarithmic energy is used on compact sets of positive area. The value of the functional is unchanged by translating a competitor.

**Lean** `area_probability_finite_energy` and `logEnergy_lt_top_of_volume_pos` in `Potential/AreaEnergy.lean` test the normalised area measure and dominate the logarithmic singularity by an integrable inverse radius. `logEnergy_lower_bound` in `Potential/SignedEnergy.lean` gives the other bound. `logEnergy_add`, `logCapacity_add`, `planarArea_add` and `bubbleFunctional_add` in `Potential/Translation.lean` transport the data under translation.

**Effect** Additional infrastructure. The finiteness argument applies without a Jordan hypothesis. Translation invariance covers the extended functional, including its value at We = 0.

### E10. Uniqueness of the exterior map · (3.1) `eq:exterior-conformal-map`

**Paper** The normalised exterior conformal map is unique.

**Lean** `exteriorMap_unique` in `Conformal/ExteriorUniqueness.lean`: two `ExteriorMap`s of the same set agree on the exterior of the unit disc and have the same leading and Laurent coefficients. For maps F and G, k(w) = 1/G⁻¹(F(1/w)) maps the disc into itself with k(0) = 0 and k′(0) = c_G/c_F. The Schwarz lemma and symmetry give c_F = c_G, and the maximum modulus principle applied to k(w)/w gives k = id.

**Effect** Additional result. No hypothesis on the set is needed beyond the existence of the two maps. The other results quantify over an arbitrary exterior map and do not use it.
