# Global rigidity of two-dimensional bubbles

[![CI](https://github.com/lukasniebel/2dbubbles_rigidity/actions/workflows/ci.yml/badge.svg)](https://github.com/lukasniebel/2dbubbles_rigidity/actions/workflows/ci.yml)

A Lean 4 formalisation of Lukas Niebel, *Global rigidity of two-dimensional
bubbles*, [Arch. Ration. Mech. Anal. 250, 104 (2026)](https://doi.org/10.1007/s00205-026-02262-9), [arXiv:2510.17557v3](https://arxiv.org/abs/2510.17557v3).
Printed numbers and labels follow the arXiv version.

- All 15 numbered theorems, propositions and lemmas have proofs, which follow
  the arguments of the paper. [DEVIATIONS.md](DEVIATIONS.md) lists every
  difference.
- Every proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
  The library and [Solution.lean](Solution.lean) contain no `sorry`.
- [Challenge.lean](Challenge.lean) states the two main theorems with Mathlib
  alone and one deliberate `sorry`. [Solution.lean](Solution.lean) proves it.
- Lean and Mathlib are pinned to `v4.36.0`. Mathlib is the only Lake dependency.

## What is proved

**Theorem 1.1 (global rigidity).** For a stationary bubble of area π, a
noncircular boundary forces the Weber number to exceed three. No convexity,
symmetry or closeness to a circle is assumed.

**Theorem 1.2 (exact variational threshold).** Among compact convex sets of
area π, the unit disc minimises perimeter plus We·π times the logarithmic
energy, uniquely up to translation, exactly when 0 ≤ We ≤ 3. Above three a
nearby ellipse has lower energy.

Beyond the numbered results the development proves:

- **Sharpness of Theorem 1.1.** Every Weber number in an interval (3, 3 + δ)
  is attained by a noncircular solution on the two-fold Crowdy–Wegmann
  branch, so three is the infimum of the Weber numbers of noncircular
  solutions. The expansion We₂(b) = 3 + 60b² + O(b⁴) and the initial
  directions of all branches are proved.
- **Large Weber numbers.** Every We ≥ 10 is attained by a noncircular solution.
- **Cited theorems.** Results which the paper takes from the literature and
  which are not in Mathlib are proved in the form that is needed, among them
  the exterior Riemann mapping theorem with uniqueness of the normalised map,
  Grönwall's area formula, the capacity of the omitted set, Carathéodory's
  extension theorem and Burbea's product inequality.
- **Derivation of the model.** The free-boundary problem (1.2) follows from
  the stationary Euler equations with surface tension and irrotational outer
  flow. The stream function is constructed on the non-simply-connected fluid
  domain, Bernoulli's law gives the jump equation, and nondimensionalisation
  gives We = ρα²/(σR).

Not formalised: Remarks 2.4, 4.3 and 5.8 (comments, numerical evidence and
open problems), and the background listed in part D of
[DEVIATIONS.md](DEVIATIONS.md).

## Main declarations

| Manuscript | Lean declaration | File |
| --- | --- | --- |
| Theorems 1.1 and 1.2 together | `RigidityBubblesChallenge.rigidity_bubbles_main` | [Solution.lean](Solution.lean) |
| Theorem 1.1 | `global_rigidity_holds` | [MainTheorem.lean](RigidityBubbles/MainTheorem.lean) |
| Theorem 1.2 | `exact_variational_threshold_holds` | [Threshold.lean](RigidityBubbles/Variational/Threshold.lean) |
| Proposition 2.1 | `preliminary_global_rigidity` | [Preliminary.lean](RigidityBubbles/Geometry/Preliminary.lean) |
| Lemma 4.1 | `crowdy_wegmann_univalent` | [Univalence.lean](RigidityBubbles/Branches/Univalence.lean) |
| Proposition 4.2 | `large_weber_solution` | [Existence.lean](RigidityBubbles/Branches/Existence.lean) |
| Sharpness of Theorem 1.1 | `noncircular_solutions_near_three`, `noncircular_weber_isGLB` | [NearThree.lean](RigidityBubbles/Branches/NearThree.lean) |
| Expansion after (4.3) | `branchWeber_expansion`, `branchWeber_two_expansion` | [Bifurcation.lean](RigidityBubbles/Branches/Bifurcation.lean) |
| Proposition 5.1 | `perimeter_capacity_estimate` | [PerimeterCapacity.lean](RigidityBubbles/Variational/PerimeterCapacity.lean) |
| Uniqueness of the exterior map | `exteriorMap_unique` | [ExteriorUniqueness.lean](RigidityBubbles/Conformal/ExteriorUniqueness.lean) |
| Euler equations to (1.2) | `StationaryBubbleFlow.toBubbleSolution` | [Nondimensional.lean](RigidityBubbles/Euler/Nondimensional.lean) |

Library names are in the `RigidityBubbles` namespace.
[CORRESPONDENCE.md](CORRESPONDENCE.md) locates every numbered result,
intermediate formula and remark of the manuscript.

## How the statements are modelled

[Challenge.lean](Challenge.lean) states both main theorems with Mathlib and
21 local definitions. The boundary of a bubble is an anticlockwise unit-speed
parametrisation with Lipschitz tangent; curvature, the one-sided normal
derivative and the jump law hold almost everywhere in arc length. Perimeter is
the De Giorgi perimeter and the logarithmic energy is the extended infimum over
probability measures. The Weber number is nonnegative.

[DEVIATIONS.md](DEVIATIONS.md) records, entry by entry, where a statement or
an argument differs from the manuscript. Its overview summarises the
differences. The formal checks establish what Lean accepts; whether the model
matches the manuscript is a matter of mathematical judgement, which these
documents are meant to support.

## Repository map

- [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean),
  [comparator.json](comparator.json): the advertised statement, its proof and
  the Comparator configuration.
- [RigidityBubbles/](RigidityBubbles): the library (216 modules);
  [RigidityBubbles.lean](RigidityBubbles.lean) imports all of it except the
  axiom audit, and
  [docs/MODULE_MAP.md](docs/MODULE_MAP.md) describes its structure.
- [CORRESPONDENCE.md](CORRESPONDENCE.md), [DEVIATIONS.md](DEVIATIONS.md):
  paper–Lean correspondence and the deviation record.
- [blueprint/](blueprint): the blueprint, one chapter per section of the
  manuscript, with links from each node to its Lean declarations.
- [formalization.yaml](formalization.yaml), [CITATION.cff](CITATION.cff):
  metadata for the Palomar registry and for citation.
- [scripts/](scripts): the release gate and the Comparator script.
  [Check.lean](Check.lean) and
  [AxiomAudit.lean](RigidityBubbles/AxiomAudit.lean) list the public entry
  points and their axioms.
- [.github/workflows/ci.yml](.github/workflows/ci.yml): continuous
  integration on GitHub-hosted runners (release gate and Comparator).

## Building and checking

Install [elan](https://github.com/leanprover/elan). From the repository root:

```sh
bash scripts/bootstrap-lean.sh   # toolchain and Mathlib build cache
scripts/lake build --wfail        # the library and Solution
bash scripts/audit.sh             # the full release gate
```

The release gate checks the Challenge text against its library copy, the
source rules (module headers, at most 10,000 lines per file, no escape
hatches), warning-free builds, the Batteries linters, the blueprint
references and the transitive axioms of 359 public declarations.

On Linux with Bubblewrap, `bash scripts/verify-comparator.sh` runs
[Comparator](https://github.com/leanprover/comparator) with the kernels
bundled in the toolchain, as the Palomar verifier does.

## How this was built

The formalisation was done by AI agents (Codex, Claude and Antigravity) under
the supervision of Lukas Niebel. The main development used OpenAI Codex with
GPT-6 family models, and Antigravity ran Gemini Neon. Claude Code (Anthropic)
audited the statements against the manuscript and added the manuscript's
proof of Proposition 2.1, the sharpness results, the branch expansion, the
uniqueness of the exterior map and the derivation from the Euler equations.
In a later audit it replaced the proofs which had departed from the manuscript
by proofs along the manuscript's arguments and removed unused code.

Lukas Niebel reviewed the formal statement. Independent AI reviews compared
the statements and the correspondence tables with the manuscript.

The topology, signed-area and winding arguments adapt Apache-2.0 sources from
[jordan_pick](https://github.com/rkirov/jordan_pick/tree/7905cd4c75038b823a8204e5474996905dd50800),
[MovingSofa](https://github.com/deancureton/MovingSofa/tree/4d5569131940815f47a9ccf3e90a4c5043c56127)
and [isoperimetric](https://github.com/kim-em/isoperimetric/tree/919aa52aca02625e4525d67d688940261ab5d459).
The Riemann mapping theorem adapts the Mathlib pull request 33505. The adapted
modules retain the upstream credits.

## Citation

Please cite the manuscript together with this formalisation:

> Lukas Niebel, *Global rigidity of two-dimensional bubbles*,
> Arch. Ration. Mech. Anal. **250** (2026), no. 6, Paper No. 104.
> [doi:10.1007/s00205-026-02262-9](https://doi.org/10.1007/s00205-026-02262-9),
> [arXiv:2510.17557](https://arxiv.org/abs/2510.17557).

[CITATION.cff](CITATION.cff) has machine-readable metadata.

## Acknowledgements

We acknowledge funding by the SNSF Starting Grant TMSGI2_226018.

## Licence

[Apache License 2.0](LICENSE). The licence covers this repository. The
manuscript and the adapted sources keep their own licences and notices.
