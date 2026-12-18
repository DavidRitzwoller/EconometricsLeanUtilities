# Roadmap

## Foundation

Establish the private ELU package, fixed Lean and Mathlib versions, local and CI verification, and the rules for mathematical development. The original migration branches are retired. Follow the [current workflow](docs/WORKFLOW.md). The historical foundation contained zero mathematical results. The current library includes the probability API and the regression and conditional-moment group.

## First migration

Inventory reusable Bilinear mathematics at a fixed source commit. Establish provenance and declaration tracking before replacing any old source files. Begin with the isolated convergence and conditional-law modules, then verify an actual Bilinear consumer using an exact ELU commit. The branch-specific migration plan records the candidates and their scope.

## Regression algebra

Extract centering, residualization, least-squares comparison, FWL, and generic score identities. Preserve the current finite-vector scope initially. These eight modules are included in version 0.2.0 with their original scope. General matrix FWL and weighted extensions are separate mathematical developments, after inspecting compatible existing libraries.

## Conditional Gaussian transfer

Prove the finite smoothing bound and asymptotic conditional transfer theorem on varying probability spaces. Supply examples with all substantive premises proved. Bilinear supplies its normalized statistic, score approximation, leading-term Gaussian input, and random-scale conditions. This milestone alone does not prove its CLT.

## Major probability inputs

Develop a reviewed blueprint for the quantitative martingale Gaussian approximation recorded as E3 in Bilinear. Establish its exact statement, source attribution, conditional application, constants, and dependencies before implementation. Keep the Haeusler–Mourrat result open until its formal proof or an audited compatible dependency is available.

Further priorities follow actual paper needs, including Hoeffding and U-statistic decompositions, quadratic-form concentration, and permutation concentration. Do not reserve empty theorem declarations or postulate the desired input as an axiom.

## Maturity

Add generated API documentation when there is a useful public mathematical API. Expand tutorials, review external contributions, and consider selective upstream submissions under the destination's current policies. Public distribution and licensing remain owner decisions. The roadmap records intentions and does not claim completed coverage.
