# Finite regression and conditional moments

## Mathematical contract

The regression interface concerns real observations indexed by `Fin n`, an intercept, and two scalar regressors. Centering removes the arithmetic sample mean. Residualization removes the centered first-regressor component from the centered second regressor. The exact FWL formulas give the three unique least-squares coefficients when both the centered first-regressor sum of squares and the residualized second-regressor sum of squares are strictly positive.

The normal-equation results also apply to singular designs. They prove global minimization and characterize equal losses by equal fitted values, without asserting unique coefficients. Score identities express the second-regressor coefficient error relative to arbitrary reference coefficients as a residualized score divided by residual variation. The normalized identities preserve the exact common `n⁻²` factor. These deterministic identities impose no mean-zero, exogeneity, or stochastic model premise.

The conditional-moment interface proves finite sample-mean and centering compatibility with conditional expectation, the zero conditional mean of a conditional-expectation error, conditional Cauchy–Schwarz, orthogonal variance decomposition, and identification of expected conditional variance with expected squared conditional-mean error. Independence makes conditional variance constant. A final comparison removes that constant weight when its actual variance is strictly positive.

## Representation and API

Eight modules are added under `ELU.Algebra` and `ELU.Probability`. The exact registry adds 40 authored theorems and eight definitions. Together with the unchanged first probability group, ELU has 11 modules, 56 authored theorems, ten definitions, and two proposition-valued structures. The registry's `definition_count` combines definitions and structures and therefore equals 12.

The five regression modules are `Centering`, `Residualization`, `LeastSquares`, `FWL`, and `ScoreIdentity`. The three probability modules are `ConditionalExpectation`, `ConditionalVariance`, and `IndependentVariance`. Arguments retain their original order. Mathlib finite averages and balancing operations are connected explicitly to the sample mean and centering definitions. Conditional moments use Mathlib measures, conditional expectation, `MemLp`, variance, and independence.

The module paths, declaration names after the namespace change, arguments, hypotheses, conclusions, and proof bodies are preserved. This extraction introduces no arbitrary-design matrix FWL theorem and no new theorem about the Bilinear estimator.

## Inputs and boundaries

The sample-mean definition is total and equals zero for an empty index set. Individual identities state nonempty-sample conditions when needed. The coefficient ratios are also total real expressions. Their interpretation as unique least-squares coefficients requires the two explicit positive variation assumptions.

Integrability and square integrability remain explicit in the relevant conditional-moment statements. Almost-everywhere identities use the supplied measure. The zero-conditional-mean and orthogonal-decomposition results state the sub-sigma-algebra requirement explicitly. Some identities use Mathlib's total conditional-expectation and variance definitions beyond their usual finite-moment interpretation. Their mathematical meaning in a probability application must still be checked against the actual integrability and measurability premises.

The reference residual is an algebraic subtraction. Identifying it with a population-model error remains an application obligation. The independent-variance comparison assumes its weighted inequality and positive actual variance. It does not derive the application's weighted inequality. Gaussian approximation, consistency, and the paper's martingale input remain outside this migration.

## Sources and provenance

All eight original files come from the private Bilinear repository at commit `b628e1056715b5b43caeadf67b4c68dda1bd78cc`. They were read with `git show` from that exact revision. The sole source transformation replaces the `Bilinear` namespace and internal import prefix with `ELU`. The three existing probability files and their registry provenance retain their earlier source commit `f8e74d2c1f33151c5f1d2d417027b1cd65609911`.

[The registry](../../registry/results.json) records each module's original commit, original SHA256, destination SHA256, declaration inventory, and transformation. The checker validates full source commit identifiers and reverses the transformation independently for each module. Historical hashes are reviewed trust seeds. ELU does not fetch a private paper checkout during standalone acceptance. Bilinear independently compares the exact migrated bytes with its preserved source archive and checks the compatibility declarations.

Lean `leanprover/lean4:v4.37.0`, Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, and the transitive manifest remain unchanged. Version `0.2.0` adds this group while preserving the first release's source and verification evidence.

## Examples

Five example files are ported from the same fixed source revision with only imports and opened namespaces changed. [Centering](../../examples/Centering.lean) and [Residualization](../../examples/Residualization.lean) include concrete finite samples and denominator boundaries. [FWL](../../examples/FWL.lean) verifies a four-observation fit with nonzero treatment correction, positive residual loss, and global minimization. [ScoreIdentity](../../examples/ScoreIdentity.lean) uses deliberately incorrect reference coefficients to demonstrate that the deterministic identity requires no mean-zero assumption. [Conditional expectation](../../examples/ProbabilityConditionalExpectation.lean) covers simultaneous finite centering, full and trivial information, and concrete square-integrability witnesses.

New diagnostic examples cover [singular least squares](../../examples/LeastSquares.lean), [conditional variance](../../examples/ProbabilityConditionalVariance.lean), and [independent conditional variance](../../examples/ProbabilityIndependentVariance.lean). These distinguish uniqueness from minimization and discharge actual measurability, independence, finite-moment, and positive-variance premises on an explicit Gaussian law. The Gaussian examples concern exact finite-distribution identities and imply no asymptotic approximation result.

## Status and review

The inherited propositions are closed. The extraction is a new verification event with unchanged mathematical scope. Agent review and formal verification are recorded separately. No human expert sign-off is claimed. Final package and downstream commits, commands, and results belong in the migration verification record.

## Verification

Run `python3 scripts/check.py` for validator regressions, exact module and authored-declaration inventory, per-module byte reconstruction, warning-free build, compiled declaration-kind and defining-module checks, full transitive axiom audit, all examples, and bundled kernel replay. The audit includes generated declaration families and all maintained module origins. Its allowed transitive axioms remain `propext`, `Classical.choice`, and `Quot.sound`.

Kernel replay is relative to the pinned imported libraries and uses Lean's bundled kernel. It does not independently reimplement the kernel or replay all Mathlib. The historical first-release evidence remains unchanged. The new verification record identifies the exact accepted second-release source and downstream state.
