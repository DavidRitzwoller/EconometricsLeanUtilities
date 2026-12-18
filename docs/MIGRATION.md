# Second migration status

Version 0.2.0 adds the eight regression and conditional-moment modules. The [R1 result card](results/R1-regression-moments.md) describes their scope. The earlier proposal and v0.1.0 verification records remain historical. Bilinear’s `registry/migrations/current.json` selects the current pinned dependency and immutable extraction records, preserving the original `ELU-P1.json` and adding `ELU-R1.json`.

Bilinear retains eight short formula definitions to preserve existing proof-script unfolding behavior. The theorem proofs delegate to ELU, and type/body comparisons verify compatibility. No downstream paper theorem is strengthened or weakened.

# First migration status

The first probability group is implemented as `ELU.Probability.Convergence`, `ELU.Probability.ConditionalLaw`, and `ELU.Probability.ConditionalApproximation`. The [result card](results/P1-probability-utilities.md) and [current registry](../registry/results.json) describe the admitted API. Bilinear retains its historical source bytes and uses compatibility adapters with a pinned ELU dependency. Acceptance evidence is recorded separately for the migration.

The plan below is the original proposal. Its [candidate inventory](../registry/migration-candidates.json) remains an immutable planning record, so its null destinations and proposed statuses describe the proposal. The actual implementation and dependency mappings are recorded in the current library registry and Bilinear's `registry/migrations/ELU-P1.json`.

# Migration from Bilinear

The following is the original plan from the retired `codex/bilinear-revision` branch. For current work use the [workflow](WORKFLOW.md). It records candidates for later extraction. No proof has been copied, moved, renamed or replaced, and Bilinear has no new dependency on ELU. Every destination declaration in the [candidate inventory](../registry/migration-candidates.json) is null until an actual declaration exists.

The source baseline is the private Bilinear repository at commit `f8e74d2c1f33151c5f1d2d417027b1cd65609911`. The inventory records exact file bytes, SHA-256 hashes, authored declarations and imports, checked against that commit and the clean working tree. Historical proof and verification records remain unchanged.

Use Lean `leanprover/lean4:v4.37.0` and mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` for the first migration. Keep dependency upgrades separate. The existing Bilinear copyright and no-license notices remain in force. Private repository setup does not grant a public license or authorize publication or upstream submissions.

## Recommended first group

Begin with `Bilinear/Probability/Convergence.lean`, `ConditionalLaw.lean` and `ConditionalApproximation.lean`. These three modules contain 16 authored theorems, two definitions and two proposition-valued structures. Their only Bilinear imports are within the group. They provide a useful base for the planned conditional Gaussian transfer work without importing a paper model.

Preserve the existing statements first. The initial extraction should change ownership and imports without changing mathematical generality, assumptions, names visible to Bilinear users or boundary conventions. Destination module and namespace choices belong in the extraction contract before implementation. They are not existing APIs in this proposal.

The first group has several important limits.

- `ArrayTendstoInProbabilityZero` concerns real convergence to zero on possibly varying probability spaces. It includes a.e. measurability and tail events defined by `ε ≤ |X|`. It is not a complete theory of stochastic orders.
- `array_tendsto_zero_div_of_scaled_lower_bound` requires a lower bound almost everywhere for every sample size. A lower bound that holds only with probability tending to one needs a separate extension and proof.
- `kernelCdfDistance` uses all real thresholds. Its equality with the rational supremum and the common null set for rational conditional-CDF identities are part of the API to preserve.
- A measurable total kernel expression does not itself identify an actual conditional distribution. The relevant statistic and conditioning map must satisfy the existing measurability premises.
- `ArrayConditionalGaussianApproximation` defines a desired conclusion. Its tail characterization and the constant-kernel example do not prove Gaussian convergence for a statistic.

`ConditionalLaw.lean` includes one Gaussian specialization among otherwise more general kernel results. Retain the current coherent module for the first extraction. A later import split can separate that specialization if another use justifies it.

## Other groups

| Group | Current files | Proposed treatment |
|---|---|---|
| Finite FWL | `Algebra/Centering.lean`, `Residualization.lean`, `LeastSquares.lean`, `FWL.lean` | A strong alternative pilot with 26 theorems and seven definitions |
| Generic score identity | `Algebra/ScoreIdentity.lean` | Follow FWL with five theorems and one definition |
| Conditional laws and selection | `Probability/ConditionalProduct.lean`, `RandomIndex.lean` | Later extraction of four generic theorems |
| Conditional moments | `Probability/ConditionalExpectation.lean`, `ConditionalVariance.lean`, `IndependentVariance.lean` | Review the finite-centering dependency before moving nine theorems |
| Weighted integrals | `Interpretation/WeightedBounds.lean` | A small independent group of three generic measure inequalities |
| Independence and uniform indices | `Probability/Exogeneity.lean`, `UniformIndices.lean` | Separate generic probability facts from treatment names and dyadic combinatorics |
| Absolute continuity | `Interpretation/AbsolutelyContinuousCalculus.lean`, `AbsolutelyContinuousCovariance.lean` | Defer until the threshold-calculus dependency structure is reviewed |

The FWL group is for `Fin n → ℝ` observations with an intercept and two scalar regressors. Unique minimization requires positive centered treatment energy and positive residualized exposure energy. The least-squares comparison from normal equations has weaker premises and must retain them. The group does not provide arbitrary regressor matrices, weighted least squares or a singular-regression coefficient selection. Do not add those generalizations during a move.

The generic score identity permits arbitrary reference coefficients. Its residual is not assumed to have zero mean or conditional mean. The paper's stochastic residual identification and score approximation remain separate obligations.

`ConditionalExpectation.lean` imports `Algebra.Centering` for its sample-mean and sample-centering lemmas. The variance modules inherit that dependency. Either extract the finite algebra first or separate those two lemmas from the generic conditional-moment results in a reviewed change. `UniformIndices.lean` similarly combines generic uniform integration with ordered pairs and triples and imports `Algebra.Dyadic`. Avoid bringing that entire dependency chain into ELU to obtain a few generic integration facts.

## Material that stays in Bilinear

Keep the manuscript snapshots, source correspondence cards, paper result registries, model data, primitive assumptions, selected-index constructions and final paper assemblies in Bilinear. In particular, retain `InterpretationModel.lean`, `ModelSelections.lean`, `SelectedPopulation.lean`, `SourceRegressions.lean`, the source moment modules, `SourceInterpretation.lean`, `SequenceInterpretation.lean`, `ACInterpretation.lean` and `OffDiagonalModel.lean`.

`Interpretation/Population.lean` studies expected sample-profiled loss. It minimizes the intercept separately in each sample before taking expectation. It is neither ordinary unconditional population OLS with one fixed intercept nor the expectation of sample FWL coefficients. Keep the module in Bilinear until a separate contract establishes a useful general interface and precise name.

`Interpretation/Weights.lean` contains generic threshold mathematics together with paper kernel normalizations. `Probability/ConditionalColumnMean.lean` identifies the actual selected dyad and column conditional means. Neither should be moved wholesale as part of the first probability group.

Later AC extraction must preserve the distinction between Lebesgue-a.e. derivatives and probability-a.e. conditional-mean versions. The all-realized-point rectangle identity comes before integration under the observation law. A Lebesgue-null set can have positive probability under an atomic law. Retain the kink example with an atom at the nondifferentiable point, and retain the proof of regression integrability from the AC representation. These results assume the stated regularity of selected functions. They do not construct a general interpolation scheme or show that arbitrary interpolants meet the assumptions.

## Establish provenance before changing source validation

Bilinear currently validates exact certified source hashes, declaration lists, historical source references and root imports. Replacing an old module with an import or adapter would change its bytes even if the mathematics stayed identical. Updating an old hash to the new file would misrepresent the historical verification.

Before replacing any protected module or changing how its ledger is validated, add a new, versioned migration record. Its schema and validator should represent both the historical Bilinear result and its new implementation. Keep the old ledgers and evidence byte for byte. Resolve their original proof files against the immutable source commit, rather than pretending that an adapter was the historically checked proof. Do not rewrite an old verification date, command, count or hash to describe a new build.

Each migrated declaration needs a record containing the original repository commit, path, hash and full declaration name, the exact ELU commit and file hash, the existing ELU declaration, and any Bilinear compatibility declaration. Record the statement comparison, proof dependencies, review and actual verification evidence separately. The source inventory here is the starting point for that record, not evidence that migration has occurred.

The new validator must fail for a missing source blob, changed historical evidence, an unpinned destination, a nonexistent declaration, an incomplete mapping or a completed status without the required evidence. Add checks that deliberately exercise these failures before altering existing ledger validation. Historical counts should remain attached to their historical builds. New counts should distinguish authored declarations, generated declarations and imported dependencies.

Only after this provenance support is in place should a migration change replace a selected current Bilinear implementation with an adapter. The old proof bytes must remain recoverable from the recorded immutable baseline. The maintained implementation should then live in ELU, with Bilinear using the pinned dependency and compatibility declarations. Avoid maintaining two independent current proof copies.

## Preserve statements through adapters

Prepare a contract for every exported definition and theorem before changing imports. Compare elaborated types, not just theorem names or pretty-printed summaries. Include universe parameters, implicit and explicit arguments, typeclass premises, measurability, integrability, a.e. measures, quantifier order, positivity assumptions and conclusions.

When only the namespace changes, prefer a transparent compatibility definition or a theorem that directly applies the ELU result with the old Bilinear type. Check the old public statement against the new theorem after translating definitions. When definitions are not definitionally equal, prove the necessary equalities or two-way equivalences. A one-way implication is insufficient evidence that a proposition-valued interface has been preserved. Do not regard a successful build as a substitute for this statement comparison.

For the probability structures, compare the measurability fields and the exact tail and conditional-distance fields. For kernel results, preserve the reference law, the measure governing a.e. equality and the scope of simultaneous threshold identities. For any later FWL adapter, preserve regressor argument order, total-division behavior and the hypotheses that establish the intended minimizer interpretation.

Keep a small consumer file that uses only the proposed ELU public imports and applies each exported interface. Also compile applications through the preserved Bilinear names. A generalization or a change in premises should have its own mathematical contract and review after the extraction is accepted.

## Acceptance for a later extraction

1. Confirm the baseline source and evidence hashes and the agreed destination API. Record any later source commit as a new baseline rather than overwriting this inventory.
2. Build the candidate ELU modules independently with warnings rejected and a complete certified root import list. ELU must not import Bilinear.
3. Check statement equivalence and all compatibility adapters. Audit the transitive axiom closure against `propext`, `Classical.choice` and `Quot.sound` and reject unfinished proofs or custom mathematical axioms.
4. Port the relevant probability examples with every premise discharged. Preserve changing sample spaces, shrinking deterministic scales, rare-disagreement transfer, conditional-event identities and the constant-kernel distance check. Examples establish their stated cases, not a CLT for the paper.
5. Pin Bilinear to the exact accepted ELU commit and run its full `python3 scripts/check.py` acceptance command. Make its inventory and axiom checks account for the new dependency without silently dropping imported results from coverage.
6. Replay the migrated ELU modules and the affected Bilinear modules through the pinned project kernel-checking process. Record the distinction between replay relative to imported dependencies and an independently implemented kernel.
7. Record exact revisions, commands, results, reviewer scope and any remaining limitations in the new provenance layer. Update current dependency documentation without changing historical evidence or paper theorem statuses.

The migration is accepted only when both projects and the statement-preservation checks pass. A successful source inventory or standalone ELU build is insufficient. No destination build, equivalence proof, axiom audit or downstream acceptance has been run for this proposal.

## Paper status remains unchanged

At the recorded baseline, M1 has a closed proof and passed automated checks for `Bilinear.interpretation_sequence_ac`. Its scope includes selected jointly measurable actual conditional-mean versions satisfying coordinatewise AC and genuine Lebesgue-a.e. derivative assumptions, together with the explicitly authorized positive actual interaction variance. It derives the actual moment bounds and denominator control. It permits zero between variance. Human expert mathematical review remains separate from the recorded agent review and automated checks.

M2 remains `not_started` with no main endpoint. The quantitative martingale Gaussian approximation E3 remains an open proof or compatible-library obligation, including its conditional application. The first probability group does not close either result. The proposed conditional Gaussian transfer milestone should be specified and proved after the extraction, with its leading-term Gaussian approximation remaining an explicit input until independently established.

## Acceptance-driver detail discovered during setup

ELU direct compiler calls inspect JSON diagnostic severity because the pinned compiler can return success for a deprecated-module warning even with `warningAsError`. Bilinear currently uses that option for its diagnostic and example calls. Extend its driver to enforce the same warning policy during migration. This does not change the checked mathematical statements or axiom closure.
