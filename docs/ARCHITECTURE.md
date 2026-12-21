# Library layout

[Find a result](results/README.md) · [Cited theorems](LITERATURE.md) · [Changed imports](MIGRATION.md) · [Verification](VERIFICATION.md)

## Where to look

| Directory | Contents |
|---|---|
| [Algebra](../ELU/Algebra) | Finite regression identities, [projections](../ELU/Algebra/Projections), [matrices](../ELU/Algebra/Matrices), [finite sums](../ELU/Algebra/FiniteSums), [permutations](../ELU/Algebra/Permutations) and [tensor products](../ELU/Algebra/TensorProducts). |
| [Analysis](../ELU/Analysis) | [Inequalities](../ELU/Analysis/Inequalities), [differentiation](../ELU/Analysis/Differentiation), [Fourier analysis](../ELU/Analysis/Fourier), [interpolation](../ELU/Analysis/Interpolation) and [series](../ELU/Analysis/Series). |
| [Probability](../ELU/Probability/README.md) | Conditioning, moments, distributional comparisons, resampling and dependent sums. |
| [Gaussian methods](../ELU/Probability/Gaussian/README.md) | Gaussian arrays, their moments and Gram matrices, changes of law, characteristic functions and chaos. |
| [Asymptotics](../ELU/Asymptotics) | [Stochastic order](../ELU/Asymptotics/StochasticOrder), [rates](../ELU/Asymptotics/Rates), [normal approximation](../ELU/Asymptotics/NormalApproximation) and [moderate deviations](../ELU/Asymptotics/ModerateDeviations). |
| [Statistics](../ELU/Statistics) | [Regression](../ELU/Statistics/Regression), [covariance estimation](../ELU/Statistics/Covariance), [decision theory](../ELU/Statistics/Decision), [selection](../ELU/Statistics/Selection) and [empirical distributions](../ELU/Statistics/EmpiricalDistributions). |
| [Literature](../ELU/Literature) | Statements and proofs organized by source. The [literature guide](LITERATURE.md) records each specialization, reference and proof status. |

The [root module](../ELU.lean) publicly imports each maintained module once. Importing an individual module uses the same `ELU` namespace. The release paths at the top of `Algebra`, `Analysis` and `Probability` remain available for existing consumers.

## Choosing a home for new work

1. Search the [subject guides](results/README.md), the [registry](../registry/results.json) and pinned Mathlib. Identify what a second application could use and what inputs it would need.
2. Put a definition or theorem here when its statement and an example can be understood independently of the motivating paper. For instance, [projection onto constants](../ELU/Algebra/Projections/MeanProjection.lean) and [sparse row bounds](../ELU/Algebra/FiniteSums/SparseWeights.lean) make sense for any finite sample. Keep a particular estimator's choice of thresholds, tuning constants, index cases, and assembly of those bounds with its proof in the consuming project.
3. Give a general argument its own module when multiple callers need a selective import. Keep short, closely related lemmas together. An auxiliary calculation used solely to prove a library theorem can live with that theorem.
4. Place a cited mathematical target in `Literature` and its general inputs in the subject directories. Keep the direction of dependency from a consumer to this library. Library statements, examples and documentation must be intelligible without access to a consumer.

## Maintaining the subject guides

Every module has one result card. The [registry](../registry/results.json) stores the identity, scope, source paths and checksums. Its `catalog` entry records the subject, role, an entry declaration, and one or more compiled examples. One card can span several mathematical directories. Use the nearest existing family when adding a lemma to an established argument.

| Role | Criterion |
|---|---|
| `result` | A natural starting point for a new application. |
| `support` | A useful intermediate estimate or representation with its own scope. |
| `detail` | A specialized step in the proof of a general library result. The card identifies the surrounding argument. |

The editor chooses the role by reading the statement. Use the exact declaration name including its namespace. Each example should import a module from the card directly. Preserve the stable card identifier and update its statement, proof blueprint and sources. Edit the introductions of the affected subject guides, then refresh the tables and check the index.

```sh
python3 scripts/catalog.py --write
python3 scripts/check.py --inventory-only
```

The [compatibility record](../registry/compatibility.json) contains released import paths and names by declaration kind, and reserves identifiers of retired development families. The [identifier lookup](results/IDENTIFIERS.md) is an aid to readers following earlier references. Maintain it when adding, moving or retiring a family. The checks on names are separate from comparing types and testing downstream uses.
