# ELU — Econometrics Lean Utilities

A private Lean library for reusable econometric mathematics and substantial probability results used in research papers.

The [registry](registry/results.json) lists the modules and declarations in this checkout. The regression and conditional-moment migration adds 40 theorems and eight definitions to the first probability release. The first probability group comes from Bilinear commit `f8e74d2c1f33151c5f1d2d417027b1cd65609911`. The eight regression and conditional-moment modules come from `b628e1056715b5b43caeadf67b4c68dda1bd78cc`. Their statements and proof bodies are preserved apart from namespace and internal imports. It supplies convergence-to-zero tools on varying probability spaces and measurable conditional CDF distances. The conditional Gaussian predicate specifies a target and does not establish a CLT.

The [literature catalog](docs/LITERATURE.md) tracks cited results, their Lean statements and open proofs. [Haeusler’s bound](docs/results/L1-haeusler.md) is proved at p = 2 with a uniform constant in [`ELU.haeusler_fourth`](ELU/Literature/Haeusler/Theorem.lean).

The [Gaussian bounds card](docs/results/P10-gaussian-bounds.md) covers Taylor remainders, variance derivatives and concentration under a Gaussian CDF approximation. The [martingale maximal inequalities card](docs/results/P11-martingale-maximal.md) covers Doob’s conditional and unconditional second-moment estimates.

[Martingale approximation](docs/results/P9-martingale-approximation.md) reduces conditional Gaussian approximation to independent sections. The proved Haeusler bound supplies the quantitative input.

[Common conditional means](docs/results/P6-conditional-law.md) constructs one measurable version for all realizations of a state law.

[Permutation moments and sampling](docs/results/P12-permutation-moments.md) covers uniform permutations, independent draws and a second moment lower bound.

The [first-order variance inequality](docs/results/P14-first-order-variance.md) controls a weighted quadratic form when each row is additive in independent observations.

The [finite-order bilinear inequality](docs/results/P13-finite-order-bilinear.md) bounds the absolute first moment for sums of local functions of independent coordinates.

[Quadratic forms](docs/results/P5-quadratic-forms.md) gives exact moments, a Chebyshev bound and exponential tails under absolute row bounds for independent centered inputs.

[Conditional Efron–Stein](docs/results/P4-efron-stein.md) bounds expected conditional variance and third-order residual energy using independent replacements.

[Weighted centered sums](docs/results/P8-weighted-projection.md) allows repeated sets of indices and unequal second moments.

[Directed order-three sums](docs/results/P7-triple-projection.md) gives the pair projection and a second moment bound for the remainder.

[Order-two U-statistics](docs/results/P3-u-statistics.md) covers the Hoeffding projections and exact iid variance.

[Conditional Gaussian transfer](docs/results/P2-conditional-transfer.md) proves stability under negligible perturbations, including random scales positive with high probability. It also gives conditional coverage for closed intervals with information-dependent radii.

## Start here

For Bilinear work, resume `codex/bilinear`. In a fresh clone use `git switch codex/bilinear`, then `python3 scripts/install_hooks.py`. See [new chat instructions](AGENTS.md). Check just the current module and example with `python3 scripts/check.py dev ELU.Algebra.LeastSquares examples/LeastSquares.lean`. Integration and release are separate owner decisions.

| Your task | Guide |
|---|---|
| Read the mathematical contracts and examples | [Probability utilities](docs/results/P1-probability-utilities.md) and [regression and moments](docs/results/R1-regression-moments.md) |
| Understand the package and its boundaries | [Architecture](docs/ARCHITECTURE.md) |
| Work on ELU and a paper together | [Development workflow](docs/WORKFLOW.md) |
| Begin another formalization project | [Formal workspace guide](docs/FORMAL_WORKSPACE.md) |
| Contribute a result | [Contribution guide](CONTRIBUTING.md) and [result template](templates/result-card.md) |
| Review a mathematical proof | [Standards](STANDARDS.md) |
| Understand versions and dependencies | [Versioning](VERSIONING.md) |
| Find planned work | [Roadmap](ROADMAP.md) and [migration plan](docs/MIGRATION.md) |
| Reproduce the checks | [Verification](docs/VERIFICATION.md) |

## Use the library

```lean
import ELU.Algebra.FWL
import ELU.Algebra.ScoreIdentity
import ELU.Probability.ConditionalExpectation
import ELU.Probability.ConditionalVariance
import ELU.Probability.Convergence
import ELU.Probability.ConditionalLaw
import ELU.Probability.ConditionalApproximation
```

`ELU.lean` imports all maintained modules. The exact declarations, source hashes, and original provenance are recorded in [the result registry](registry/results.json). Compiled examples under `examples/` show the current API and its scope.

## Reproduce the environment

Install Git, Python 3.8 or later, and [elan](https://github.com/leanprover/elan). Authenticate with GitHub using an account with access to this private repository. From its parent directory, run the following commands.

```sh
git clone --branch codex/bilinear git@github.com:DavidRitzwoller/EconometricsLeanUtilities.git
cd EconometricsLeanUtilities
python3 scripts/install_hooks.py
lake exe cache get
python3 scripts/check.py
```

Lean `4.37.0` and Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` remain pinned. Keep `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` together. Reproduction uses the committed manifest. Dependency updates are separate reviewed changes.

Acceptance runs validator regressions, checks every maintained module and declaration against the registry, builds with warnings rejected, audits transitive axioms, compiles examples, and replays ELU through Lean's kernel relative to pinned imports. Direct compiler checks inspect JSON diagnostic severity as well as the exit code.

## Research applications

ELU supplies reusable results. Paper repositories supply their models, manuscript snapshots, correspondence, and application proofs. The direction is Mathlib → ELU → paper. ELU builds without a paper checkout. Bilinear's migration record preserves old proof bytes and maps its compatibility declarations to a pinned ELU commit.

## Ownership and visibility

Owner and initial maintainer is David Ritzwoller. This repository is private. Existing ownership conventions are retained and no open-source license has been selected. See [rights and attribution](RIGHTS.md). Public release, access grants, and upstream submissions require the owner's instruction.

Package version `0.2.0` adds finite regression algebra and conditional moments. FWL covers an intercept and two scalar regressors under explicit variation conditions. General matrix OLS is outside this release. Git tags and verification records identify released commits and the evidence for each claim.
