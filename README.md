# Econometrics Lean Utilities (ELU)

ELU is a Lean 4 library for econometrics. It collects proofs of results in regression, probability, and asymptotic theory so researchers can reuse them across papers.

Start with the [results by subject](docs/results/README.md). Each guide links to the assumptions, the Lean proof, and examples that show how to apply the result.

[Source layout](docs/ARCHITECTURE.md) · [Cited theorems](docs/LITERATURE.md) · [Verification](docs/VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

## Use ELU

ELU uses Lean `4.37.0`. Add the following dependency to your project's `lakefile.toml`. Replace `COMMIT` with the full Git hash of the ELU commit you want to use.

```toml
[[require]]
name = "ELU"
git = "https://github.com/DavidRitzwoller/EconometricsLeanUtilities.git"
rev = "COMMIT"
```

Run `lake update ELU` and commit the resulting `lake-manifest.json`. Import the module you need or use `import ELU` for the full library.

For example, the following Lean code displays the statement of the [Frisch–Waugh–Lovell theorem](docs/results/R1-regression-moments.md) for a regression with an intercept and two regressors.

```lean
import ELU.Algebra.FWL

#check ELU.fwl_minimizes
```

[Worked example](examples/FWL.lean) · [Citation](CITATION.cff) · [Apache 2.0 license](LICENSE)
