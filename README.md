# ELU

Reusable Lean mathematics for econometrics research.

[Results by subject](docs/results/README.md) · [Source layout](docs/ARCHITECTURE.md) · [Cited theorems](docs/LITERATURE.md) · [Verification](docs/VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

Browse [probability](ELU/Probability/README.md), [Gaussian methods](ELU/Probability/Gaussian/README.md), [asymptotics](ELU/Asymptotics) or [statistics](ELU/Statistics). The subject guides link each result to a Lean declaration, assumptions, proof notes and examples. For an older reference, use the [identifier lookup](docs/results/IDENTIFIERS.md) or the [import map](docs/MIGRATION.md).

## Use ELU

With Lean `4.37.0` and repository access, add this dependency to `lakefile.toml` for the released library.

```toml
[[require]]
name = "ELU"
git = "https://github.com/DavidRitzwoller/EconometricsLeanUtilities.git"
rev = "v0.2.1"
```

The development guides include results added after `v0.2.1`. To use those results, select a verified commit on the development branch and set `rev` to its full hash. Run `lake update ELU`, inspect the manifest and commit the resulting `lake-manifest.json`. Import the module you need, or use `import ELU` for the full library.

```lean
import ELU.Algebra.FWL

#check ELU.fwl_minimizes
```

[Rights and attribution](RIGHTS.md)
