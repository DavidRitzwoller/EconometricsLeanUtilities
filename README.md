# ELU

Reusable Lean mathematics for econometrics research.

[Results and examples](docs/results/README.md) · [Verification](docs/VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

## Use ELU

With Lean `4.37.0` and repository access, add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "ELU"
git = "https://github.com/DavidRitzwoller/EconometricsLeanUtilities.git"
rev = "v0.2.1"
```

Run `lake update ELU` and commit the resulting `lake-manifest.json`. Import the module you need, or use `import ELU` for the full library.

```lean
import ELU.Algebra.FWL

#check ELU.fwl_minimizes
```

[Rights and attribution](RIGHTS.md)
