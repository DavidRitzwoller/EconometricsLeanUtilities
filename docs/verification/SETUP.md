# Initial setup verification

Date is 18 December 2026. The checked foundation is commit `c2d9f1780236081a472fd357f4a9cb47f00f34d8` on `main`. Full local acceptance also passed on revision-branch commit `8852d9ec467fa52298ab30f79d04b7aa1027e9b4`, before this evidence-only refresh. The revision branch adds migration planning and this record. It does not extract a proof or add a paper dependency.

## Actual local checks

`python3 scripts/check.py` completed successfully with ten Python regressions, complete scaffold source/import inventory, warning-free Lean build, compiled transitive axiom audit, compiled environment example, and bundled kernel replay. The [acceptance transcript](SETUP-acceptance.txt) records the command output. The build traversed 1695 targets including cached dependencies.

The audit reports zero ELU declarations. This is the intentional package foundation. No new mathematical theorem or Bilinear CLT is claimed. The smoke example applies an existing Mathlib result. Kernel replay uses Lean's own kernel relative to imported dependencies and does not replay all Mathlib.

Local checks reuse the identical pinned Bilinear dependency cache through an ignored `.lake/packages` symlink. No absolute local path or Bilinear package is a committed ELU dependency. The GitHub workflow checks a fresh checkout with pinned public dependencies. Its run and conclusion must be inspected for the exact commit before reporting remote success.

Independent agent review found a source-inventory gap involving an imported helper outside ELU. The fix rejects untracked module locations and imports outside the audited library boundary. Ten maintained tests include the reported source failures and the compiler-warning enforcement. Meta-import variants are rejected. The compiler was also observed returning success for a deprecated-import warning, so both diagnostics and examples now check JSON severity in addition to the exit code. The actual warning probe was rejected by that wrapper. The revised inventory passed. These reviews are agent reviews. Human mathematical sign-off is not claimed.

All 62 source and evidence records in the migration inventory were compared against immutable Bilinear commit `f8e74d2c1f33151c5f1d2d417027b1cd65609911` and the unchanged working files. The proposal has null destination declarations and records no implemented migration. Local documentation links and equality of the tracked workspace guide with its Work/Formal convenience copy were checked.

## Checked source hashes

The following SHA-256 values bind this local record to its implementation. The checked implementation matches the source hashes below. The final evidence refresh changes documentation only.

| File | SHA-256 |
|---|---|
| `ELU.lean` | `21dd3a1491d90b0a4bb7c218ea7e1c871de4d046523537ff20492a764940b088` |
| `lakefile.toml` | `eca110f2846924e7830defcea16a9bb8ca8b0469e626098e7160c69394f35261` |
| `lean-toolchain` | `32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e` |
| `lake-manifest.json` | `b4d7e66f790f37e50b319fcccb45a06a6ee59b6245c46bad1055e5b518256443` |
| `scripts/check.py` | `fd566a4ba0581097099be041cae95682e7efd4fc1c20f160c34cb6bb1e04f836` |
| `scripts/Audit.lean` | `a04caed4d5c69f533149ec536ce4d4cb748bd69744d963b7c7aa49cd33a3fec6` |
| `tests/test_scaffold.py` | `90ec456ae12eb3fcaf2df04bf2dff6f4cfb5154a47c117c0dc8a947781d23d06` |
| `.github/workflows/ci.yml` | `83fb2ab80712b94f2e024e9511a638b34453b47d88e1d70c5a65efed0b6d27bc` |
| `examples/Smoke.lean` | `b0bf06d119be572e0f3cc256da1b62d5c2b9c457f05b97f748dd85381922df00` |

## Repository and branch

The private repository is [DavidRitzwoller/EconometricsLeanUtilities](https://github.com/DavidRitzwoller/EconometricsLeanUtilities). Visibility was checked as PRIVATE. The working branch is `codex/bilinear-revision`. The owner remains DavidRitzwoller and no organization, collaborator access, public site, license change, release tag, or proof migration is introduced.

The final main workflow is [run 50329290235](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/actions/runs/50329290235) for `c2d9f1780236081a472fd357f4a9cb47f00f34d8`. Consult its actual conclusion for remote verification. The revision branch runs the same acceptance command on its own head.
