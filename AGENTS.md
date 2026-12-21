# ELU · instructions for new chats

Reuse the designated development branch for the current workstream. Consult [workflow](docs/WORKFLOW.md), [versioning](VERSIONING.md) and [standards](STANDARDS.md) before editing.

## Working agreement for every chat

- Inspect `git status --short --branch` before editing. Preserve other work. Reuse the designated development branch across sessions. Switch from a clean main to the existing branch before editing. If another workstream is active, inspect it first.
- Routine changes, targeted checks, coherent commits and substantive pushes to the existing working branch are authorized. A request to proceed authorizes the described work. Creating another branch, merging, tagging or publishing a release, upgrading Lean or Mathlib, changing access or visibility, or sending external messages each require explicit owner instruction. A standing milestone instruction covers its stated scope.
- Use one agent for routine work. Split independent mathematical tasks or substantial reviews only when useful. Use focused checks while editing. Stop after the requested work and appropriate checks. Avoid repeated audits, polling, new reports or version bumps at routine checkpoints.
- Run `python3 scripts/install_hooks.py` once in a new clone after checking out the development branch. GitHub requires a verified PR into main. Preserve active working branches. No direct main pushes.

## Check what changed

Use the [subject guides](docs/results/README.md) and [layout](docs/ARCHITECTURE.md) to choose a home for reusable mathematics. Leave downstream choices of estimators, tuning sequences, index partitions and specialized probability calculations with the application. A lemma that supports a general library result can live in that result's family. Preserve the import paths, declaration names and identifiers in [the compatibility record](registry/compatibility.json).

For a new family add its card, source inventory and catalog fields, direct-import example, guide introduction and [identifier lookup](docs/results/IDENTIFIERS.md) entry. Run `python3 scripts/catalog.py --write` to update the tables. The inventory check validates them.

Use `python3 scripts/check.py dev ELU.Algebra.LeastSquares examples/LeastSquares.lean` with the actual affected modules and examples. Use `python3 scripts/check.py --inventory-only` for links, registry entries and source hashes. For checker changes, run the relevant tests. Check affected consumers when an interface or pin changes.

These [focused checks](docs/VERIFICATION.md) suffice for development commits and pushes. Reuse passing evidence for unchanged inputs. CI runs integration on the current PR merge candidate and again on each push to `main`. Reserve local full checks for explicit requests, unresolved verification problems or an authorized release. Plain `python3 scripts/check.py` runs full acceptance. No check publishes anything.

## Cited theorems

For a substantial result from another paper, read [the literature workflow](docs/LITERATURE.md) and the relevant L-card before editing. Use `ELU/Literature/<Key>/` for the statement and its proofs. Keep reusable inequalities and identities in subject modules. Follow the [input index](docs/LITERATURE.md#finding-reusable-inputs) for existing Mathlib results, subject cards and examples. Preserve explicit open hypotheses and update the proof blueprint, example and registry together.

## Mathematical safeguards

- Search the pinned Mathlib first. Check exact definitions, hypotheses, quantifiers, uniformity, conditioning, null sets and boundary cases. Separate primitive hypotheses, technical conditions and unproved inputs. Document discrepancies before altering scope.
- No unfinished proofs, custom axioms or Scratch imports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed transitively. Root imports and the registry cover all modules, declarations and examples. Keep the result card, nonvacuous application and review status current. Distinguish targeted compilation, acceptance, mathematical correspondence and human review.
- New ELU modules use `"source_provenance": {"kind": "native"}`. Keep extraction records, source hashes and verification evidence intact. Never edit maintained work in `.lake`. Preserve the pinned environment. Keep private applications and workspace details outside the library.
