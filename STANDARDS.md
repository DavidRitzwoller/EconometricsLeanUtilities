# Mathematical and development standards

## Statement design

Each substantial contribution begins with a mathematical contract. Record the objects, assumptions, exact conclusion, literature source, quantifier order, constants, exceptional sets, and intended applications. Expand every assumption structure during review. Distinguish a primitive condition from an estimate that still needs proof in an application.

The formal statement should be intelligible alongside conventional mathematical notation. Reuse Mathlib representations for measures, kernels, conditional expectation, independence, filtrations, and convergence. Document any additional representation and prove its connection to standard definitions. A result specialized to two regressors remains valuable with that scope clearly stated.

Treat total Lean definitions carefully. Division by zero, empty samples, singular designs, and conditional expectations outside their intended prerequisites require explicit interpretation. A compiled expression alone does not establish the mathematical meaning claimed in a paper.

## Proof admission

Maintained modules contain completed proofs. Their transitive axiom closures must be contained in `propext`, `Classical.choice`, and `Quot.sound`. Empty closures are welcome. Custom mathematical axioms, unfinished proofs, unchecked proof injection, native-computation proof axioms, and exploratory imports are excluded.

Source scans provide an early diagnostic. The compiled environment audit is the trust check for transitive axioms. The bundled `leanchecker` replays project declarations through Lean's own kernel relative to pinned imports. It does not provide an independently implemented kernel or a fresh replay of all Mathlib.

For substantial cited theorems follow the [literature workflow](docs/LITERATURE.md). An open result may be defined as a named proposition. Consequences may be proved with a clearly named theorem hypothesis and recorded as conditional. A literature citation does not create a verified formal dependency.

## Examples and applicability

Major APIs need a compiled example that discharges their substantive hypotheses. Include relevant degenerate cases and models witnessing that the assumptions are jointly satisfiable. Test atoms at derivative exceptional points when mixing Lebesgue-a.e. analysis with probability laws. Preserve conditioning on the full intended information and simultaneous null-set qualifications for supremum arguments.

Prefer the generality required by actual applications. Extraction should initially preserve the existing mathematical statement. Generalization, renaming of mathematical concepts, and dependency upgrades receive their own review.

## Documentation and review

Public definitions and substantial theorems have docstrings. Modules explain their mathematical content, important boundary behavior, and references. Follow [Mathlib's style](https://mathlib.org/contribute/style.html) and [documentation guidance](https://mathlib.org/contribute/doc.html).

Use the result-card template for substantial results. Review mathematical correspondence separately from Lean implementation and API quality. Record reviewer identity and whether the review was performed by an agent or a human. Expert review is especially valuable for major probability theorems, and must be recorded honestly when available.

| Dimension | Recorded states |
|---|---|
| Statement | inventoried, drafted, reviewed |
| Proof | not_started, in_progress, conditional, closed |
| Verification | unverified, checks_passed |
| Review | pending, agent_reviewed, human_reviewed |
| API | experimental, stable, deprecated |

These are separate dimensions. `closed` refers to the exact formal proposition. A paper application remains open until its own substantive hypotheses have been discharged.

## Verification and preservation

Use targeted development checks and the [integration and release gates](docs/VERIFICATION.md). The plain `python3 scripts/check.py` command retains full acceptance. All maintained modules must be built, imported, inventoried, and included in the compiled audit. All examples compile with warnings rejected. When an interface changes, check the downstream modules and examples that use it. Each consumer runs its full suite at its own integration and release gates.

For a mathematical release, record the source commit, exact dependency closure, command transcript, review record, examples, and affected downstream commits. Retain earlier evidence. Hashes detect drift and establish source identity. Mathematical equivalence requires review and, where possible, explicit adapter proofs.

Imported libraries remain part of the proof dependency closure. Audit all ELU declarations in ELU, and audit the paper's transitive dependencies in the paper. Replay each package separately. A paper's replay relative to imported ELU does not by itself recheck ELU's proofs.

The current library checks a complete maintained-module and declaration registry. The compiled audit checks recorded endpoint existence, kind, and defining module as well as all ELU transitive axioms. Document additional tools as planned until actually installed and run.
