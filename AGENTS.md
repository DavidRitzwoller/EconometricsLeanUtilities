# Instructions for ELU contributors and agents

Read README.md, STANDARDS.md, VERSIONING.md, docs/WORKFLOW.md, and the relevant result card before implementation. ELU maintains eleven modules with 56 theorems, ten definitions, and two structures. See docs/results/P1-probability-utilities.md, docs/results/R1-regression-moments.md, and registry/results.json. The second migration is developed on `codex/regression-moments-migration`. The release preserves the existing mathematical scope.

1. Preserve the intended statement. Inspect actual definitions, all assumptions, quantifier order, uniform constants, conditioning information, null sets, and boundary cases. Document scope changes before implementing them.
2. Search the pinned Mathlib and compatible libraries first. Cite exact declarations and commits. Use familiar representations and the level of generality required by real applications.
3. Keep data, primitive hypotheses, technical prerequisites, and open derived inputs distinct. Never put the desired conclusion in an assumption bundle and describe it as proved from primitive conditions.
4. Maintained mathematical modules have no unfinished proofs or custom mathematical axioms. Only `propext`, `Classical.choice`, and `Quot.sound` may occur in their transitive axiom closure. Exploratory work must stay outside the public import closure.
5. Give every admitted result a card, exact declaration inventory, source provenance, compiled application, and review record. A proposed declaration remains null until it exists. Label conditional implications and outstanding source inputs explicitly.
6. The root imports every maintained ELU module. Every module and authored declaration must be registered and checked against its exact source hash and compiled defining module. Maintain nonempty mathematical audit coverage.
7. Assign one editor to each file during parallel work. Agree on shared interfaces before splitting proof tasks. Review returned statements and compiled dependencies directly.
8. Run `python3 scripts/check.py` before presenting proof changes as checked. Run appropriate inventory checks for documentation-only changes. Record commands actually completed, their revisions, and their limits.
9. Keep Lean and Mathlib upgrades separate from mathematical changes. Commit exact dependency revisions and the manifest. Do not modify `.lake/packages` as a source of maintained work.
10. Use `codex/` for agent-created branches. For concurrent projects, use independent clones or worktrees. Inspect the current branch and working tree before edits. Preserve other contributors' changes.
11. Preserve Bilinear's original source files, snapshots, hashes, and verification records until the migration provenance mechanism is implemented and checked. Extraction is a new verification event. New evidence must not rewrite an earlier claim.
12. Explain mathematical progress in plain language. Distinguish successful Lean checking, mathematical correspondence, and human review. Never attribute human sign-off to an agent.

The user has authorized the private repository and revision branch. Routine local development and private Git operations within the assigned task can proceed. New collaborators, public visibility, licensing changes, and external messages remain separate owner decisions. These instructions do not override explicit user authorization.
