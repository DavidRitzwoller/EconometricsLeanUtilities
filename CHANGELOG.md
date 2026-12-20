# Changelog

## Unreleased

- Bound the variance of weighted quadratic forms with centered scores and additive rows.

- Prove Haeusler’s truncation estimates at fourth moments, the bounded sign variance allocation and the reduction to the recursive CDF estimate. Complete bounded rows with independent signs, remove Gaussian smoothing and prove the replacement identity and pathwise block bounds. Estimates of the expected Taylor remainders remain open.

- Prove a telescoping comparison for martingales and the fifth-power error bound conditional on deterministic comparison functions. Constructing those functions remains open.

- Add the literature catalog, result template and inventory checks. Preserve the existing Haeusler import and reduce the fourth-moment bound to bounded predictable variation. Extend the stopped row by an independent fair sign. The Gaussian approximation for deterministic predictable variation remains open.

- Prove the conditional expectation formula for a response with an independent input.

- Bound the second moment of a conditionally centered sum with unequal weights.

- Prove the pair multiplicity and bound the second moment of the remainder for directed order-three sums.

- Construct a common conditional mean across realizations of a law and prove finite iid reindexing.

- Prove exact quadratic-form moments, a Gram identity and a tail bound under independence.

- Prove the integrated conditional Efron–Stein inequality for independent coordinates.

- Prove the order-two Hoeffding identity, degeneracy and exact iid U-statistic variance.

- Prove conditional rare-event control, Gaussian smoothing and transfer under asymptotic equivalence and random normalization.

- Reuse the assigned paper branch and require explicit integration and release decisions.
- Support native ELU modules, targeted development checks, pull request verification and local release reports.

## 0.2.0

- Add centering, residualization, least-squares comparison, finite FWL, and generic score identities.
- Add conditional-expectation, conditional Cauchy–Schwarz, and conditional-variance tools.
- Add 40 existing theorems and eight formula definitions, giving 56 theorems and 12 definitions/structures in 11 modules.
- Preserve v0.1.0 sources and evidence, and support successive extraction records and source baselines.
- Retain Bilinear formula definitions for proof-script compatibility and verify their values against ELU.

FWL retains its intercept-and-two-scalar-regressor scope and variation premises. No new CLT or matrix-regression theorem is introduced. Lean and Mathlib pins remain unchanged.

## 0.1.0

- Extract the convergence, conditional-law, and conditional Gaussian target modules into the ELU namespace, preserving 16 theorem statements and four definitions or structures.
- Port nine probability examples in addition to the environment smoke example.
- Replace the empty scaffold stage with a complete mathematical declaration registry and compiled audit.
- Preserve Bilinear's historical source and verify its adapters against the new package.

The Gaussian predicate defines a desired conclusion. This release supplies no paper CLT or quantitative martingale approximation. Lean and Mathlib pins are unchanged.
