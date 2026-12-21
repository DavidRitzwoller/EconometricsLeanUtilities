# Theorems from the literature

Use this catalog for a cited theorem that a paper would otherwise take as a mathematical input. A proof can span many work sessions. The statement stays available to applications while each proved step is checked independently.

| Entry | Source and scope | Lean target | Proof status |
|---|---|---|---|
| [L1 · Haeusler](results/L1-haeusler.md) | Mourrat, Theorem 1.1 at $p=2$ | [HaeuslerFourth](../ELU/Literature/Haeusler/Statement.lean) | [Proved at p = 2](../ELU/Literature/Haeusler/Theorem.lean), independent review pending |
| [L2 · Muirhead](results/L2-muirhead.md) | Theorem 1.2.11(a), coordinate regression | [GaussianCoordinateRegression](../ELU/Literature/Muirhead/Statement.lean) | [Proved for specified coefficients](../ELU/Literature/Muirhead/Theorem.lean), independent review pending |
| [L3 · Gärtner–Ellis](results/L3-gartner-ellis.md) | Dembo and Zeitouni, Theorem 2.3.6(c), Remark (a) | [QuadraticGartnerEllis](../ELU/Literature/GartnerEllis/Statement.lean) | [Proved for the quadratic limit and unit half-lines](../ELU/Literature/GartnerEllis/Theorem.lean), independent review pending |
| [L4 · Berry–Esseen](results/L4-berry-esseen.md) | Feller, volume II, XVI.5, Theorem 2 | [BerryEsseen](../ELU/Literature/BerryEsseen/Statement.lean) | [Proved at a uniform absolute constant](../ELU/Literature/BerryEsseen/Theorem.lean), independent review pending |
| [L5 · Isserlis](results/L5-isserlis.md) | Isserlis (1918), as stated by Munthe-Kaas, Verdier and Vilmart, Theorem 1 | [Isserlis](../ELU/Literature/Isserlis/Statement.lean) | [Proved at every order](../ELU/Literature/Isserlis/Theorem.lean), independent review pending |
| [L6 · Muirhead](results/L6-muirhead-direction.md) | Theorems 1.5.6 and 1.5.7(ii), rank-one moments | [GaussianDirectionMoments](../ELU/Literature/MuirheadDirection/Statement.lean) | [Moment product proved](../ELU/Literature/MuirheadDirection/Theorem.lean), independent review pending |
| [L7 · Tsybakov](results/L7-pinsker.md) | Lemma 2.5(i), event bound | [ExponentialPinsker](../ELU/Literature/Pinsker/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/Pinsker/Theorem.lean), independent review pending |
| [L8 · Devroye, Mehrabian and Reddad](results/L8-gaussian-tv.md) | Theorem 1.1, diagonal upper bound | [GaussianTVUpper](../ELU/Literature/GaussianTV/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/GaussianTV/Theorem.lean), independent review pending |
| [L9 · Janson](results/L9-janson.md) | Theorems 2.6, 4.5 and 4.9, real finite dimensions | [GaussianChaosTransfer](../ELU/Literature/Janson/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/Janson/Theorem.lean), independent review pending |
| [L10 · Veraar](results/L10-veraar.md) | Corollary 3.5, equation (3.9) | [EvenGaussianContraction](../ELU/Literature/Veraar/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/Veraar/Theorem.lean), independent review pending |
| [L11 · Tsybakov](results/L11-two-priors.md) | Theorem 2.15(i), equation (2.102) | [TwoPriorLower](../ELU/Literature/TwoPriors/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/TwoPriors/Theorem.lean), independent review pending |
| [L12 · Muirhead](results/L12-muirhead-quadratic.md) | Proof of Theorem 1.4.2, equation (1) | [GaussianQuadraticTransform](../ELU/Literature/MuirheadQuadratic/Statement.lean) | [Proved for the stated specialization](../ELU/Literature/MuirheadQuadratic/Theorem.lean), independent review pending |

## Finding reusable inputs

| Need | Import or entry point | Scope |
|---|---|---|
| Joint Gaussian independence | `Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence` | `HasGaussianLaw.indepFun_of_covariance_eval` uses characteristic functions for zero cross-covariance |
| Finite product laws | [P18](results/P18-gaussian-product.md) | Gaussian families and covariances of coordinate transforms |
| Exponential change of measure | [P23](results/P23-scaled-cgf.md) | Mathlib tilted measures, Chernoff bounds and the shifted cumulant formula |
| Doob threshold inequality | `Mathlib.Probability.Martingale.OptionalStopping` | `MeasureTheory.maximal_ineq` for nonnegative submartingales |
| Weighted martingale isometry | [P11](results/P11-martingale-maximal.md) | Second moments on a subset, tested against a bounded predictable weight |
| Doob second-moment inequality | [P11](results/P11-martingale-maximal.md) | Absolute partial sums, including conditioning on initial information |
| Permutation moments and sampling | [P12](results/P12-permutation-moments.md) | Exchange identities, finite Monte Carlo averages and a half-mean probability lower bound |
| First-order variance inequality | [P14](results/P14-first-order-variance.md) | Centered scores, additive rows and symmetric weights |
| Finite-order bilinear inequality | [P13](results/P13-finite-order-bilinear.md) | Local sums of order at most four, leave-one-out means and symmetric weights |
| Bounded quadratic forms | [P5](results/P5-quadratic-forms.md) | Native exponential estimate for symmetric matrices with controlled absolute row sums |
| Conditional Gaussian coverage | [P2](results/P2-conditional-transfer.md) | Closed intervals with random radii, conditional event bounds and extra simulation randomness |
| Gaussian derivatives and concentration | [P10](results/P10-gaussian-bounds.md) | Spatial Taylor bounds, variance changes and inverse quadratic weights |
| Deterministic identities | [FiniteSums](../ELU/Algebra/FiniteSums.lean) and [TaylorCubic](../ELU/Analysis/TaylorCubic.lean) | Initial segments and scalar Taylor expansion, independent of probability |

Check the pinned Mathlib for the exact form first. Document an upstream result here if a proof will use it directly. Give a new reusable estimate a subject module, an example and a subject result card. Record the exact specialization and constants on that card. Put the verification for a particular row or stopping rule in the cited theorem’s proof family. Link the subject card from the proof blueprint and distinguish the estimate from its application.

## Where work belongs

- **Cited theorem.** Give one independently usable result or closely related family a stable key under `ELU/Literature/<Key>/`. Put the proposition in `Statement.lean`, proof steps in descriptive modules and the eventual proof endpoint in that family. Use the `ELU` namespace. Identify the specific result with an L-number even when a later paper restates it.
- **Reusable tools.** Put generally useful mathematics in subject modules such as `ELU/Probability/`. Keep those foundations independent of the cited result. A subject adapter may import the literature statement to derive consequences. Keep old public imports working when moving a statement.
- **Paper.** Keep model assumptions, choice of normalization for the application, and verification of the theorem’s hypotheses in the paper repository. A theorem used as a hypothesis must stay visible in the downstream claim until discharged.

## From citation to proof

1. **Check the source.** Search pinned Mathlib and ELU. Read the exact version used and record its URL, locator and attribution. Distinguish an original result from a restatement. Copy the [literature card](../templates/literature-result.md) into `docs/results/` and add one row above. Compare quantifier order, exceptional sets, constants, moment conditions and boundary cases.
2. **Specify the target.** Define a named proposition in Lean. Record the intended signature of the final theorem, including existence and uniformity of constants. Until proved, pass the proposition explicitly. Never insert an axiom or an unfinished proof. Maintain a short proof blueprint in the card. Identify each conditional implication and the next open mathematical obligation.
3. **Register the work.** Follow L1 in [the registry](../registry/results.json). Give every family module one L-card owner, a root import and its ordinary module record. A paper citation describes the mathematics. Code written in ELU still has native source provenance. List the source, URL, locator, specialization, target, example, proof status, endpoint and review in the literature record. Maintain a direct-import example with substantive hypotheses discharged.
4. **Check the change.** Run the inventory check and targeted development checks from the repository root. Replace L1 paths below with the affected modules and examples. Update source hashes and counts only for changed records. Use the [verification guide](VERIFICATION.md) for compiled audits, integration and release evidence.

```sh
python3 scripts/check.py --inventory-only
python3 scripts/check.py dev ELU.Literature.Haeusler.Blocks examples/Haeusler.lean
```

5. **Close the result.** Use `not_started`, `in_progress` or `conditional` with a null endpoint while an input is open. For `closed`, register the actual theorem and compile an example assigning it to the promised full type without an extra hypothesis. Check the transitive axiom audit and review the statement against the source. Update the card, catalog and affected adapters. Record review separately. A successful build cannot verify a citation or the intended scope of a theorem.

The inventory checks ownership, required metadata, target and endpoint names, and example imports. Mathematical equivalence and the absence of unintended assumptions require inspection of the theorem type. Follow the [existing workflow](WORKFLOW.md) for branches and downstream pins. A literature entry does not trigger a new branch, version, or paper update.
