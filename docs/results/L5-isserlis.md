# L5 · Isserlis’ formula

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`isserlis`](../../ELU/Literature/Isserlis/Theorem.lean)

## Source and scope

Leon Isserlis (1918), [On a formula for the product-moment coefficient of any order of a normal frequency distribution in any number of variables](https://doi.org/10.1093/biomet/12.1-2.134), Biometrika 12, 134–139. Original attribution and publication details checked. For the exact mathematical formulation we checked Hans Munthe-Kaas, Olivier Verdier and Gilles Vilmart, [A short proof of Isserlis’ theorem](https://www.unige.ch/~vilmart/paper_isserlis.pdf), March 7, 2025, p. 1, Theorem 1, equation (1). The Lean proof uses a rotation of two copies and induction.

## Statement correspondence

The [target](../../ELU/Literature/Isserlis/Statement.lean) is `ELU.isserlis (Ω I J : Type*) [MeasurableSpace Ω] [Finite I] [LinearOrder J] : Isserlis Ω I J`. The Gaussian vector has a finite coordinate set $I$ and mean zero. A finite set of positions in $J$ and a map to $I$ specify the factors. Distinct positions can refer to the same coordinate. No positive-definiteness assumption is needed. Every pairing has one partner of the least remaining position. The recursion in `pairingSum` enumerates the partners and removes both positions, so it counts each pairing once. The empty product contributes one. A singleton gives an empty sum, so odd moments vanish.

## Proof blueprint

1. Use the finite moment and differentiation rules of [P41](P41-affine-product-moment.md) to differentiate a product of affine functions.
2. Use [P42](P42-gaussian-copies.md) to show independence of $V-tU$ and $U+tV$ for two copies $U,V$.
3. [Factor the mixed expectation](../../ELU/Literature/Isserlis/Recursion.lean) by independence. Differentiate at zero. Each differentiated factor contributes the covariance with the distinguished coordinate times the remaining moment.
4. [Apply the recursion](../../ELU/Literature/Isserlis/Theorem.lean) by induction on the number of positions.

## Verification and review

Statement checked against equation (1) by Codex. The [example](../../examples/Isserlis.lean) assigns the proof to the full target and gives the moment of any order of one standard normal draw as a pairing count. Statement, proof and direct example passed focused compilation. The root build and compiled axiom audit passed. Run `python3 scripts/check.py dev examples/Isserlis.lean`. Independent review pending. Development API.
