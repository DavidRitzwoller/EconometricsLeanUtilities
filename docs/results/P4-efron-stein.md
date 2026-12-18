# Conditional Efron–Stein

[ELU.efronStein_conditional](../../ELU/Probability/EfronStein.lean) takes a finite independent family X of measurable observations, a measurable real response Y = f(X) in L², and a set s of coordinates to replace. The marginal laws may differ. The measurable statistic T must reveal each coordinate outside s and be unchanged by replacing any single coordinate in s. Write Z = T(X).

    E[(Y − E[Y | Z])²] ≤ ½ Σᵢ∈s E[(Y − f(X⁽ⁱ⁾))²].

Each replacement uses coordinate i from a second independent vector on the product space. The [swap argument](../../ELU/Probability/Replacement.lean) bounds the energy of replacing the block by the sum of singleton energies. Factoring the conditional mean through Z leaves each singleton difference unchanged. Fubini and conditional orthogonality identify the centered block energy with twice the left side. The empty block gives zero.

This is the integrated first-order bound. It asserts neither an almost-sure conditional inequality nor a higher-order difference bound. The [two-coordinate example](../../examples/EfronStein.lean) conditions on the first observation. Development proof pending independent statement review.
