# L3 · Gärtner–Ellis for a quadratic limit

[Large and moderate deviations](topics/deviations.md) · [`quadraticGartnerEllis`](../../ELU/Literature/GartnerEllis/Theorem.lean)

## Source and scope

Amir Dembo and Ofer Zeitouni, [Large Deviations Techniques and Applications](https://doi.org/10.1007/978-3-642-03311-7), second edition, corrected printing (2010), pp. 43–45, Assumption 2.3.2, Theorem 2.3.6(c) and Remark (a). The proof follows the upper bound and the exposed point argument for the lower bound on pp. 48–50, in particular (2.3.13)–(2.3.15). This entry covers the two unit half-lines for the scalar quadratic limit. It does not claim the full large deviation principle.

## Statement correspondence

The [target](../../ELU/Literature/GartnerEllis/Statement.lean) is `ELU.QuadraticGartnerEllis T Ω`. For real measurable variables $X_i$ under probability laws on possibly different spaces and a speed $v_i$ tending to infinity, require for each real $t$ eventual integrability of $\exp(v_itX_i)$ and convergence of the log moment divided by $v_i$ to $t^2/2$. Eventual integrability makes finiteness explicit because Lean's integral is total. The speed is eventually positive. The filter can be the ordinary sequence filter or a filter encoding uniformity.

The quadratic limit is smooth with full domain. Its convex conjugate is $x^2/2$. Each of the two closed half-lines starting at $1$ and $-1$ and extending outwards has the same infimum $1/2$ as its interior. The two probabilities are eventually positive, and their logarithms divided by the speed converge to $-1/2$.

## Proof blueprint

1. [P23](P23-scaled-cgf.md) verifies the exponential change of measure and the shifted limiting cumulant. Use tilt $1+δ$ for $δ>0$.
2. [LowerBound](../../ELU/Literature/GartnerEllis/LowerBound.lean) uses parameters $-δ$ and $δ$ for the shifted law to show that at least half the mass eventually lies in $[1,1+2δ]$. Undo the tilt there. The normalized lower bound tends to $(1+δ)^2/2-(1+δ)(1+2δ)$, which approaches $-1/2$ as $δ$ decreases to zero.
3. [Theorem](../../ELU/Literature/GartnerEllis/Theorem.lean) applies Chernoff's inequality at parameter one for the upper bound. Reflection gives the lower tail. No symmetry assumption is needed.

## Verification and review

`ELU.quadraticGartnerEllis` proves the stated target for arbitrary index and sample types. The [example](../../examples/GartnerEllis.lean) checks the exact type and derives the upper-tail exponent for normal laws with variance reciprocal to an arbitrary diverging speed. Focused compilation, the example, inventory, root build and compiled transitive axiom audit passed. Codex reviewed the specialization against the source. Proof closed, API experimental, independent human review pending.
