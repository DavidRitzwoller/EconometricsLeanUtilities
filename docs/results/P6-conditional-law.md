# Common conditional means

[Conditioning and independent inputs](topics/conditional.md) · [`condExp_independent_input`](../../ELU/Probability/ConditionalMeanLaw.lean)

[ELU.exists_common_condExp](../../ELU/Probability/ConditionalMeanLaw.lean) starts with a probability law ν on a state space, a measurable statistic T and a measurable ν-integrable real response f. It constructs one measurable g such that, for every measurable V with law ν,

    g(T(V)) = E[f(V) | T(V)] almost surely.

The choice of g precedes the choice of V. The exceptional set may depend on V. This gives no pointwise claim at conditioning values of probability zero. A countable family admits a common full-measure event by intersection.

The proof factors the conditional expectation on the state space through T, then checks its defining set integrals under the pushforward identity. It needs no density or regular conditional distribution. The [example](../../examples/ConditionalMeanLaw.lean) compares two outcomes observed with the same regressor.

ELU.iid_reindex_law identifies the law of any finite injectively indexed subfamily of independent observations with common law ν as the product of copies of ν. Repeated indices are excluded.

For independent measurable X and Y and a jointly measurable real f with f(X,Y) integrable, `ELU.condExp_independent_input` identifies E[f(X,Y) | X] almost surely by integrating the second argument against the law of Y. Both input spaces may be arbitrary measurable spaces. The proof uses Fubini on preimages of conditioning events.

Development proofs pending independent statement review.
