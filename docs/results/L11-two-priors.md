# L11 · Two fuzzy hypotheses in total variation

[Statistical decision theory](topics/decision.md) · [`twoPriorLower`](../../ELU/Literature/TwoPriors/Theorem.lean)

## Source and scope

Alexandre B. Tsybakov (2009), [Introduction to Nonparametric Estimation](https://doi.org/10.1007/978-0-387-79052-7), §2.7.4, Theorem 2.14(i) and Theorem 2.15(i), pp. 126–128. The proof follows equations (2.99)–(2.102). Only the total variation version is used.

## Statement correspondence

[TwoPriorLower](../../ELU/Literature/TwoPriors/Statement.lean) quantifies over arbitrary measurable parameter and sample spaces, a family of probability laws measurable on each event, a measurable real functional, and two probability priors. With the book's $c=\zeta-\Delta$ and $s=\Delta>0$, the two good sets include their boundaries. An absolute difference bound $\alpha$ on every mixture event expresses the total variation hypothesis. The right side is $(1-\alpha-\beta_0-\beta_1)/2$. The proof also covers values giving a nonpositive bound.

The endpoint `ELU.twoPriorLower (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] : TwoPriorLower Θ Ω` gives the bound for each measurable estimator. [minimax_testing](../../ELU/Literature/TwoPriors/Theorem.lean) takes the infimum over the subtype of all measurable estimators. The event includes equality at distance $\Delta$.

## Proof blueprint

1. The supremum of the error probabilities bounds each individual probability because every term is at most one.
2. [prior_test_error](../../ELU/Literature/TwoPriors/Theorem.lean) applies [integral_on_good_bounds](../../ELU/Asymptotics/ModerateDeviations/SectionBounds.lean) on each good set. Measurability and the probability bound give integrability.
3. Test whether the estimate is at least $\zeta$. A wrong decision on either good set implies error at least $\Delta$. Add the two inequalities, replace the complementary event probability by one minus the event probability and use the total variation bound.
4. The constant zero estimator is measurable, so the infimum is over a nonempty type. All mathematical inputs are discharged.

## Verification and review

The [example](../../examples/TwoPriors.lean) checks the full signature and proves a one-half lower bound with point priors at $-1$ and $1$ and a common, arbitrary data law. Source comparison and focused compilation by Codex. Run `python3 scripts/check.py dev examples/TwoPriors.lean`. Independent review pending. Development API.
