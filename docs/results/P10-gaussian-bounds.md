# P10 · Gaussian Taylor bounds and concentration

[Probability and moment inequalities](topics/inequalities.md) · [`gaussian_interval_concentration`](../../ELU/Probability/GaussianConcentration.lean)

**Proved in Lean.** The estimates apply to real random variables. The constants are uniform in the threshold and are not optimized. The [examples](../../examples/GaussianBounds.lean) check a shifted Gaussian and a degenerate replacement. The [completed row](../../examples/Haeusler.lean) uses the actual Taylor coefficients in the replacement sum.

## Gaussian replacement

Write $\Phi$ and $\phi$ for the standard Gaussian CDF and density. Set $H(s,t)=\Phi(s/\sqrt t)$ for $t>0$. Fix a floor $r>0$. The coefficients in [GaussianTaylor](../../ELU/Probability/GaussianTaylor.lean) are bounded measurable functions on the entire state space. For $u=\max(t,r)$ and $z=s/\sqrt u$ they are

$$
L=-\phi(z)/\sqrt u,\qquad M=-z\phi(z)/(2u).
$$

For $t\ge r$, let $R(y)=H(s-y,t)-H(s,t)-Ly-My^2$. The sign of $L$ reflects subtraction of the increment. [TaylorCubic](../../ELU/Analysis/TaylorCubic.lean) supplies an exact scalar Taylor formula from three derivative identities. It allows coincident endpoints and either order. The proof of `gaussianResidual_local` uses $(1+z^2)|\phi''(z)|\le16$. When $|y|\le\sqrt t$ and $|a|\le2|s/\sqrt t|$,

$$
|R(y)|\le \frac{24}{1+a^2}|y/\sqrt t|^3.
$$

No measurable selection of intermediate points is needed. [GaussianVariance](../../ELU/Probability/GaussianVariance.lean) treats a centered Gaussian $Y$ with variance $q\ge0$. Convolution gives $E[R(Y)]=H(s,t+q)-H(s,t)-Mq$. Above the floor, $M=\partial_t H(s,t)$. Two mean value estimates give $|E[R(Y)]|\le12q^2/t^2$. The absolute value is outside the expectation. No bound on the Gaussian jump is assumed.

## Concentration

[GaussianConcentration](../../ELU/Probability/GaussianConcentration.lean) assumes $\sup_t|P(Y\le t)-\Phi(t)|\le D$. For $b>0$, put $W(y)=(1+((x-y)/b)^2)^{-1}$. Then $E[W(Y)]\le3D+18b$. The proof bounds mass on $(x-3b,x+3b]$ and bounds the weight outside by one third of the weight at scale $2b$. A supremum over positive scales closes the recursion, including for atomic laws.

For an earlier $\mathcal G$-measurable observation $X$, assume $(Y-X)^2$ is integrable and $E[(Y-X)^2\mid\mathcal G]\le 2b^2$ almost surely. Then `gaussian_inverse_quadratic_cond` gives $E[W(X)]\le60D+360b$. The proof bounds $4b^2 W(X)$ by $40b^2 W(Y)+W(X)(Y-X)^2$ and conditions the second term. Independence and conditional centering are unnecessary.

## Correspondence and review

E. Bolthausen (1982), *Exact Convergence Rates in Some Martingale Central Limit Theorems*, Annals of Probability 10, pp. 675–676, Lemmas 1–2. Lemma 1 compares two CDF errors using a uniform conditional second moment. Lemma 2 at $k=0$ controls an integrable function of bounded variation. X. Fan, *Exact rates of convergence in some martingale central limit theorems*, Lemmas 3.4–3.5, restates the relevant estimates. ELU proves the inverse quadratic case directly, with different constants. The conditional result supplies this case of Haeusler (1988), (2.20), once the application verifies its hypotheses. Neither general lemma is claimed.

Native implementation and source comparison by Codex. Independent review, human review and release verification are pending.
