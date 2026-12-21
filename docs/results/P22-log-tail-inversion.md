# P22 · Inverting uniform logarithmic tail estimates

[Large and moderate deviations](topics/deviations.md) · [`UniformLogTail.tendsto_endpoint`](../../ELU/Asymptotics/ModerateDeviations/LogTailInversion.lean)

[LogTailInversion](../../ELU/Asymptotics/ModerateDeviations/LogTailInversion.lean) considers simultaneous upper-tail constraints at a power of a baseline in the open unit interval. The index set can change with the parameter and must eventually be nonempty. The constraints must characterize the endpoint on the nonnegative half-line. For every fixed positive multiplier the tail probabilities must eventually be positive and their logarithms, divided by the logarithm of the inverse baseline, must approach minus the squared multiplier times the fixed positive power, uniformly in the indices.

The proof uses two multipliers, one below and one above unity. Strict monotonicity of the logarithm gives opposite probability comparisons uniformly in the indices. The lower comparison only needs a single index. The upper comparison uses all of them. Dividing by the positive reference scale and shrinking the tolerance gives convergence of the endpoint ratio to one.

The [example](../../examples/LogTailInversion.lean) checks the exact quadratic exponential tail at arbitrary varying positive scales. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/LogTailInversion.lean`.
