# Certified selection from a tiled linear head

Fix a linearly ordered finite family of labels, row scores, and a reference witness that is always evaluated. Ties select the least label. A tile may be skipped if every omitted label scores strictly below any evaluated witness. The winner among the survivors, with the same tie rule, is then a winner for the complete family with exactly the same tie rule.

In a real inner product space, write each score contrast against a witness as `⟨w_i − w_j, x⟩`. For a fixed anchor `a`, suppose one has tile caps `U ≥ ⟨w_i − w_j, a⟩` and `R ≥ ‖w_i − w_j‖`. If `x = α • a + e`, `α ≥ 0`, then `α U + R ‖e‖` is an upper bound. A separately proved directed numerical error bound adds to this expression. The underlying inequality follows from Cauchy–Schwarz. Offsets common to all scores cancel. Independent contrast error budgets add when their errors are combined on the same decision.

For positive anchor scale, optimizing the residual divided by that scale is equivalent to minimizing `‖t • x − a‖²` with `t = 1/α`. The optimal unconstrained inverse scale is `⟨x,a⟩ / ‖x‖²` for nonzero `x`. When this is positive it is admissible. Absolute projection and relative projection can both yield sound caps.

## Algorithm and limits

Prepare row norms and anchor contrasts once. Acquire and evaluate a witness. Evaluate each tile's upper cap, then evaluate exactly the rows in tiles that can still tie or beat an evaluated witness. Reapply the canonical tie order. The representation retains the ability to acquire every original row. The method applies solely to the declared optimization query. A full score vector or normalized sampling distribution can expose values that this query leaves unresolved.

The exact example `w₀ = (1, -2)`, `w₁ = (0, 0)` chooses label `0` at `(1, 0)` and label `1` at `(1, 1)`. A certificate fitted along the first axis cannot silently extend to the second query. A slower route that loads all uncertain tiles remains a correct fallback.

Exact maximum inner-product branch-and-bound has earlier forms in Ram and Gray. The scope of this module is the anchor-contrast contract, the reciprocal-scale calculation, the explicit tie rule across retained and skipped labels, and the separation of directed representation and numerical errors. The Lean file makes no assertion about coverage, data layout, kernel rounding, or physical speedup. [Ram and Gray](https://arxiv.org/abs/1202.6101)

## Reproduction

Use the package's pinned Lean and Mathlib. Run `lake build` followed by `lake env lean` on a file importing `LipschitzDecision`. Apply `#print axioms` to the ten declarations in `LipschitzDecision.HeadSelection`. The admissible dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
