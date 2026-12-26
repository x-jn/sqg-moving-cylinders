# Correspondence between the paper and Lean

All four declarations are in [Solution.lean](Solution.lean) in the namespace `PartialSQG`. Their proposition definitions are in [Spec.lean](PartialSQG/Spec.lean). See [Section 10](partial/lifts.tex) for the real-space formulation of the conclusions of Theorem 1.1.

## Common hypotheses

Take $2/3 \leq \beta < 1$ on an open time interval $I$ and the spatial plane. The predicate `suitableLift` requires measurable fields, essential boundedness of the scalar and the spatially constant drift on compact time slabs, local integrability of the dissipation density, and the renormalized Riesz representation with its integrability conditions. It also requires distributional incompressibility, the unforced weak equation and the entropy inequality for every translate of the power $q=4/(2-\beta)$. The coefficient $\alpha>0$ multiplies the singular kernel. Finite total energy on the plane is unnecessary.

The set $S$ consists of points with no local representative, equal almost everywhere to the scalar, that is uniformly Hölder in space with some exponent strictly between $1-\beta$ and $1$. Space-time covers use the ordinary product metric, equivalent to the Euclidean metric. The kernel uses Euclidean length.

| Declaration | Proposition | Conclusion |
| --- | --- | --- |
| `moving_cylinders` | `liftTheorem` | Theorem 10.1 for every positive kernel coefficient. The $(5-3\beta)$-dimensional Hausdorff measure of $S$ vanishes. On compact interior subsets the upper box dimension is at most $5-3\beta$. For almost every time, simultaneously on all compact spatial sets, upper $(4-3\beta)$-dimensional Minkowski content vanishes. |
| `dissipative_sqg` | `viscousTheorem` | The same three conclusions with $\alpha=\nu c_\beta$ for every $\nu>0$, including the proof that the integral normalization is positive. |
| `covering_count` | `countTheorem` | For $K$ the intersection of $S$ with any compact interior set, the covering number is finite for every positive radius and $N_r(K)r^{5-3\beta}/\log(e/r)^{3\beta-2}\to0$ as $r\downarrow0$. |
| `exceptional_times` | `sliceTheorem` | For each $s<4-2\beta$, times at which local upper $s$-dimensional content fails to vanish on some compact spatial set have zero Hausdorff measure in dimension $(4-2\beta-s)/\beta$. |

For example, at $\beta=3/4$ the space-time and almost-everywhere slice exponents are $11/4$ and $7/4$. [Check.lean](validation/Check.lean) tests specializations and concrete suitable lifts.

## Scope

The formal proof establishes the estimates for suitable lifts directly. It uses quantitative interior estimates in the improvement step in place of the compactness argument in the text. Section 10 explains the difference. Passage from the usual planar or periodic formulations to lifts, descent to the torus, existence, the connection with classical regularity, the additional Hausdorff gauge estimate and the gradient estimate near a possible first singularity are analytic parts of the paper outside these four declarations.
