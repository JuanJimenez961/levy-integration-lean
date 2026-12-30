# Itô’s formula and the Doléans–Dade exponential

[Space–time integration](space-time.md) · [Itô declarations](index/ito.md) · [Exponential declarations](index/exponential.md) · [Daniell rules](index/rules.md)

The central distinction is the input to the theorem. For integral processes the covariation limit is a conclusion. For an externally supplied càdlàg process the fixed-horizon theorem needs a covariation hypothesis.

| Input | Itô formula | Exponential equation and uniqueness |
| --- | --- | --- |
| Predictable fields for a regular Daniell rule | [`Regular.ito_of_fields`](../LevyIntegration/DaniellCalculus/Ito.lean) | [`Regular.exists_unique_doleansDade`](../LevyIntegration/DaniellCalculus/Solution.lean) |
| Spatial triplet and transported measure | [`Transport.ito_of_fields`](../LevyIntegration/SpatialCalculus/Canonical.lean) | [`Transport.exists_unique_doleansDade`](../LevyIntegration/SpatialCalculus/Canonical.lean) |
| Predictable drift, diffusion and mark transformation | [`KernelModel.ito_of_fields`](../LevyIntegration/Kernel/Ito.lean) | [`KernelModel.exists_unique_doleansDade`](../LevyIntegration/Kernel/Exponential.lean) |
| Homogeneous mixed basis | [`MixedBasis.ito_of_fields`](../LevyIntegration/Calculus/Mixed.lean) | [`MixedBasis.exists_unique_doleansDade`](../LevyIntegration/StochasticExponential/Solution.lean) |
| Separate jump and Gaussian fields | [`pair_ito_of_fields`](../LevyIntegration/Pair/Ito.lean) | [`exists_unique_pair_doleansDade`](../LevyIntegration/StochasticExponential/PairSolution.lean) |
| Jump integral with drift | [`exists_jump_ito_process`](../LevyIntegration/Calculus/Poisson.lean) | [`exists_unique_jump_exponential`](../LevyIntegration/StochasticExponential/JumpSolution.lean) |
| Gaussian white noise | [`exists_ito_process`](../LevyIntegration/Calculus/White.lean) | [`exists_unique_exponential`](../LevyIntegration/StochasticExponential/WhiteSolution.lean) |
| Gaussian noise after convolution | [`colored_ito_process`](../LevyIntegration/Calculus/White.lean) | [`exists_unique_colored_exponential`](../LevyIntegration/StochasticExponential/Colored.lean) |
| Original-field coloring with an optional jump part | [`original_ito_of_fields`](../LevyIntegration/Color/Ito.lean) | [`exists_unique_original_doleansDade`](../LevyIntegration/Color/Exponential.lean) |

## Input to the general theorem

A [simple rule](../LevyIntegration/Gaussian/Daniell.lean) assigns random values to finite-valued predictable fields of finite-measure support on the filtered space of `ξ : Noise d P`. Values must exist, be almost everywhere measurable, be unique almost surely and respect subtraction. The [regularity hypothesis](../LevyIntegration/Regularity/Process.lean) adds three conditions.

1. [Order continuity](../LevyIntegration/Rules/Triangle.lean) requires the mean to tend to zero for predictable fields converging pointwise to zero under a common simple bound.
2. [Locality](../LevyIntegration/Rules/Laws.lean) requires a simple integral to vanish almost surely on any measurable sample event on which the entire field vanishes.
3. [Adaptedness](../LevyIntegration/Rules/Adapted.lean) requires the integral of a simple field restricted to $(0,t]$ to be measurable at time $t$.

These conditions are [proved for the jump, white and mixed rules](../LevyIntegration/Regularity/Rules.lean) and for [original-field coloring](../LevyIntegration/Color/Process.lean). Under order continuity alone, simple approximation is equivalent both to the [scalar test](../LevyIntegration/Rules/Scaling.lean) and to [boundedness in probability](../LevyIntegration/Rules/Tails.lean) of the simple values dominated by the field. The latter means that for every $\varepsilon>0$ a single finite $b$ works in $\mathbb P(|I(S)|>b)\le\varepsilon$ for all admissible tests $|S|\le |H|$.

For a regular rule $D$, local integrability means Daniell integrability after restriction to each $(0,t]$. The [process theorem](../LevyIntegration/Regularity/Process.lean) constructs an adapted càdlàg version, with initial value zero, and proves the stopping identity. It uses [upcrossings of finite grids](../LevyIntegration/Regularity/Crossings.lean) and [bounds on predictable gains](../LevyIntegration/Regularity/Tight.lean).

## From sums to a continuous bracket

For a scalar process $X$, the [candidate quadratic variation](../LevyIntegration/DaniellCalculus/Variation.lean) is $X_t^2-X_0^2-2\int_{(0,t]}X_{s-}\,dX_s$. The proof identifies the last integral by predictable step sums and controls the maximum error over grid prefixes. [Moving grid nodes](../LevyIntegration/DaniellCalculus/NodeLimits.lean) identify the jumps of the increasing limit as $(\Delta X_s)^2$. [Removing the atoms](../LevyIntegration/DaniellCalculus/Atoms.lean) leaves the continuous part.

For a finite family $X^i$, [polarization](../LevyIntegration/DaniellCalculus/Raw.lean) produces a common atomless clock with matrix densities. For each $T>0$, the maximum over coordinates and all uniform-grid intervals $(a,b]\subseteq(0,T]$ of the absolute error between

$$
\sum_{a<t_k\le b} (X^i_{t_k}-X^i_{t_{k-1}})(X^j_{t_k}-X^j_{t_{k-1}})
\quad\text{and}\quad
C^{ij}_b-C^{ij}_a+\sum_{a<s\le b}\Delta X^i_s\Delta X^j_s
$$

tends to zero in probability. The continuous matrix process $C$ has [predictable entries](../LevyIntegration/DaniellCalculus/Adapted.lean), locally bounded variation and [positive semidefinite increments](../LevyIntegration/DaniellCalculus/Bracket.lean). The cumulative entries are unique up to indistinguishability. The representing clock can depend on the path and need not have a Lebesgue density.

For $\mu(ds,dx)=ds\,\kappa_s(dx)$ the [spatial theorem](../LevyIntegration/SpatialCalculus/Covariance.lean) identifies the density as

$$
\frac{dC^{ij}_s}{ds}=\int_E \sigma_{s,x}^2 H_i(s,x)H_j(s,x)\,\kappa_s(dx).
$$

This identification uses `Transport.Fiberwise κ`, proved for both [canonical transports](../LevyIntegration/Spatial/Transport.lean). The [characteristics](../LevyIntegration/SpatialCalculus/Characteristics.lean) also give the integrated corrected drift in each coordinate and the compensator obtained by sending one mark $z$ to the vector $(H_i z)_i$ and discarding the zero vector. Truncation is coordinatewise. The [definition of characteristics](../LevyIntegration/Characteristics/Triplet.lean) includes a local martingale after subtraction of the drift and the large-jump sum.

## Jacod–Shiryaev change of variables

For every real-valued $f\in C^2(\mathbb R^m)$, the [general formula](../LevyIntegration/DaniellCalculus/Ito.lean) gives, almost surely for all $t\ge0$,

$$
\begin{aligned}
 f(X_t)-f(X_0)
 &= Z_t+\frac12\sum_{i,j}\int_{(0,t]}\partial_{ij} f(X_{s-})\,dC^{ij}_s\\
 &\quad+\sum_{0<s\le t}
 \bigl(f(X_s)-f(X_{s-})-Df(X_{s-})\Delta X_s\bigr).
\end{aligned}
$$

Here $Z$ is the integral process of the [predictable gradient field](../LevyIntegration/Calculus/Gradient.lean) $Df(X_{s-})H(s,x)$. The theorem proves integrability of the Hessian terms. The jump sum is expressed by [`HasSum`](../LevyIntegration/Calculus/Time.lean) over all jump times in the interval, including the upper endpoint. The vector process and bracket can be chosen before $f$. The probability-one event for the identity is allowed to depend on $f$.

For a càdlàg path supplied independently of a space–time rule, [`RawCovariationInMeasure.ito`](../LevyIntegration/Ito/RawProbability.lean) takes the grid limit as an assumption. A terminal weighted test alone can miss incorrect bracket increments, as the [negative-density example](../checks/WeightedExample.lean) shows. The library does not derive the limit for an arbitrary abstract semimartingale. See [Jacod and Shiryaev](../README.md#ref-js) for the background.

## Signed stochastic exponential

For one locally integrable field $H$ with driver $X$ and continuous quadratic variation $C$, the [product formula](../LevyIntegration/DaniellCalculus/Signed.lean) is

$$
 Y_t=\exp\!\left(X_t-X_0-\tfrac12 C_t\right)
       \prod_{0<s\le t}(1+\Delta X_s)e^{-\Delta X_s}.
$$

The deviations of the factors from one are absolutely summable on every finite interval. A jump below $-1$ contributes a negative factor. The product is zero precisely when an included jump equals $-1$. The [equation](../LevyIntegration/DaniellCalculus/Equation.lean) requires $Y-1$ to represent the integral process of $Y_-H$ and $Y$ to be almost surely right-continuous. In conventional notation,

$$
 Y_t=1+\int_{(0,t]}Y_{s-}\,dX_s.
$$

[Existence and uniqueness](../LevyIntegration/DaniellCalculus/Solution.lean) hold up to indistinguishability. The uniqueness argument does not divide by the solution and remains valid after it vanishes. There is no assertion that this exponential is a true martingale. See [Doléans-Dade](../README.md#ref-dd) for the background.

### Using both theorems

The example extracts the bracket conclusion without providing a candidate bracket, then extracts the unique solution without providing a driver process.

```lean
import LevyIntegration

open LevyIntegration LevyIntegration.Noise MeasureTheory
open scoped NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {D : ξ.SimpleRule}

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → LevyIntegration.Field d Ω} (h : D.Regular)
    (hp : ∀ i, ξ.Predictable (F i)) (hi : ∀ i, D.LocallyIntegrable (F i)) :
    ∃ (V : ι → ℝ≥0 → Ω → ℝ) (B : Ω → Ito.Bracket ι),
      (∀ i, D.IsProcess (F i) (V i)) ∧ Ito.Bracket.Represents B P (vectorPath V) := by
  obtain ⟨V,B,hv,hb,_⟩ := h.ito_of_fields hp hi
  exact ⟨V,B,fun i => (hv i).1,hb⟩

example {H : LevyIntegration.Field d Ω} (h : D.Regular)
    (hp : ξ.Predictable H) (hi : D.LocallyIntegrable H) :
    ∃ Y, D.SolvesExponential H Y ∧
      ∀ Z, D.SolvesExponential H Z → ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  obtain ⟨_,_,_,_,_,hy,hu⟩ := h.exists_unique_doleansDade hp hi
  exact ⟨_,hy,hu⟩
```
