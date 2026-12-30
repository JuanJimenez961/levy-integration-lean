# Space–time integration from local characteristics

[Library overview](../README.md) · [Calculus](calculus.md) · [Spatial declarations](index/spatial.md) · [One-site example](../checks/Spatial.lean)

To integrate a real field, specify its space–time measure and the local Lévy triplets. First check the rate below. For a process, apply the check on each finite horizon. A field may pass every finite-horizon check and fail the check on the whole half-line.

## The criterion

Write $y=(s,x)$, where $s>0$ and $x$ belongs to the spatial space $E$. Let $\mu$ be the reference measure on time and space. A [local triplet](../LevyIntegration/Randomization/Triplet.lean) consists of measurable $b,\sigma$ and a measurable kernel $\nu_y$ on the real line. The signed coefficient $\sigma$ is a square root of the variance rate. Each measure satisfies $\nu_y(\{0\})=0$ and $\int (1\wedge |z|^2)\nu_y(dz)<\infty$.

With $\chi(z)=z\mathbf 1_{\{|z|\le 1\}}$, set

$$
\begin{aligned}
 B_y(h)&=b_y h+\int \bigl(\chi(hz)-h\chi(z)\bigr)\,\nu_y(dz),\\
 R_y(h)&=|B_y(h)|+|\sigma_y h|^2+\int(1\wedge|hz|^2)\,\nu_y(dz).
\end{aligned}
$$

For predictable $H$, the [integral exists](../LevyIntegration/Spatial/Basis.lean) exactly when

$$
\int R_y(H(y,\omega))\,\mu(dy)<\infty\quad\text{almost surely}.
$$

The absolute value surrounds the **corrected** drift. For example, take $b=0$ and $\nu=\delta_{-2}$. Multiplication by $1/2$ moves the jump to $-1$, which the truncation includes. The new drift is $-1$. Multiplication by zero removes the atom from the Lévy measure. The [boundary check](../checks/Spatial.lean) proves both assertions.

### The intrinsic Daniell mean

When $\mu$ is σ-finite, define the mean by tests on $E$ itself. A [simple field](../LevyIntegration/SpatialDaniell/Simple.lean) is predictable, takes finitely many values and vanishes outside a deterministic set of finite $\mu$-measure. With unbounded coefficients such a field may still have infinite integrated rate. Use only simple fields with an integral in the supremum and in the approximations.

$$
 D(H)=\sup_{S\ \mathrm{admissible\ simple},\ |S|\le |H|}
       \mathbb E[1\wedge |I(S)|].
$$

For predictable $H$, each row of the table is equivalent to the rate condition.

| Test | Proof |
| --- | --- |
| There are admissible simple $S_n$ with $D(H-S_n)\to0$. | [`intrinsic_integrable_iff`](../LevyIntegration/SpatialDaniell/Criterion.lean) |
| A Daniell extension exists. Its value agrees almost surely with the stochastic integral. | [`extension_criterion` and `intrinsic_extension_iff`](../LevyIntegration/SpatialDaniell/Criterion.lean) |
| $D(rH)\to0$ as the real scalar $r\to0$. | [`intrinsic_scaling_iff`](../LevyIntegration/SpatialDaniell/Scalar.lean) |

The proof constructs [inward simple approximations](../LevyIntegration/SpatialDaniell/Approximation.lean) with cutoffs on both the support and the unit rate. [Predictable signs](../LevyIntegration/SpatialDaniell/Variation.lean) control quadratic variation. [Tests oriented by the corrected drift](../LevyIntegration/SpatialDaniell/Lower.lean) recover the remaining part of the rate. The resulting mean is defined by tests in the original variables. There is no need to select tests in auxiliary randomization coordinates.

## Choosing a source

| Input | Construction |
| --- | --- |
| Constant triplet on Euclidean space | [`Source.Triplet.basis`](../LevyIntegration/Source/Triplet.lean) constructs the probability space, filtration and mixed basis. The two Lévy measure conditions imply σ-finiteness. |
| Gaussian white noise alone | [`Source.Gaussian.white`](../LevyIntegration/Source/White.lean) starts from the dimension. |
| A jump model already on a filtered probability space | [`Source.IndependentExtension`](../LevyIntegration/Source/Extension.lean) adds Gaussian noise on an extension. The projection preserves the old integrals. |
| A compatible Gaussian white noise and jump model on one filtration | [`GaussianWhite.mixedBasis`](../LevyIntegration/Future/Basis.lean) proves the independence required by the mixed basis. |
| Varying triplet on Euclidean space | [`LocalTriplet.model`](../LevyIntegration/Randomization/Deterministic.lean) uses a single reference Lévy measure and a [measurable sampler](../LevyIntegration/Randomization/Realization.lean) for the given kernels. |
| Spatial measure $\eta$ or kernel $s\mapsto\kappa_s$ | [`Spatial.Transport.ofMeasure` or `ofKernel`](../LevyIntegration/Spatial/Transport.lean) realizes $ds\,\eta(dx)$ or $ds\,\kappa_s(dx)$ on positive time. |

The last two constructors for spatial measures apply to a nonempty standard Borel space and an s-finite measure or s-finite kernel. The auxiliary dimension is one, independently of the dimension of $E$. More generally a `Transport d μ` supplies a measurable subset of Euclidean space–time and a map $(s,u)\mapsto(s,x)$ carrying restricted Lebesgue measure to $\mu$. The [pullback](../LevyIntegration/Spatial/Fields.lean) vanishes outside that subset. The time coordinate is preserved, including in the stopping rule.

The underlying sources come from a [Gaussian law on Hilbert-space tests](../LevyIntegration/Source/Gaussian.lean) and [superposition of finite Poisson clouds](../LevyIntegration/Poisson/Superposition.lean). The library also proves the filtered noise hypotheses needed for stochastic integration. These constructions establish existence. They are noncomputable and provide no numerical sampling algorithm.

### An example in Lean

The following statement takes a triplet on the target space. It expresses the integral criterion without assumptions about a pre-existing Poisson measure or Gaussian isometry.

```lean
import LevyIntegration

open LevyIntegration MeasureTheory Set
open LevyIntegration.Spatial LevyIntegration.Randomization
open scoped ENNReal

example {E : Type*} [MeasurableSpace E] [Nonempty E] [StandardBorelSpace E]
    (η : Measure E) [SFinite η] (C : LocalTriplet (ℝ × E))
    (H : Integrand E (driver.Samples 1))
    (hp : Measurable[predictableSpace (LocalTriplet.noise 1) E] H) :
    (∃ I, (Transport.ofMeasure η).IsIntegral C H I) ↔
      ∀ᵐ ω ∂driver.probabilityMeasure 1,
        (∫⁻ y, C.rate y (H (y,ω)) ∂(volume.restrict (Ioi (0:ℝ))).prod η) ≠ ∞ :=
  (Transport.ofMeasure η).integral_criterion C hp
```

The [one-site example](../checks/Spatial.lean) constructs all the data explicitly. The reference measure is Lebesgue time times a unit mass, the Gaussian coefficient is one and the jumps have size $-2$ at rate one. For the field $H=1$, the rate is two, so the integrated rate up to $t$ is $2t$. The example checks the characteristic function on a unit interval, approximation, stochastic Fubini, Itô’s formula and the stochastic exponential.

## Predictable coefficients

For a supplied filtration, [`KernelModel`](../LevyIntegration/Kernel/Model.lean) takes predictable $b,\sigma$ and a marked predictable amplitude $K$. It uses the image of the reference Lévy measure under $z\mapsto K(y,\omega,z)$ away from zero, with the capped-square condition imposed pointwise. A [strictly positive predictable weight](../LevyIntegration/Kernel/Normalization.lean) reduces the rate on finite windows. This gives a regular simple rule without assuming a deterministic bound on the original coefficients. The [full criterion](../LevyIntegration/Kernel/Extension.lean) uses admissible simple tests for the original coefficients.

A second interface takes a measurable family of triplets indexed by a parameter and a predictable parameter field $p(y,\omega)$. [`randomModel`](../LevyIntegration/Spatial/Random.lean) uses the specified reference jump law and a compatible white noise. [`Represents`](../LevyIntegration/SpatialDaniell/Simple.lean) records how the driver realizes the local characteristics. The [intrinsic criterion](../LevyIntegration/SpatialDaniell/Criterion.lean) then uses $R_{p(y,\omega)}$ inside the integral. Random coefficients may introduce dependence between disjoint regions.

## Processes and operations

- **Restriction in time.** [`process_criterion`](../LevyIntegration/Spatial/Basis.lean) produces an adapted càdlàg process $X$ starting at zero precisely when the field restricted to $(0,t]$ is admissible for every finite $t$. Right-continuous versions are [indistinguishable](../LevyIntegration/SpatialDaniell/Laws.lean). Stopping includes the value at the stopping time. Identifying a single terminal [stopped value](../LevyIntegration/SpatialDaniell/Laws.lean) requires an almost surely finite stop.
- **Approximation.** For σ-finite $\mu$, [`IsProcess.maximal`](../LevyIntegration/SpatialDaniell/Limits.lean) bounds the probability of exceeding $\varepsilon>0$ on $[0,t]$ by $D(\mathbf 1_{(0,t]}H)/(1\wedge\varepsilon)$. Convergence in the local means gives uniform convergence in probability on bounded intervals. [`uniform_approximation`](../LevyIntegration/SpatialDaniell/Uniform.lean) constructs one sequence of globally admissible simple fields whose processes converge almost surely uniformly on every bounded interval.
- **Weighting.** [`weighted_mean` and `associativity`](../LevyIntegration/SpatialDaniell/Weight.lean) identify the mean and extension for $G$ against the weighted model with those for $GH$ against the original model, for predictable fields on a σ-finite reference space. The [weighted triplet](../LevyIntegration/Randomization/Weighted.lean) uses $B_y(H)$, $\sigma_y H$ and the image of $\nu_y$ under multiplication by $H$ away from zero. The identity permits weights that vanish.
- **Stochastic Fubini.** Take an s-finite parameter measure $\rho$, a [jointly predictable](../LevyIntegration/KernelFubini/Spatial.lean) family $V_a$, an admissible predictable envelope $H$ and $w\in L^1(\rho)$. Assume $|V_a(y,\omega)|\le |w(a)|\,|H(y,\omega)|$ pointwise. The theorem constructs a jointly measurable version $I(a,\omega)$ representing each fixed section. Almost surely $a\mapsto I(a,\omega)$ is integrable, and its integral represents the stochastic integral of $\int V_a\,d\rho(a)$. This is a sufficient condition. It imposes no expected-energy or large-jump first-moment assumption.

## Deterministic laws

For deterministic coefficients the [control measure](../LevyIntegration/Spatial/Control.lean) is $R_y(1)\,\mu(dy)$. A window is a measurable set of finite control measure. The [window values](../LevyIntegration/Spatial/Values.lean) are independently scattered. For each fixed disjoint sequence with union a window, the ordered partial sums converge almost surely to the value of the union. The exceptional set may depend on the sequence.

For a finite family of admissible deterministic fields $f_i$, [`charFun_pi`](../LevyIntegration/Spatial/Law.lean) gives

$$
\mathbb E\exp\!\left(i\sum_j u_j I(f_j)\right)
=\exp\!\left(\int \Psi_y\!\left(\sum_j u_j f_j(y)\right)\,\mu(dy)\right),
$$

where $\Psi_y$ is the [local characteristic exponent](../LevyIntegration/Randomization/Triplet.lean). Deterministic fields with pairwise null overlap give independent random variables. For [predictable disjoint restrictions](../LevyIntegration/SpatialDaniell/Laws.lean), the general additivity statement uses convergence in probability.

## Scope

The canonical spatial models use positive Lebesgue time. Spatial atoms are allowed. A deterministic atom in **time** would require different arguments for simultaneous points and jump corrections. The spatial coloring results concern real convolution kernels, including the completion for signed integrable kernels described in the [Gaussian guide](../README.md#two-domains-for-gaussian-coloring). Spatial coloring can destroy independent scattering.

The [comparison with Chong and Klüppelberg](../README.md#ref-ck) concerns the indicated models and criteria. The formalization does not cover arbitrary covariance bimeasures, the general enlarged integration space for dependent random measures or all abstract semimartingales. The [calculus guide](calculus.md) separates results that construct a bracket from results that take it as input.
