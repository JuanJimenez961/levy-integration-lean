# Lévy integration in Lean · v1.1.0

[![Zenodo DOI 10.5281/zenodo.25817230 (v1.1.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.25817230.svg)](https://doi.org/10.5281/zenodo.25817230)

**Juan J. Jiménez** · [Verified Lean sources (`a456ebd`)](https://github.com/JuanJimenez961/levy-integration-lean/tree/a456ebd6185c6af815bab5330da5945aa80fa14c) · [Changes since v1.0.0](https://github.com/JuanJimenez961/levy-integration-lean/compare/v1.0.0...a456ebd6185c6af815bab5330da5945aa80fa14c)

This Lean 4 library constructs space–time stochastic integrals of real predictable fields. It covers drift, Poisson jumps, Gaussian white noise, spatial convolution and mixed noise. The [spatial Daniell criterion](LevyIntegration/SpatialDaniell/Criterion.lean) gives necessary and sufficient conditions for integrability in terms of the local drift, Gaussian coefficient and Lévy kernel. The sources can be [constructed from the triplet](LevyIntegration/Source/Triplet.lean) or supplied on a filtered probability space.

| Start here | What to read |
| --- | --- |
| I have a spatial measure and local characteristics | [Space–time integration guide](docs/space-time.md) and [one-site example](checks/Spatial.lean) |
| I need a Gaussian integral | [White and colored Gaussian noise](#gaussian-white-and-colored-noise) and [the cancellation example](checks/ColorCancellation.lean) |
| I have a homogeneous Lévy basis | [Mixed basis](#mixed-basis) or [pure jumps with drift](#integrability-criterion) |
| I need the hypotheses of a formula | [Itô, brackets and stochastic exponentials](docs/calculus.md) |
| I want to check or reuse a proof | [Build and check](#build-and-check) and [declaration index](#complete-declaration-index) |

## What’s new in v1.1

- **Gaussian noise.** The library constructs the [predictable Itô isometry](LevyIntegration/Gaussian/Isonormal.lean) and proves that [almost surely finite energy](checks/InfiniteExpectedEnergy.lean) is necessary and sufficient for Gaussian Daniell integrability of predictable fields. It distinguishes the two integration domains for [spatially colored noise](#two-domains-for-gaussian-coloring).
- **Lévy bases.** The [mixed construction](LevyIntegration/Source/Triplet.lean) combines drift, Poisson jumps and Gaussian white noise. The [space–time theory](docs/space-time.md) covers spatial measures, varying triplets, predictable coefficients and [stochastic Fubini under an admissible envelope](LevyIntegration/KernelFubini/Spatial.lean).
- **Stochastic calculus.** For locally integrable fields of a regular Daniell rule, Lean constructs càdlàg processes and derives continuous covariation and the [multivariate Jacod–Shiryaev Itô formula](LevyIntegration/DaniellCalculus/Ito.lean). It proves the [signed Doléans–Dade equation and uniqueness](LevyIntegration/DaniellCalculus/Solution.lean), including jumps of size $-1$.

**Verification of v1.1.** The [source revision](https://github.com/JuanJimenez961/levy-integration-lean/commit/a456ebd6185c6af815bab5330da5945aa80fa14c) passed a clean local build with Lean 4.36.0. The [axiom audit](Audit.lean) checked 6,167 declarations in 606 modules. Kernel replay and four export checkers covered all library theorems. The six [regression files](checks/) and all five Lean code blocks in the documentation also passed. See [Build and check](#build-and-check) for reproduction instructions and the two compiler-generated exclusions.

The Zenodo DOI, lean-pkg receipt and review by five AI personas below apply to **v1.0.0**.

## Disclosure

This project formalizes well-established results from the mathematical literature on stochastic integration with respect to Lévy bases. It makes no claim of introducing new mathematical results or extending the existing theory.

The primary goal of this formalization is to provide a unified, rigorous, and internally consistent treatment of the theory, with explicit mathematical assumptions and machine-checked proofs in Lean 4. It also aims to provide a reusable foundation for the formal verification of results in stochastic calculus and the theory of stochastic partial differential equations (SPDEs).

### Lean 4 Kernel Verification and Blind Multi-Persona Adversarial Review

**Project audit attestation for [v1.0.0](https://github.com/JuanJimenez961/levy-integration-lean/tree/c5bb211fa5742e239eef8abebff72242c91ed643) · 20 December 2026**

[![DOI 10.5281/zenodo.25430055 (v1.0.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.25430055.svg)](https://doi.org/10.5281/zenodo.25430055)

1. **Formal correctness.** The library passed a clean build with Lean 4.36.0. The [release axiom audit](https://github.com/JuanJimenez961/levy-integration-lean/blob/c5bb211fa5742e239eef8abebff72242c91ed643/Audit.lean) checked all 1,253 declarations. Lean’s kernel provides the strongest guarantee in this audit. It verifies that the proofs establish their formal statements under the stated hypotheses. Use that release checkout to reproduce these counts.
2. **Procedural independence.** Five Astra 6.3 reviewers worked in separate contexts on proof integrity, the Poisson model, the Daniell mean, jump compensation, and finite-variance white and colored noise. They could inspect the Lean sources and selected manuscript passages. They were blind to earlier audit conclusions and each other’s reports. The review packets excluded the author’s discussions.
3. **Mathematical fidelity.** Reviewers looked for counterexamples and compared the manuscript’s definitions, hypotheses and conclusions with the corresponding Lean statements. Different proof strategies were allowed. No unresolved discrepancy remained in the integration claims examined.

All five reviewers used the same underlying AI model and may share blind spots. The choice of materials and questions can influence their judgments. Complete independence from author influence cannot be guaranteed. The review adds confidence in the mathematical interpretation. This attestation comes from the project, with no external certification.

<details>
<summary>What the reviewers challenged and how the findings were checked</summary>

- **Support of simple fields.** The manuscript uses bounded deterministic support. Lean allows sets of finite measure, which can be unbounded. A separate Lean check specialized the [window theorems](LevyIntegration/WindowMean.lean) to expanding bounded boxes and verified that the two conventions give the same Daniell mean and stochastic integral for predictable integrands.
- **Integrability.** The first excerpt omitted a preceding integrability argument. Reviewers checked the surrounding text and confirmed that it supplies the required hypothesis. Predictability alone would be insufficient.
- **Colored noise.** The [covariance identity](LevyIntegration/Variance/Colored/Kernel.lean) holds under integration. For a singular kernel the correlation integral may diverge at zero, so the identity gives no general pointwise finiteness guarantee.
- **Proof replay.** Lean’s kernel, NanoDa and con-ron in verified mode accepted an export containing every library theorem and its dependencies. It included 1,252 of the 1,253 declarations. The only omission was the compiler-generated helper `Noise.upper._unsafe_rec`, which con-ron declined because it is marked partial. No theorem depended on it.

</details>

[Build and check](#build-and-check) · [Integrability](#integrability-criterion) · [Laws](#linearity-and-deterministic-laws) · [Moments](#moment-estimates) · [Stopping](#integral-processes-and-stopping) · [Jump calculus](#marked-processes-and-jump-calculus) · [White noise](#centered-white-noise) · [Colored noise](#spatially-colored-noise) · [Gaussian noise](#gaussian-white-and-colored-noise) · [Mixed basis](#mixed-basis) · [Complete index](#complete-declaration-index) · [References and credits](#references-and-credits)

## Build and check

The [toolchain](lean-toolchain) and [Mathlib dependency](lakefile.toml) are pinned to version 4.36.0. From a fresh checkout with Elan installed, run

```sh
lake exe cache get
sh scripts/verify.sh
```

[The verification script](scripts/verify.sh) builds `LevyIntegration`, runs [Audit.lean](Audit.lean) and checks every [regression file](checks/). The audit compares the files under `LevyIntegration/` with the root import graph, rejects project axioms and checks the transitive axiom dependencies of every library declaration. It checks the per-module declaration tables for duplicate names and allows repeated equation lemmas only with identical types and proof terms. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [GitHub workflow](.github/workflows/lean.yml) runs this script.

Three additional checks are available after the build.

```sh
lake env python3 scripts/check_index.py
lake env lean --run scripts/Replay.lean
lake env python3 scripts/check_export.py
```

The [index check](scripts/check_index.py) uses [Lean declaration ranges](scripts/Declarations.lean) to verify the source links. It also compiles every Lean example in the README and guides in a separate file, treating warnings as errors. Pass `--write` to regenerate the index after editing the library. The [replay](scripts/Replay.lean) starts with dependencies alone. The [export check](scripts/check_export.py) verifies coverage against the [inventory](scripts/Inventory.lean) and runs `con-ron`, `nanoda_bin`, `leanchecker` and `leanchecker-paranoid`. It requires those programs and `leanexport` in the toolchain’s `bin` directory. The Python scripts use the standard library with Python 3.9 or later.

Two compiler-generated recursion helpers, `Noise.upper._unsafe_rec` and `pastGrid._unsafe_rec` in the `LevyIntegration` namespace, are excluded from replay and export. The axiom audit includes both and rejects any additional unsafe or partial declaration. All library theorems are included in replay and export.

**Scope of verification.** The checks concern the formal statements and their dependencies. The comparisons with the papers are mathematical readings of these statements. The [guide](docs/space-time.md#scope) lists the boundaries of the models. The review and receipt for the original release apply only to the revisions named there.

### Audit with lean-pkg

For the original release we used [lean-pkg 0.33.0](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae) to validate the **build and axiom receipt** for this library. The [receipt and verification log](.lean-receipts/) bind a clean build, a scan for unfinished proofs and the axiom audit to a specific commit, Lean toolchain and Mathlib revision. The scan found no proof placeholders. All 1,253 audited declarations use only the permitted axioms listed above.

To validate the original receipt from a Git clone, run the following command with lean-pkg installed. It identifies the audited commit and the release containing its receipt, so later README edits do not change which code is checked.

```sh
lean-pkg receipt check --repo . --name levy-integration-lean \
  --commit 882920b77185e13e1202fd6cc0df665f3ef66c70 \
  --at c5bb211fa5742e239eef8abebff72242c91ed643 --evidence-only
```

The original release check covered all 473 public theorems and their dependencies. The receipt records the build and axiom audit. The subsequent AI review is documented in the [project audit attestation](#lean-4-kernel-verification-and-blind-multi-persona-adversarial-review). Replay checks the proofs against their exported statements. The [lean-pkg comparator](https://github.com/lean-pkg/lean-pkg/blob/c160a4b878288bfeaa75a2e786ca8f5febc2edae/docs/comparator.md) also compares those statements with an independently specified challenge. This audit has no comparator receipt.

### Using the criterion

The original pure-jump interface remains available. See the [spatial example](checks/Spatial.lean) for the construction from a varying triplet and [the guide](docs/space-time.md) for the general criterion.

```lean
import LevyIntegration

open LevyIntegration MeasureTheory

example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : LevyIntegration.Field d Ω} (hH : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔ ξ.admissible H :=
  Noise.daniell_integrable_iff hH
```

## Noise and conventions

The next sections develop the homogeneous jump model. The [general construction](docs/space-time.md) allows a time-dependent spatial measure and measurable local characteristics.

[`Noise`](LevyIntegration/Noise.lean#L38) specifies a probability space, a complete right-continuous filtration, a drift $b\in\mathbb R$, a Lévy measure $\nu$ and an adapted random measure $N$. Write $`\lambda(ds,dy)=ds\,dy`$ on $(0,\infty)\times\mathbb R^d$ and $\mu=\lambda\otimes\nu$. Lean calls these measures [`base`](LevyIntegration/Noise.lean#L28) and [`Noise.intensity`](LevyIntegration/Noise.lean#L67). We have

```math
\nu(\{0\})=0,\qquad \int(1\wedge |z|^2)\,\nu(dz)<\infty.
```

The law need not be symmetric. Given the past at time $s$, counts on disjoint future sets of finite intensity have the joint law of independent Poisson variables with parameters given by $\mu$. If the filtration contains information beyond the history of $N$, the same future-law assumption is required for that filtration.

The value of a field is written `H ((s,y),ω)`. [`Noise.Predictable`](LevyIntegration/Noise.lean#L77) requires joint measurability and, on nonnegative times, measurability for the predictable σ-algebra times the spatial Borel σ-algebra. Compare [BJ](#ref-bj), Lemma A.2, for the product formulation. Lean takes this formulation as part of the definition.

## Integrability criterion

Use $`\chi(r)=r\mathbf{1}_{\{|r|\le 1\}}`$. For a constant multiplier $h$, define

```math
B(h)=bh+\int\big(\chi(hz)-h\chi(z)\big)\,\nu(dz),
\qquad
\Phi_2(h)=\int(1\wedge |hz|^2)\,\nu(dz).
```

For predictable $H$, [`Noise.daniell_integrable_iff`](LevyIntegration/Necessity.lean#L128) identifies Daniell integrability with [`Noise.admissible`](LevyIntegration/Integral.lean#L29). Equivalently, **both** of the following integrals must be finite almost surely.

```math
\int |B(H)|\,d\lambda <\infty,
\qquad
\int \Phi_2(H)\,d\lambda <\infty.
```

These are [CK](#ref-ck), Theorem 4.1, (4.1) and (4.3), with positive time, homogeneous characteristics and zero continuous covariance. The continuous term (4.2) vanishes. The theorem identifies $L^{1,0}(M)$ and $L^0(M)$ in the orthogonal case. Lean works directly with the $L^{1,0}$ Daniell construction. The [predictable kernel model](LevyIntegration/Kernel/Model.lean) also allows random coefficients. The general enlargement in (2.6)–(2.8) and arbitrary covariance bimeasures are outside this model. The [mixed criterion](#mixed-basis) below includes the continuous term for a constant Gaussian coefficient. The formulas for $B$ and the transformed jumps correspond to Theorem 3.5, (3.5) and (3.7).

### The Daniell mean

A simple field is predictable, has finite range and vanishes outside a deterministic set of finite $\lambda$-measure. Its integral $I(S)$ is the sum of its nonzero values multiplied by the basis values of the corresponding level sets. See [`Noise.basis_sum`](LevyIntegration/Basis.lean#L53) and [CK](#ref-ck), §2, (2.1)–(2.2).

The construction follows the approach of [Bi](#ref-bi) and [BiJ](#ref-bij) as presented in [CK](#ref-ck), §2. For predictable $H$, the mean is

```math
D(H)=\sup_{\substack{S\ \mathrm{simple}\\ |S|\le |H|}}\mathbb E[1\wedge |I(S)|].
```

[`Noise.outerMean`](LevyIntegration/Extension.lean#L29) first takes the simple-test supremum under a nonnegative majorant, then the infimum over majorants of $|H|$ obtained as pointwise suprema of simple fields. [`Noise.abs_fromBelow`](LevyIntegration/Majorants.lean#L31) and [`Noise.outerMean_eq`](LevyIntegration/Extension.lean#L39) show that this gives exactly $D(H)$ for predictable $H$. Integrability means that simple $S_n$ exist with $D(H-S_n)\to0$. The definition makes no prior assumption that either characteristic integral is finite.

### Three constructions

**1. Daniell extension.** In [`Noise.Extension`](LevyIntegration/Extension.lean#L34), the finite sums $I(S_n)$ converge in probability to $I$ and the outer means of the errors tend to zero. This is [CK](#ref-ck), (2.3), with $p=0$.

**2. Jump cutoffs.** In [`Noise.IsIntegral`](LevyIntegration/Integral.lean#L46), the characteristic conditions hold and, with $`R_j(r)=r\mathbf{1}_{\{|r|\gt 1/(j+1)\}}`$, the following quantities converge to $I$ in probability.

```math
\int B(H)\,d\lambda+\int R_j(Hz)\,dN-\int\chi(R_j(Hz))\,d\mu.
```

**3. Localized Lévy–Itô decomposition.** In [`Noise.Canonical`](LevyIntegration/Canonical.lean#L37), the drift, the raw sum of jumps with $|Hz|\gt 1$ and the compensated small jumps give $I$. Stopping at successive levels of the integrated characteristic permits the small-jump construction in $L^2$. Compare the decomposition in [CK](#ref-ck), Theorem 3.2.

[`Noise.integral_exists_measurable`](LevyIntegration/Canonical.lean#L50) gives a measurable representative. [`Noise.extension_iff_integral`](LevyIntegration/Necessity.lean#L134) and [`Noise.extension_iff_canonical`](LevyIntegration/Necessity.lean#L139) prove equivalence for predictable fields. The predictability hypothesis in [`Noise.Extension.unique`](LevyIntegration/Extension.lean#L64) matters. Its almost sure uniqueness conclusion applies to predictable fields, with no such claim for arbitrary nonmeasurable inputs. By [`Noise.Extension.tendsto`](LevyIntegration/DaniellCriterion.lean#L41), **every** simple approximation converging in the mean yields the same limit in probability.

[`Noise.windowMean_eq`](LevyIntegration/WindowMean.lean#L94), [`Noise.windowOuterMean_eq`](LevyIntegration/WindowMean.lean#L159), [`Noise.window_integrable_iff`](LevyIntegration/WindowMean.lean#L252) and [`Noise.window_extension_iff`](LevyIntegration/WindowMean.lean#L235) allow a fixed increasing exhaustion by deterministic measurable windows of finite volume. Each simple test or approximant can then be supported in one of these windows. This explains the link with the exhausting sets of [CK](#ref-ck), Definition 2.1.

### Proof of the two directions

**Sufficiency.** For $|c|\le1$, [`Noise.characteristic_scale_le`](LevyIntegration/CharacteristicDCT.lean#L60) gives $|B(ch)|+\Phi_2(ch)\le 2(|B(h)|+\Phi_2(h))$. Compare [CK](#ref-ck), Lemma 4.2. The estimate [`Noise.probability_le_capped_characteristic`](LevyIntegration/Continuity.lean#L208) bounds the tail probability of an integral using the expectation of the integrated characteristic capped at one. Dominated convergence and simple approximation then give the extension.

**Necessity.** The library uses finite partitions, control of collisions and averaging over signs to prove [`Noise.sample_mean`](LevyIntegration/JumpMean.lean#L104),

```math
\mathbb E\!\left[1\wedge\int(1\wedge |Hz|^2)\,dN\right]\le 400 D(H).
```

Applying this bound to the approximation errors gives almost sure finiteness of the observed sum of capped squares. [`Noise.intensity_finite_of_sample`](LevyIntegration/ReverseCompensation.lean#L277) passes to its compensator by a stopped second moment argument. To recover absolute drift integrability, [`Noise.bad_drift_le_mean`](LevyIntegration/DriftNecessity.lean#L266) tests the sign of the transformed drift outside finite windows. The proof and the constant 400 belong to this implementation. The comparison to [CK](#ref-ck) concerns the two-sided criterion.

## Linearity and deterministic laws

[`Noise.integralLinear`](LevyIntegration/Algebra/Linear.lean#L117) maps predictable admissible fields linearly to almost sure equivalence classes of random variables. [`Noise.integralLinear_congr`](LevyIntegration/Algebra/Linear.lean#L133) respects equality almost everywhere for $\lambda\otimes P$. For disjoint predictable regions, [`Noise.integralOn_iUnion`](LevyIntegration/Algebra/Integral.lean#L159) gives convergence of the partial sums **in probability** when the restriction to the union is admissible. Compare [CK](#ref-ck), Definition 2.1(1)(b) and (2.5).

[`Noise.dominated_mean_limit`](LevyIntegration/WindowMean.lean#L206) controls pointwise vanishing errors under an admissible predictable envelope. [`Noise.IsIntegral.tendsto_of_dominated`](LevyIntegration/Algebra/Integral.lean#L82) gives convergence of integrals when the pointwise errors are dominated in this way. These are forms of the dominated convergence assertion of [CK](#ref-ck), Theorem 2.3. [`Noise.daniell_scaling_iff`](LevyIntegration/Rules/Scaling.lean) gives the scaling characterization (2.4) for the original outer mean. It also follows for every [order-continuous simple rule](LevyIntegration/Rules/Scaling.lean), as does the equivalent [boundedness in probability](LevyIntegration/Rules/Tails.lean) of dominated simple integrals.

For deterministic measurable admissible $f$, [`Noise.IsIntegral.phase_deterministic`](LevyIntegration/Law/Deterministic.lean#L89) gives

```math
\mathbb E e^{iu I(f)}
=\exp\!\left(iu\int B(f)\,d\lambda+
 \int\big(e^{iufz}-1-iu\chi(fz)\big)\,d\mu\right).
```

For a deterministic measurable set $A$ of finite volume, [`Noise.BasisValue.charFun`](LevyIntegration/Law/Exponent.lean#L58) specializes this to $\exp(\lambda(A)\Psi(u))$, where

```math
\Psi(u)=iub+\int\big(e^{iuz}-1-iu\chi(z)\big)\,\nu(dz).
```

[`Noise.IsIntegral.iIndepFun`](LevyIntegration/Law/Independence.lean#L99) and [`Noise.BasisValue.iIndepFun`](LevyIntegration/Law/Independence.lean#L109) prove joint independence for deterministic functions with pairwise disjoint supports and for disjoint finite-volume sets. Disjointness alone gives no such conclusion for random predictable integrands.

Compare [RR](#ref-rr), Proposition 2.5, Proposition 2.6 and Theorem 2.7(iv), and [CK](#ref-ck), Remark 4.4. [RR](#ref-rr) uses $\tau(z)=z/(1\vee|z|)$. To compare the same law, use $`b_\tau=b_\chi+\int(\tau-\chi)\,d\nu`$. The library derives these formulas from the stipulated Poisson model. The full classification of infinitely divisible laws is outside its scope.

## Moment estimates

Write $\widetilde N=N-\mu$ for compensated integration. [`Noise.compensation`](LevyIntegration/Compensation.lean#L164) proves $`\mathbb E\int U\,dN=\mathbb E\int U\,d\mu`$ for nonnegative predictable marked $U$. For finite-intensity future sets $B,C$ and a past event $A$, [`Noise.setIntegral_centeredCount_mul`](LevyIntegration/PoissonCovariance.lean#L214) gives $\mathbb E[\mathbf1_A\widetilde N(B)\widetilde N(C)]=P(A)\mu(B\cap C)$. Compare [E](#ref-e), §2.2, (2.9), Lemma 2.9 and (2.14).

For real predictable marked $R$, assume $`Q_p(R)=\mathbb E\int |R|^p\,d\mu\lt \infty`$ in the following statements.

| Range | Result | Proof and comparison |
| --- | --- | --- |
| $0\lt p\le1$ | The raw sum is absolutely convergent almost surely and its $p$-th absolute moment is at most $Q_p(R)$. | [`Noise.poisson_integrable_ae`](LevyIntegration/SmallPower.lean#L99), [`Noise.poisson_moment_le`](LevyIntegration/SmallPower.lean#L87) · [CDH](#ref-cdh), Lemma A.2(3) |
| $1\le p\le2$ | The centered cutoffs converge in probability to a variable with $p$-th absolute moment at most $C_p Q_p(R)$. | [`Noise.compensated_power`](LevyIntegration/PowerIntegral.lean#L91) · [MR](#ref-mr), Theorem 3.2 with $\alpha=p$, scalar terminal bound. Compare [CDH](#ref-cdh), (A.3), for $1\lt p\le2$. |
| $p=2$ | The mean-square compensated limit has mean zero and second moment exactly $Q_2(R)$. | [`Noise.CompensatedL2.mean_zero`](LevyIntegration/Variance/Mean.lean#L77), [`Noise.CompensatedL2.energy_eq`](LevyIntegration/Variance/Exact.lean#L180) · [E](#ref-e), Theorem 2.11 |

[`Noise.isometry`](LevyIntegration/Isometry.lean#L148) is the earlier **upper bound** for inputs of finite expected absolute integral. The exact equality above is proved separately. The power estimates concern scalar terminal values. The full maximal inequality in [MR](#ref-mr) is stronger.

### Agreement on a measurable event

[`Noise.local_moment`](LevyIntegration/LocalMoment.lean#L79) combines the two moment regimes. Let $0\lt p\le2$, let $H$ be predictable with integral $I$, and let $R$ be real predictable with $Q_p(R)\lt \infty$. Suppose that almost surely on a measurable event $E$, the equality $R=Hz$ holds $N_\omega$-almost everywhere and $`\mu\{R\ne Hz\}\lt \infty`$. Then

```math
D_p=\int B(H)\,d\lambda+
\int\big(\mathbf1_{\{p\ge1\}}R-\chi(Hz)\big)\,d\mu,
\qquad
\mathbb E[\mathbf1_E|I-D_p|^p]\le C_p Q_p(R).
```

The second integral in $D_p$ keeps the difference together. Its two terms need not be integrable separately. Only the left side is restricted to $E$. Centering starts at $p=1$. The event restriction and the correction are proved in [`Noise.retained_identity`](LevyIntegration/LocalMoment.lean#L20) and [`Noise.retained_limit`](LevyIntegration/LocalMoment.lean#L54) as part of this construction.

## Integral processes and stopping

A predictable $H$ is [`Noise.LocallyAdmissible`](LevyIntegration/Process/Stopping.lean#L39) if the criterion holds on every deterministic interval $(0,t]$ over all space. This requires no moment bound at infinity. Write $I_t(H)=I(\mathbf1_{(0,t]}H)$.

[`Noise.LocallyAdmissible.cutoff_ucp`](LevyIntegration/Process/Ucp.lean#L32) proves that the cutoff processes are uniformly Cauchy in probability on bounded intervals. [`Noise.LocallyAdmissible.exists_cadlag_limit`](LevyIntegration/Process/Cadlag.lean#L45) obtains one deterministic subsequence converging almost surely locally uniformly to an adapted càdlàg process. Compare the finite-horizon approximation arguments of [BN](#ref-bn), Lemma 2.1 and Theorems 2.2–2.3. The cutoffs and moment assumptions there differ.

For a stopping time $\tau$ that may equal infinity, the library proves

```math
I_{t\wedge\tau}(H)=I_t(\mathbf1_{(0,\tau]}H).
```

- At fixed $t$, [`Noise.IsIntegralProcess.before_stop`](LevyIntegration/Process/Interval.lean#L84) gives equality with the original integral on $`\{t\le\tau\}`$. Compare [J](#ref-j), Lemma A.5, (84), which uses a sequence of localizing stopping times.
- For each fixed $\tau$, [`Noise.IsIntegralProcess.stopped_indistinguishable`](LevyIntegration/Process/Cadlag.lean#L104) gives the displayed identity outside one null set **for all $t$** when both versions are almost surely right-continuous.
- If $\tau$ is almost surely finite, [`Noise.IsIntegralProcess.stoppedValue`](LevyIntegration/Process/StoppedValue.lean#L49) identifies the terminal value of a right-continuous version with $I(\mathbf1_{(0,\tau]}H)$. No deterministic bound on $\tau$ is needed.

For the compensated Poisson case on a finite horizon, compare [ZBH](#ref-zbh), Remark 2.8 and (2.7), (2.11).

```lean
import LevyIntegration.Process

open LevyIntegration MeasureTheory
open scoped NNReal

example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : LevyIntegration.Field d Ω}
    (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, IsCadlag fun t => X t ω) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        ξ.IsIntegralProcess (Noise.stopAt τ H) (stoppedProcess X τ) :=
  ha.exists_cadlag_stopped hp
```

## Marked processes and jump calculus

The first results below are for marked Poisson integrals. For locally integrable drivers with both Gaussian and jump components, see the [process formulas](docs/calculus.md). Import `LevyIntegration.DaniellCalculus` for the general simple-rule theorems.

Let $R(\omega,s,y,z)$ be a real predictable marked field. It can depend on the jump mark in an arbitrary measurable way. Write $`Q_p(R)=\mathbb E\int |R|^p\,d\mu`$. A finite time horizon can be encoded by setting the field to zero after the horizon.

**The driver.** For $Q_2(R)\lt \infty$, [the marked process theorem](LevyIntegration/Process/MarkedLimit.lean) constructs a càdlàg version of $`M_t=\int_{(0,t]}R\,d\widetilde N`$. A single subsequence of centered cutoffs converges almost surely uniformly on every bounded time interval. The process is a [square-integrable martingale](LevyIntegration/Process/MarkedMartingale.lean). The [simplicity proof](LevyIntegration/JumpTimes.lean) rules out simultaneous points at different locations or marks. On one event of probability one, $\Delta M_s$ equals the observed amplitude at every positive time, with zero on empty slices.

### Doléans–Dade exponential

For a nonnegative representative of $R$ with $Q_2(R)\lt \infty$, [`RealPredictable.exists_doleansDade_process`](LevyIntegration/DoleansDade/Process.lean) gives an adapted, strictly positive càdlàg process starting at one. On one event of probability one, for every $t$,

```math
J_t=\int_{(0,t]}(R-\log(1+R))\,dN,\qquad
Y_t=e^{M_t-J_t}=e^{M_t}\prod_{0\lt s\le t}(1+\Delta M_s)e^{-\Delta M_s}.
```

The product converges absolutely and $Y_s=Y_{s-}(1+\Delta M_s)$ for $s\gt 0$. The [logarithmic bound](LevyIntegration/DoleansDade/Basic.lean) is $0\le x-\log(1+x)\le x^2/2$ for $x\ge0$. When $Q_1(R)\lt \infty$ as well, the [log–Poisson identity](LevyIntegration/DoleansDade/Log.lean) gives $`Y_t=\exp(\int_{(0,t]}\log(1+R)\,dN-\int_{(0,t]}R\,d\mu)`$ simultaneously for all $t$.

For [signed jumps](LevyIntegration/DoleansDade/Signed.lean), square summability alone suffices for absolute convergence of the product. It vanishes exactly when some jump in the interval equals $-1$. The positivity and logarithmic assertions above use nonnegative marks.

**Stochastic integral equation.** For the same nonnegative $R$ with finite $Q_2(R)$, [`RealPredictable.exists_unique_doleansDade`](LevyIntegration/DoleansDade/Uniqueness.lean) constructs the driver and proves that the exponential is the unique solution up to indistinguishability of

```math
Y_t=1+\int_{(0,t]}Y_{s-}R\,d\widetilde N.
```

[`SolvesDD`](LevyIntegration/DoleansDade/Equation.lean) uses a local marked integral defined by eventual agreement with càdlàg square-integrable processes on every bounded interval. The proof first treats [retained jumps](LevyIntegration/DoleansDade/Finite.lean) and passes to the limit with smooth cutoffs. [Logarithmic inversion](LevyIntegration/DoleansDade/Inverse.lean) before a possible first disagreement proves uniqueness without a sign or moment assumption on the competing solution. The martingale assertion concerns the driver $M$. For a locally integrable space–time driver, the [signed equation and uniqueness theorem](LevyIntegration/DaniellCalculus/Solution.lean) includes jumps equal to or below $-1$. The [product formula](LevyIntegration/DaniellCalculus/Signed.lean) includes the continuous bracket.

### Itô formula

For $Q_1(R)\lt \infty$, [`RealPredictable.ito_finiteVariation`](LevyIntegration/Ito/Poisson.lean) gives the following identity for the difference of the raw integral and its compensator, denoted by $X$. It holds simultaneously for every $T\gt 0$ and every [admissible test](LevyIntegration/Ito/Test.lean) $v$. The test has a bounded time density and a bounded continuous spatial derivative on the time strip.

```math
\begin{aligned}
v(T,X_T)-v(0,X_0)
&=\int_0^T v_s(s,X_{s-})\,ds
+\int_{(0,T]}v_x(s,X_{s-})R\,d\widetilde N
\\ &\quad+\sum_{0\lt s\le T}\big[v(s,X_s)-v(s,X_{s-})-v_x(s,X_{s-})\Delta X_s\big].
\end{aligned}
```

Lean expresses the linear term as the difference of two ordinary integrals and the jump sum as an unconditional `HasSum`. The deterministic proof adapts the time-grid argument from the StablePAM comparison proof. The library has no StablePAM dependency.

For $Q_2(R)\lt \infty$, [`RealPredictable.exists_ito_jumps`](LevyIntegration/Ito/JumpRemainder.lean) proves $`\sum_{0\lt s\le t}(\Delta M_s)^2=\int_{(0,t]}R^2\,dN`$ and absolute convergence of the correction for every scalar $C^2$ function. The analytic lemma applies to any càdlàg path with square-summable jumps.

[**Time-dependent L² formula.**](LevyIntegration/Ito/Square.lean) For an adapted right-continuous version of $M$, `RealPredictable.ito_L2` proves the displayed identity with $X=M$ for each fixed $T\gt 0$ and test $v$. It assumes finite $Q_2(R)$ alone. In addition to the test conditions above, the spatial Taylor remainder must admit a quadratic bound uniform in time on each compact state interval. The proof uses a [predictable left limit](LevyIntegration/Process/LeftLimit.lean), mean-square convergence of the linear term and [dominated convergence of the jump sum](LevyIntegration/Ito/Passage.lean).

[**Scalar process formula.**](LevyIntegration/Ito/Local.lean) For every fixed $f\in C^2(\mathbb R)$, `RealPredictable.ito_C2` gives, on one event of probability one for all $t\ge0$,

```math
f(M_t)-f(M_0)=I_t+\sum_{0\lt s\le t}\big[f(M_s)-f(M_{s-})-f'(M_{s-})\Delta M_s\big],
\qquad I_t=\int_{(0,t]} f'(M_{s-})R\,d\widetilde N.
```

When $f'$ is bounded, [`ito_scalar`](LevyIntegration/Ito/Scalar.lean) uses the L² integral directly. For unrestricted growth, [`IsLocalMarkedIntegral`](LevyIntegration/Process/MarkedLocal.lean) requires càdlàg L² approximations whose fields and paths eventually agree on every bounded interval almost surely. Lean proves uniqueness up to indistinguishability. The [local square-martingale theorem](LevyIntegration/Marked/Martingale.lean) supplies the localization without requiring global expected energy.

[**Exponential test.**](LevyIntegration/DoleansDade/Exponential.lean) For $f(x)=e^x$, `ito_exp` expresses each nonlinear term as $e^{M_s}(1-(1+\Delta M_s)e^{-\Delta M_s})$. The multiplicative factor is the one in the Doléans–Dade product. The identity applies to signed marks and uses $e^{M_{s-}}$ in the linear integral.

### Multidimensional Itô formula with continuous covariation

Fix $T\gt 0$ and a finite-dimensional càdlàg process $X$ with measurable values at each time. Let $C^{ij}$ be the proposed continuous covariation entries. [`ContinuousBracket`](LevyIntegration/Ito/CovariationMatrix.lean) represents them by integrable densities against a common atomless measure, which can be singular with respect to time. The clock and densities can depend on the path.

On the uniform grid, compare the sums of $\Delta_k X^i\Delta_k X^j$ over each interval $(a,b]$ between nodes with

```math
C^{ij}_b-C^{ij}_a+\sum_{a\lt s\le b}\Delta X^i_s\Delta X^j_s.
```

Suppose the [maximum absolute error](LevyIntegration/Ito/Nodes.lean) over all coordinates and pairs of nodes tends to zero in probability. For any $f\in C^2(\mathbb R^m)$, [`RawCovariationInMeasure.ito`](LevyIntegration/Ito/RawProbability.lean) constructs $I_T$ as the limit in probability of the left sums $\sum_k Df(X_{t_k})\Delta_k X$ and proves almost surely

```math
\begin{aligned}
 f(X_T)-f(X_0)
 &= I_T+\frac12\sum_{i,j}\int_{(0,T]}\partial_{ij}f(X_{s-})\,dC^{ij}_s
 \\ &\quad+\sum_{0\lt s\le T}
 \big[f(X_s)-f(X_{s-})-Df(X_{s-})\Delta X_s\big].
\end{aligned}
```

The proof derives summability of the jump correction and convergence with the Hessian weights. [`HasRawCovariation.ito`](LevyIntegration/Ito/CovariationRaw.lean) gives a pathwise version from convergence on every fixed subinterval. [`CovariationInMeasure.ito`](LevyIntegration/Ito/Probability.lean) identifies a given probability limit of the left sums. This fixed-horizon Jacod–Shiryaev identity takes covariation convergence as a hypothesis. For the space–time integrals, [`SimpleRule.Regular.ito_of_fields`](LevyIntegration/DaniellCalculus/Ito.lean) **proves the convergence**, constructs the gradient integral and gives the identity simultaneously at all times for each fixed test. Deriving the convergence for every abstract semimartingale remains a separate problem. See the [calculus guide](docs/calculus.md).

## Centered white noise

[`Noise.White`](LevyIntegration/Variance/Energy.lean#L29) adds the two hypotheses

```math
m_2=\int z^2\,\nu(dz)<\infty,\qquad b=-\int_{|z|>1}z\,\nu(dz).
```

This choice of drift centers the large jumps without requiring a finite absolute first moment near zero. Compare [BJ](#ref-bj), (2)–(3). For predictable $H,G$ with finite expected space-time square integrals, [`Noise.White.integral_iff`](LevyIntegration/Variance/White.lean#L65) and [`Noise.White.extension_iff`](LevyIntegration/Variance/White.lean#L80) identify the general and Daniell integrals with

```math
L(H)=\int H(s,y)z\,\widetilde N(ds,dy,dz).
```

[`Noise.White.mean_zero`](LevyIntegration/Variance/Martingale.lean#L31) and [`Noise.White.covariance`](LevyIntegration/Variance/Covariance.lean#L84) give

```math
\mathbb E L(H)=0,\qquad
\mathbb E[L(H)L(G)]=m_2\,\mathbb E\int HG\,d\lambda.
```

For finite-volume sets the covariance is $m_2\lambda(A\cap B)$. For a spatial test at two times the time factor is $t\wedge s$. See [`Noise.White.basis_covariance`](LevyIntegration/Variance/Test.lean#L164) and [`Noise.White.test_covariance`](LevyIntegration/Variance/Test.lean#L126). Compare [B](#ref-b), §2, (4)–(8) and Lemma 2.4(b), and [BJ](#ref-bj), (15)–(16) for deterministic inputs and (19)–(20) for predictable inputs.

[`Noise.White.integralL2`](LevyIntegration/Variance/Operator.lean#L90) is a continuous linear map on square-integrable classes admitting a predictable representative. [`Noise.White.norm_integralL2`](LevyIntegration/Variance/Operator.lean#L98) gives $`\|L(H)\|_2=\sqrt{m_2}\|H\|_2`$, including $m_2=0$.

With finite expected energy on every bounded time interval, [`Noise.White.cadlag_martingale`](LevyIntegration/Variance/Process.lean#L24) gives a càdlàg square-integrable martingale $M_t=L_t(H)$. The process

```math
A_t=m_2\int_0^t\int_{\mathbb R^d}H(s,y)^2\,dy\,ds
```

is predictable, starts at zero and has almost surely continuous nondecreasing paths. The process $M_t^2-A_t$ is a martingale. See [`Noise.Predictable.varianceProcess_predictable`](LevyIntegration/Variance/Bracket.lean#L146), [`Noise.varianceProcess_paths`](LevyIntegration/Variance/Bracket.lean#L56) and [`Noise.White.square_martingale`](LevyIntegration/Variance/Martingale.lean#L237). Compare [B](#ref-b), Corollary 2.6, and the diagonal case of [W](#ref-w), Theorem 2.5, (2.10) and (2.12). The library proves these properties directly without an abstract uniqueness theorem for predictable brackets.

## Spatially colored noise

For a real measurable kernel $\kappa$, the spatial transform and integral are

```math
(T_\kappa H)(s,y,\omega)=\int_{\mathbb R^d} H(s,x,\omega)\kappa(y-x)\,dx,
\qquad X(H)=L(T_\kappa H).
```

[`Noise.ColorDomain`](LevyIntegration/Variance/Colored/Basic.lean#L28) requires predictability of $H$, absolute convergence of the spatial integral almost everywhere and finite expected energy of $T_\kappa H$. The transform preserves predictability and commutes with time restriction and stopping.

**Relation to the papers.** The convolution convention is that of [B](#ref-b), Remarks 3.4–3.5, and [BJ](#ref-bj), §3, (35) and (38). In [BJ](#ref-bj), Lemma 3.1 establishes (38) for inputs in $\mathcal P_+$ from a separate construction. Here [`Noise.ColoredIntegral`](LevyIntegration/Variance/Colored/Basic.lean#L38) **defines** $X(H)$ by the transformed white integral. [`Noise.White.colored_iff_daniell`](LevyIntegration/Variance/Colored/Basic.lean#L54) and [`Noise.White.colored_iff_compensated`](LevyIntegration/Variance/Colored/Basic.lean#L49) prove the two representations on this physical-space domain. The inclusion from $\mathcal P_+$, identification with a separately constructed Walsh integral and the Fourier theory for distribution-valued inputs are outside these results.

**Covariance.** [`Noise.ColoredIntegral.isometry`](LevyIntegration/Variance/Colored/Basic.lean#L70) and [`Noise.ColoredIntegral.covariance`](LevyIntegration/Variance/Colored/Basic.lean#L75) give the white-noise identities with $H,G$ replaced by their transforms. For deterministic spatial tests, [`Noise.ColorValue.covariance`](LevyIntegration/Variance/Colored/Test.lean#L77) gives

```math
\mathbb E[X_t(\varphi)X_s(\psi)]
= m_2(t\wedge s)\int(\varphi*\kappa)(y)(\psi*\kappa)(y)\,dy.
```

Under [`ColorFubini`](LevyIntegration/Variance/Colored/Kernel.lean#L55), [`Noise.ColorValue.kernel_covariance`](LevyIntegration/Variance/Colored/Kernel.lean#L120) rewrites the spatial pairing as

```math
\iint\varphi(x)\psi(y)f(x-y)\,dx\,dy,\qquad
f(h)=\int\kappa(z)\kappa(z+h)\,dz.
```

Compare [BJ](#ref-bj), (28), (32) and (35)–(37). If $\kappa\in L^2$, the defining integral for $f$ is finite at every displacement. For more general kernels the identity is under the integral sign, so no pointwise finiteness at every displacement is asserted. The Fubini condition holds when the convolutions of the absolute values are square-integrable. In particular, if both test functions belong to the test domain, it suffices that the kernel and both test functions are nonnegative. The two Young estimates [`spatial_young`](LevyIntegration/Variance/Colored/Examples.lean#L82) and [`spatial_young_left`](LevyIntegration/Variance/Colored/Examples.lean#L118) cover $L^1$ tests with $L^2$ kernels and $L^2$ tests with $L^1$ kernels, including indicators of finite-volume sets. See [G](#ref-g), Theorem 1.2.12.

**Completion and processes.** [`Noise.colorSpace`](LevyIntegration/Variance/Colored/Completion.lean#L71) is the closed linear span of the transformed fields in $L^2(\lambda\otimes P)$. Fields with the same transform almost everywhere represent the same element. [`Noise.White.norm_coloredL2`](LevyIntegration/Variance/Colored/Completion.lean#L87) gives the factor $\sqrt{m_2}$ in this norm. [`Noise.White.coloredL2_eq`](LevyIntegration/Variance/Colored/Completion.lean#L94) and [`Noise.White.coloredL2_limit`](LevyIntegration/Variance/Colored/Completion.lean#L104) recover the physical integral and show that all approximating sequences give the same mean-square limit.

Under the corresponding local energy hypothesis, [`Noise.White.colored_cadlag`](LevyIntegration/Variance/Colored/Process.lean#L97) gives a càdlàg square-integrable martingale. [`Noise.ColoredProcess.square_martingale`](LevyIntegration/Variance/Colored/Process.lean#L79) and [`Noise.ColoredProcess.stopped_indistinguishable`](LevyIntegration/Variance/Colored/Process.lean#L108) transport the compensated-square and stopping identities. At an almost surely finite but unbounded stopping time, [`Noise.ColoredProcess.stoppedValue`](LevyIntegration/Variance/Colored/Process.lean#L126) gives the general integral without asserting finite terminal variance.

```lean
import LevyIntegration.Variance.Colored

open LevyIntegration MeasureTheory

example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {κ φ : Space d → ℝ}
    (hw : ξ.White) (hk : Measurable κ) (hp : Measurable φ)
    (hκ : MemLp κ 2) (hφ : Integrable φ) :
    ∃ X, ξ.ColorValue κ φ X ∧ Martingale X ξ.F P ∧
      (∀ t, MemLp (X t) 2 P) ∧ ∀ ω, IsCadlag fun t => X t ω :=
  hw.colorTest_cadlag (Noise.ColorTest.of_integrable hk hp hκ hφ)
```

## Gaussian white and colored noise

[`Noise.SimpleRule`](LevyIntegration/Gaussian/Daniell.lean) separates the values of simple predictable integrals from their Daniell mean. Its extension is unique up to almost sure equality. For the original Lévy rule the mean agrees by definition, and `levyRule_extension` proves equivalence with the original extension on predictable fields.

**Construction of the predictable Itô isometry.** [`Noise.Isonormal`](LevyIntegration/Gaussian/Isonormal.lean) takes a linear family on deterministic $L^2(\lambda)$ with centered Gaussian law of variance $`\|f\|_2^2`$. Tests supported in the past are adapted and future tests are independent of the past. Conditional second moments give the isometry on elementary predictable rectangles. [Density](LevyIntegration/Gaussian/Construction/Density.lean) and [closure of the graph](LevyIntegration/Gaussian/Construction/Graph.lean) extend it to predictable $L^2(\lambda\otimes P)$. The constructor `Isonormal.toGaussianWhite` also proves centering, agreement on deterministic tests and the predictable event rule. [`Noise.noJumps`](LevyIntegration/Gaussian/Carrier.lean) supplies a filtration carrier with zero jump measure and drift.

**Daniell identification.** For predictable $H$ with $`\mathbb E\int |H|^2\,d\lambda\lt \infty`$, [`GaussianWhite.extension_iff`](LevyIntegration/Gaussian/Extension.lean) identifies the Daniell integral with the constructed isometry. A random predictable integral need not have a Gaussian law.

**Almost surely finite energy.** Put $`E_H(\omega)=\int |H(y,\omega)|^2\,\lambda(dy)`$ and $L(H)=\mathbb E[1\wedge E_H]$. [`daniell_integrable_iff` and `daniell_criterion`](LevyIntegration/Gaussian/Necessity.lean) prove, for predictable $H$,

```math
H\text{ is approximable in the Gaussian Daniell mean}
\iff \exists I,\ \mathrm{Extension}_W(H,I)
\iff E_H<\infty\quad\text{a.s.}
```

The [lower](LevyIntegration/Gaussian/CellBound.lean) and [upper](LevyIntegration/Gaussian/EnergyMean.lean) estimates yield $L(H)\le100D_W(H)$ and $D_W(H)\le L(H)+\sqrt{2L(H)}$. The [local integral](LevyIntegration/Gaussian/LocalValues.lean) agrees with each stopped integral on the event that the total energy is within the stop level. These stopped values stabilize almost surely.

[An example with infinite expected energy](checks/InfiniteExpectedEnergy.lean) uses a Poisson variable $N$ known at time zero and independent of the Gaussian source. On a fixed box of positive finite volume the field equals $1/\sqrt{\mathbb P(N=n)}$ when $N=n$. Each path has finite energy. Every value of $n$ contributes the same positive amount to the expectation. Lean constructs a unique Daniell value and a continuous local martingale for the field and rules out a representative in the original $L^2$ domain.

For predictable $H,G$ supported on a finite-measure window and partitions into cells $A$ of measure at most $1/(n+1)$, the sums $\sum_A W(1_AH)W(1_AG)$ converge to $`\int HG\,d\lambda`$. Convergence holds in $L^1$ by the [cell covariation theorem](LevyIntegration/Gaussian/CellCovariation.lean) under finite expected energies and [in probability](LevyIntegration/Gaussian/CellLocal.lean) under almost surely finite energies. The partitions may be nonnested.

**Spatial coloring.** The same theorem applies to $`H*\kappa`$ under [`ColorDomain`](LevyIntegration/Variance/Colored/Basic.lean). Domination and approximation in the mean take place after convolution. For [spatial tests](LevyIntegration/Gaussian/Test.lean) the centered Gaussian marginals have variance $`t\|\varphi*\kappa\|_2^2`$ and

```math
\mathbb E[X_t(\varphi)X_s(\psi)]
=(t\wedge s)\int (\varphi*\kappa)(y)(\psi*\kappa)(y)\,dy.
```

The white formulas use the untransformed tests. For a measurable kernel, a predictable field and an almost everywhere defined, absolutely integrable spatial convolution, [`colored_daniell_criterion`](LevyIntegration/Gaussian/Necessity.lean) requires exactly $`E_{H*\kappa}\lt \infty`$ almost surely.

**Source and paths.** [`Source.Gaussian.white d`](LevyIntegration/Source/White.lean) constructs the filtered source from the spatial dimension. [`GaussianWhite.process_criterion`](LevyIntegration/Gaussian/Version.lean) requires exactly almost surely finite energy on each finite horizon. It produces a continuous local martingale. The [bracket proof](LevyIntegration/Quadratic/White.lean) treats the full spatial domain. For two fields the continuous covariation at time $t$ is the integral of their product over $(0,t]$ and all space.

### Two domains for Gaussian coloring

The distinction is where domination by the field is imposed.

1. **After convolution.** [`LocalColoredIntegral`](LevyIntegration/Gaussian/LocalValues.lean) and the [colored process criterion](LevyIntegration/Gaussian/Version.lean) use the transformed field. Under the measurability and convolution hypotheses above, the remaining test is the energy of $`H*\kappa`$.
2. **Before convolution.** For measurable $\kappa\in L^1$, [`W.coloredRule a hk hκ`](LevyIntegration/Color/Rule.lean) assigns the simple field $S$ the value $`J(aS)+W(S*\kappa)`$. Set $a=0$ for pure Gaussian coloring. The [exact criterion](LevyIntegration/Color/Tails.lean) is jump admissibility of $aH$ together with boundedness in probability of the family

```math
\left\{ E_{S*\kappa} : S\text{ simple predictable},\ |S|\le |H| \right\}.
```

For $\kappa\ge0$, the latter condition is equivalent to almost sure finiteness of the [energy](LevyIntegration/Color/Signed.lean) of $`|H|*\kappa`$. For signed kernels the [completion theorem](LevyIntegration/Color/Identification.lean) identifies a predictable Gaussian integrand even when a classical convolution of $H$ is unavailable. When that convolution exists, the [identification](LevyIntegration/Color/Signed.lean) gives $`J(aH)+W(H*\kappa)`$ on the original domain.

[The signed-kernel example](checks/ColorCancellation.lean) takes $\kappa$ to be the difference of two translated indicators and $H=1$. The full convolution vanishes. A spatial restriction of $H$ has nonzero energy per unit time, and the family of simple test energies is unbounded in probability on the half-line. Thus the integral after convolution exists and is zero, while the original-field Daniell extension fails.

## Mixed basis

[`Isonormal.toMixedBasis`](LevyIntegration/Gaussian/MixedLaw.lean) couples a jump basis $J$ with deterministic drift and a Gaussian family $W$ on the same filtration. That constructor accepts independence for each finite family of deterministic sets. [`GaussianWhite.mixedBasis` and `Isonormal.mixedBasis`](LevyIntegration/Future/Basis.lean) derive it from the filtered noise hypotheses on the common filtration. The proof also gives the [conditional future law](LevyIntegration/Future/Mixed.lean). Lean proves that $M(A)=J(A)+\sigma W(A)$ is independently scattered, countably additive in probability on this domain, and has characteristic function

```math
\mathbb E e^{iuM(A)}
=\exp\!\left(\lambda(A)\left[\Psi_J(u)-\tfrac12\sigma^2u^2\right]\right).
```

[`MixedBasis.daniell_criterion`](LevyIntegration/Gaussian/MixedCriterion.lean) gives the exact domain for predictable fields. Approximation in the mixed mean and existence of an extension are both equivalent to

```math
\int\big(|B(H)|+\Phi_2(H)+|\sigma H|^2\big)\,d\lambda<\infty
\quad\text{almost surely}.
```

For $\sigma\ne0$ the value agrees almost surely with the jump integral plus $\sigma$ times the local Gaussian integral. For $\sigma=0$ [`mixed_zero_extension`](LevyIntegration/Gaussian/Mixed.lean) recovers the jump domain even when $E_H$ is infinite. To prove necessity, [the separation estimate](LevyIntegration/Gaussian/Separation.lean) discards cells hit by retained points at a fixed cutoff. The Gaussian energy on those cells [vanishes under refinement](LevyIntegration/Gaussian/CellRare.lean). Removing the cutoff then bounds the Gaussian energy by the mixed mean and recovers jump admissibility. This argument allows the integrand to depend on both noises.

The [pair construction](LevyIntegration/Pair/Integral.lean) permits distinct predictable integrands for the jump and Gaussian components. For $0\lt p\le q\le2$ and a finite $q$-moment rate of the marks, [`MixedBasis.maximal_with_drift`](LevyIntegration/Estimates/GeneralPower.lean) bounds the expected $p$-th power of the maximum in terms of the jump contribution, residual drift and Gaussian energy. These terms can be infinite. For centered jumps of finite variance there is also an exact $L^2$ [operator identity for mixed noise](LevyIntegration/Estimates/Operator.lean).

## Complete declaration index

Import [`LevyIntegration`](LevyIntegration.lean) for the whole library. Each topic links to the individual modules, declarations and source lines. The [index checker](scripts/check_index.py) counts explicitly written results, definitions, types and instances and lists private declarations separately. The axiom audit also checks generated projections, recursors and equation lemmas.

| Topic | Common imports after `LevyIntegration.` |
| --- | --- |
| [Jumps, drift, Daniell integration and deterministic laws](docs/index/foundations.md) | `DaniellCriterion`, `WindowMean`, `Law.Independence` |
| [Processes, stopping and marked integrands](docs/index/processes.md) | `Process`, `Marked` |
| [White and colored jump noise of finite variance](docs/index/variance.md) | `Variance` |
| [Poisson and Gaussian sources and their joint law](docs/index/sources.md) | `Source`, `Future` |
| [Gaussian white noise and convolution](docs/index/gaussian.md) | `Gaussian`, `Color` |
| [Mixed bases, separate integrands and maximal estimates](docs/index/mixed.md) | `Mixed`, `Pair`, `Estimates` |
| [Daniell means and calculus for simple rules](docs/index/rules.md) | `Rules`, `Regularity`, `DaniellCalculus` |
| [Covariation, Itô formulas and characteristics](docs/index/ito.md) | `Quadratic`, `Ito`, `Calculus`, `Characteristics` |
| [Doléans–Dade exponentials and uniqueness](docs/index/exponential.md) | `DoleansDade`, `StochasticExponential` |
| [Predictable coefficients and inhomogeneous Lévy bases](docs/index/kernels.md) | `Kernel`, `Inhomogeneous`, `Randomization` |
| [Spatial measures, intrinsic Daniell means and calculus](docs/index/spatial.md) | `Spatial`, `SpatialDaniell`, `SpatialCalculus` |
| [Stochastic Fubini](docs/index/fubini.md) | `Fubini`, `KernelFubini` |

## References and credits

The labels above point to the specific results compared with Lean. Where a preprint is linked, equation and theorem numbers refer to that version. The DOIs identify the published works. A citation beside a module identifies the relevant mathematical statement or construction. Auxiliary estimates and implementation lemmas are listed separately in the index without attributing them to a paper.

### Random measures and the Daniell integral

<a name="ref-ck"></a>

**CK** · **Chong and Klüppelberg** (2015). [*Integrability conditions for space–time stochastic integrals: Theory and applications*](https://doi.org/10.3150/14-BEJ640). *Bernoulli* **21**(4), 2190–2216. [arXiv:1303.2468v5](https://arxiv.org/pdf/1303.2468v5). See §2, Definition 2.1, (2.1)–(2.8) and Theorem 2.3 for the integration spaces. Theorems 3.2 and 3.5 describe decomposition and transformed characteristics. Theorem 4.1, Lemma 4.2 and Remark 4.4 give the criterion, the scaling estimate and the Lévy-basis comparison.

<a name="ref-bi"></a>

**Bi** · **Klaus Bichteler** (2002). [*Stochastic Integration with Jumps*](https://doi.org/10.1017/CBO9780511549878). Cambridge University Press, Encyclopedia of Mathematics and its Applications **89**. Background for the Daniell construction. [CK](#ref-ck), Theorem 2.3 cites Theorems 3.4.10 and 3.2.24 of this book.

<a name="ref-bij"></a>

**BiJ** · **Klaus Bichteler and Jean Jacod** (1983). [*Random measures and stochastic integration*](https://doi.org/10.1007/BFb0044678). In *Theory and Application of Random Fields*, Lecture Notes in Control and Information Sciences **49**, 1–18. Background for the random-measure framework recalled in [CK](#ref-ck), §2.

<a name="ref-rr"></a>

**RR** · **B. S. Rajput and Jan Rosiński** (1989). [*Spectral representations of infinitely divisible processes*](https://doi.org/10.1007/BF00339998). *Probability Theory and Related Fields* **82**, 451–487. See §I on independent scattering and §II, (2.1), Propositions 2.5–2.6 and Theorem 2.7, especially (iv), on characteristics for deterministic integrands.

### Poisson integration, moments and stopping

<a name="ref-e"></a>

**E** · **Andreas Eberle** (2019). [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf). University of Bonn lecture notes, 1 November 2019. See §§2.1–2.2, Definition 2.1, Theorem 2.4, (2.9), Lemma 2.9, (2.14) and Theorems 2.10–2.11. Space and jump size together form the mark here. The sign convention for the exponent in (2.28)–(2.29) is $\exp(-t\psi)$, so $\Psi=-\psi$ in the scalar pure-jump case.

<a name="ref-cdh"></a>

**CDH** · The first author of [CK](#ref-ck) with **Robert C. Dalang** and **Thomas Humeau** (2019). [Appendix A, *Integration with respect to random measures*](https://arxiv.org/pdf/1711.07532v2#page=32). *Stochastics and Partial Differential Equations: Analysis and Computations* **7**, 123–168. [Published article](https://doi.org/10.1007/s40072-018-0124-y). See (A.1) for the mean and Lemma A.2(2)–(3) for the compensated and raw bounds in the ranges specified above.

<a name="ref-mr"></a>

**MR** · **Carlo Marinelli and Michael Röckner** (2014). [*On maximal inequalities for purely discontinuous martingales in infinite dimensions*](https://doi.org/10.1007/978-3-319-11970-0_10). *Séminaire de Probabilités XLVI*, 293–315. [arXiv:1308.2648v1](https://arxiv.org/pdf/1308.2648v1#page=4), Theorem 3.2. Section 6 discusses the role of A. A. Novikov’s [*On Discontinuous Martingales*](https://doi.org/10.1137/1120002) in the history of the upper bound.

<a name="ref-bn"></a>

**BN** · **Raluca M. Balan and Cheikh B. Ndongo** (2015). [*Itô formula for integral processes related to space-time Lévy white noise*](https://arxiv.org/pdf/1505.04685v1#page=6). See §2, Lemma 2.1 and Theorems 2.2–2.3 for càdlàg approximation on finite intervals. [Published article](https://doi.org/10.4236/am.2015.610156), *Applied Mathematics* **6**, 1755–1768.

<a name="ref-j"></a>

**J** · **Juan J. Jiménez** (2024). [*Stochastic wave equation with heavy-tailed noise: Uniqueness of solutions and past light-cone property*](https://doi.org/10.1016/j.spa.2024.104479). *Stochastic Processes and their Applications* **178**, 104479. [arXiv:2310.05907v2](https://arxiv.org/pdf/2310.05907v2#page=26), Appendix A, Lemma A.5, (84), for the integral before a stopping time.

<a name="ref-zbh"></a>

**ZBH** · **Jiahui Zhu, Zdzisław Brzeźniak and Erika Hausenblas** (2017). [§2, *Stochastic integral*](https://arxiv.org/pdf/1005.1600v4#page=6). *Annales de l’Institut Henri Poincaré, Probabilités et Statistiques* **53**(2), 937–956. [Published article](https://doi.org/10.1214/16-AIHP743). See arXiv:1005.1600v4, Remark 2.8 and (2.7), (2.11), for stopping in the compensated Poisson case.

### Semimartingale calculus

<a name="ref-js"></a>

**JS** · **Jean Jacod and Albert N. Shiryaev** (2003). [*Limit Theorems for Stochastic Processes*](https://link.springer.com/book/10.1007/978-3-662-05265-5), second edition, Springer. Chapter I provides the background for the multivariate change-of-variables formula and semimartingale characteristics. The [calculus guide](docs/calculus.md) gives the hypotheses used here.

<a name="ref-dd"></a>

**DD** · **Catherine Doléans-Dade** (1970). [*Quelques applications de la formule de changement de variables pour les semimartingales*](https://link.springer.com/article/10.1007/BF00534595), pp. 181–194. Background for the stochastic exponential and its integral equation.

### White and colored noise

<a name="ref-b"></a>

**B** · **Raluca M. Balan** (2015). [*Integration with respect to Lévy colored noise, with applications to SPDEs*](https://doi.org/10.1080/17442508.2014.956103). *Stochastics* **87**(3), 363–381. [arXiv:1307.8426v1](https://arxiv.org/pdf/1307.8426v1), §2, (4)–(8), Lemma 2.4(b) and Corollary 2.6 for white integration, and Remarks 3.4–3.5 for the convolution construction.

<a name="ref-bj"></a>

**BJ** · **Raluca M. Balan and Juan J. Jiménez** (2026). [*Moment estimates for solutions of SPDEs with Lévy colored noise*](https://doi.org/10.1007/s40072-026-00412-4). *Stochastics and Partial Differential Equations: Analysis and Computations* **14**, 1910–1969. [arXiv:2504.21648v2](https://arxiv.org/pdf/2504.21648v2), (2)–(3), (15)–(16), (19)–(20), (28), (32), (35)–(38), Lemma 3.1 and Appendix A, Lemma A.2. The comparison concerns real-valued second moments and the integral representations. Higher-moment estimates from the paper are outside this formalization.

<a name="ref-w"></a>

**W** · **John B. Walsh** (1986). [*An introduction to stochastic partial differential equations*](https://doi.org/10.1007/BFb0074920). In *École d’Été de Probabilités de Saint-Flour XIV – 1984*, Lecture Notes in Mathematics **1180**, 265–439. See §2, Theorem 2.5, (2.10), (2.12) and the argument at (2.14) on covariation and second moments.

<a name="ref-g"></a>

**G** · **Loukas Grafakos** (2014). [*Classical Fourier Analysis*](https://doi.org/10.1007/978-1-4939-1194-3), 3rd ed., Graduate Texts in Mathematics **249**, Springer. Theorem 1.2.12, (1.2.14), p. 22, gives William Henry Young’s convolution inequality. The library uses its two $L^1$ to $L^2$ cases.

### Citing the formalization

**Juan J. Jiménez.** *Lévy integration in Lean*, v1.1.0. Lean 4 software, Zenodo, 2026. [10.5281/zenodo.25817230](https://doi.org/10.5281/zenodo.25817230). [Verified source revision `a456ebd`](https://github.com/JuanJimenez961/levy-integration-lean/tree/a456ebd6185c6af815bab5330da5945aa80fa14c).

For **v1.0.0**, use the Zenodo DOI [10.5281/zenodo.25430055](https://doi.org/10.5281/zenodo.25430055). Include the release or commit you used, as requested in [CITATION.cff](CITATION.cff). Please cite the underlying mathematical sources above for the results you use.

### Acknowledgments

Juan J. Jiménez guided the mathematical formalization, with assistance from Astra 6.3. OpenAI Codex assisted with the subsequent formalization, verification scripts and documentation.

I acknowledge the use of [stablePAM-lean v1.0.1](https://github.com/JuanJimenez961/stablePAM-lean/releases/tag/v1.0.1) by Juan J. Jiménez and Barkat Mian, archived on Zenodo under DOI [10.5281/zenodo.25112976](https://doi.org/10.5281/zenodo.25112976). The [companion paper](https://arxiv.org/abs/2612.19663) has DOI [10.48550/arXiv.2612.19663](https://doi.org/10.48550/arXiv.2612.19663).

I used Le Chen’s [lean-pkg](https://github.com/lean-pkg/lean-pkg) to validate the build and axiom receipt described [above](#audit-with-lean-pkg). The Zenodo DOI for all versions is [10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098).

The formalization builds on [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4). Credit for the proof assistant, the mathematical foundations used here and the supporting tactics goes to their contributors.

### Missing references or credits

If you believe your work should be cited for a result formalized here, please email me at [jjuanjose719@gmail.com](mailto:jjuanjose719@gmail.com) with the result and the relevant reference. I’ll be happy to review it and update the list as appropriate.
