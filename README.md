# Lévy integration in Lean

**Juan J. Jiménez**

[![DOI 10.5281/zenodo.25430055 (v1.0.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.25430055.svg)](https://doi.org/10.5281/zenodo.25430055)

This Lean 4 library constructs the integral of a real predictable field against a homogeneous pure-jump Lévy basis with deterministic drift. Its main theorem, [`Noise.daniell_criterion`](LevyIntegration/DaniellCriterion.lean#L23), gives **necessary and sufficient conditions** for integrability. The Daniell extension, a limit of jump cutoffs and the localized Lévy–Itô decomposition give the same random variable almost surely.

## Disclosure

This project formalizes well-established results from the mathematical literature on stochastic integration with respect to Lévy bases. It makes no claim of introducing new mathematical results or extending the existing theory.

The primary goal of this formalization is to provide a unified, rigorous, and internally consistent treatment of the theory, with explicit mathematical assumptions and machine-checked proofs in Lean 4. It also aims to provide a reusable foundation for the formal verification of results in stochastic calculus and the theory of stochastic partial differential equations (SPDEs).

### Lean 4 Kernel Verification and Blind Multi-Persona Adversarial Review

**Project audit attestation for [v1.0.0](https://github.com/JuanJimenez961/levy-integration-lean/tree/c5bb211fa5742e239eef8abebff72242c91ed643) · 20 December 2026**

1. **Formal correctness.** The library passed a clean build with Lean 4.36.0. The [axiom audit](Audit.lean) checked all 1,253 declarations. Lean’s kernel provides the strongest guarantee in this audit. It verifies that the proofs establish their formal statements under the stated hypotheses. See [Build and check](#build-and-check) to reproduce the checks.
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

[Build and check](#build-and-check) · [Integrability](#integrability-criterion) · [Laws](#linearity-and-deterministic-laws) · [Moments](#moment-estimates) · [Stopping](#integral-processes-and-stopping) · [White noise](#centered-white-noise) · [Colored noise](#spatially-colored-noise) · [Complete index](#complete-declaration-index) · [References and credits](#references-and-credits)

## Build and check

The [toolchain](lean-toolchain) and [Mathlib dependency](lakefile.toml) are pinned to version 4.36.0. From a fresh checkout with Elan installed, run

```sh
lake exe cache get
sh scripts/verify.sh
```

[The verification script](scripts/verify.sh) builds `LevyIntegration` and runs [Audit.lean](Audit.lean). The audit checks the transitive axiom dependencies of every declaration defined in the library, including private proofs and generated helpers. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [GitHub workflow](.github/workflows/lean.yml) runs the same script.

**What verification establishes.** Lean checks the proofs under the hypotheses in the source. The comparison with the papers below is a mathematical reading of those statements. The model assumes the existence and conditional law of the driving Poisson random measure. Constructing that probability space and verifying the cited papers in full are outside the scope of the library.

### Audit with lean-pkg

We used [lean-pkg 0.33.0](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae) to validate the **build and axiom receipt** for this library. The [receipt and verification log](.lean-receipts/) bind a clean build, a scan for unfinished proofs and the axiom audit to a specific commit, Lean toolchain and Mathlib revision. The scan found no proof placeholders. All 1,253 audited declarations use only the permitted axioms listed above.

To validate the original receipt from a Git clone, run the following command with lean-pkg installed. It identifies the audited commit and the release containing its receipt, so later README edits do not change which code is checked.

```sh
lean-pkg receipt check --repo . --name levy-integration-lean \
  --commit 882920b77185e13e1202fd6cc0df665f3ef66c70 \
  --at c5bb211fa5742e239eef8abebff72242c91ed643 --evidence-only
```

The original release check covered all 473 public theorems and their dependencies. The receipt records the build and axiom audit. The subsequent AI review is documented in the [project audit attestation](#lean-4-kernel-verification-and-blind-multi-persona-adversarial-review). Replay checks the proofs against their exported statements. The [lean-pkg comparator](https://github.com/lean-pkg/lean-pkg/blob/c160a4b878288bfeaa75a2e786ca8f5febc2edae/docs/comparator.md) also compares those statements with an independently specified challenge. This audit has no comparator receipt.

### Using the criterion

```lean
import LevyIntegration

open LevyIntegration MeasureTheory

example {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : LevyIntegration.Field d Ω} (hH : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔ ξ.admissible H :=
  Noise.daniell_integrable_iff hH
```

## Noise and conventions

[`Noise`](LevyIntegration/Noise.lean#L38) specifies a probability space, a complete right-continuous filtration, a drift $b\in\mathbb R$, a Lévy measure $\nu$ and an adapted random measure $N$. Write $\lambda(ds,dy)=ds\,dy$ on $(0,\infty)\times\mathbb R^d$ and $\mu=\lambda\otimes\nu$. Lean calls these measures [`base`](LevyIntegration/Noise.lean#L28) and [`Noise.intensity`](LevyIntegration/Noise.lean#L67). We have

$$
\nu(\{0\})=0,\qquad \int(1\wedge |z|^2)\,\nu(dz)<\infty.
$$

The law need not be symmetric. Given the past at time $s$, counts on disjoint future sets of finite intensity have the joint law of independent Poisson variables with parameters given by $\mu$. If the filtration contains information beyond the history of $N$, the same future-law assumption is required for that filtration.

The value of a field is written `H ((s,y),ω)`. [`Noise.Predictable`](LevyIntegration/Noise.lean#L77) requires joint measurability and, on nonnegative times, measurability for the predictable σ-algebra times the spatial Borel σ-algebra. Compare [BJ](#ref-bj), Lemma A.2, for the product formulation. Lean takes this formulation as part of the definition.

## Integrability criterion

Use $\chi(r)=r\mathbf{1}_{\{|r|\le 1\}}$. For a constant multiplier $h$, define

$$
B(h)=bh+\int\big(\chi(hz)-h\chi(z)\big)\,\nu(dz),
\qquad
\Phi_2(h)=\int(1\wedge |hz|^2)\,\nu(dz).
$$

For predictable $H$, [`Noise.daniell_integrable_iff`](LevyIntegration/Necessity.lean#L128) identifies Daniell integrability with [`Noise.admissible`](LevyIntegration/Integral.lean#L29). Equivalently, **both** of the following integrals must be finite almost surely.

$$
\int |B(H)|\,d\lambda <\infty,
\qquad
\int \Phi_2(H)\,d\lambda <\infty.
$$

These are [CK](#ref-ck), Theorem 4.1, (4.1) and (4.3), with positive time, homogeneous characteristics and zero continuous covariance. The continuous term (4.2) vanishes. The theorem identifies $L^{1,0}(M)$ and $L^0(M)$ in the orthogonal case. Lean works directly with the $L^{1,0}$ Daniell construction. It does not implement the general enlargement in (2.6)–(2.8), the Gaussian component or the general random-characteristics theorem. The formulas for $B$ and the transformed jumps correspond to Theorem 3.5, (3.5) and (3.7).

### The Daniell mean

A simple field is predictable, has finite range and vanishes outside a deterministic set of finite $\lambda$-measure. Its integral $I(S)$ is the sum of its nonzero values multiplied by the basis values of the corresponding level sets. See [`Noise.basis_sum`](LevyIntegration/Basis.lean#L53) and [CK](#ref-ck), §2, (2.1)–(2.2).

The construction follows the approach of [Bi](#ref-bi) and [BiJ](#ref-bij) as presented in [CK](#ref-ck), §2. For predictable $H$, the mean is

$$
D(H)=\sup_{\substack{S\ \mathrm{simple}\\ |S|\le |H|}}\mathbb E[1\wedge |I(S)|].
$$

[`Noise.outerMean`](LevyIntegration/Extension.lean#L29) first takes the simple-test supremum under a nonnegative majorant, then the infimum over majorants of $|H|$ obtained as pointwise suprema of simple fields. [`Noise.abs_fromBelow`](LevyIntegration/Majorants.lean#L31) and [`Noise.outerMean_eq`](LevyIntegration/Extension.lean#L39) show that this gives exactly $D(H)$ for predictable $H$. Integrability means that simple $S_n$ exist with $D(H-S_n)\to0$. The definition makes no prior assumption that either characteristic integral is finite.

### Three constructions

1. **Daniell extension.** In [`Noise.Extension`](LevyIntegration/Extension.lean#L34), the finite sums $I(S_n)$ converge in probability to $I$ and the outer means of the errors tend to zero. This is [CK](#ref-ck), (2.3), with $p=0$.
2. **Jump cutoffs.** In [`Noise.IsIntegral`](LevyIntegration/Integral.lean#L46), the characteristic conditions hold and, with $R_j(r)=r\mathbf{1}_{\{|r|>1/(j+1)\}}$, the following quantities converge to $I$ in probability.

   $$
   \int B(H)\,d\lambda+\int R_j(Hz)\,dN-\int\chi(R_j(Hz))\,d\mu.
   $$

3. **Localized Lévy–Itô decomposition.** In [`Noise.Canonical`](LevyIntegration/Canonical.lean#L37), the drift, the raw sum of jumps with $|Hz|>1$ and the compensated small jumps give $I$. Stopping at successive levels of the integrated characteristic permits the small-jump construction in $L^2$. Compare the decomposition in [CK](#ref-ck), Theorem 3.2.

[`Noise.integral_exists_measurable`](LevyIntegration/Canonical.lean#L50) gives a measurable representative. [`Noise.extension_iff_integral`](LevyIntegration/Necessity.lean#L134) and [`Noise.extension_iff_canonical`](LevyIntegration/Necessity.lean#L139) prove equivalence for predictable fields. The predictability hypothesis in [`Noise.Extension.unique`](LevyIntegration/Extension.lean#L64) matters. Its almost sure uniqueness conclusion applies to predictable fields, with no such claim for arbitrary nonmeasurable inputs. By [`Noise.Extension.tendsto`](LevyIntegration/DaniellCriterion.lean#L41), **every** simple approximation converging in the mean yields the same limit in probability.

[`Noise.windowMean_eq`](LevyIntegration/WindowMean.lean#L94), [`Noise.windowOuterMean_eq`](LevyIntegration/WindowMean.lean#L159), [`Noise.window_integrable_iff`](LevyIntegration/WindowMean.lean#L252) and [`Noise.window_extension_iff`](LevyIntegration/WindowMean.lean#L235) allow a fixed increasing exhaustion by deterministic measurable windows of finite volume. Each simple test or approximant can then be supported in one of these windows. This explains the link with the exhausting sets of [CK](#ref-ck), Definition 2.1.

### Proof of the two directions

**Sufficiency.** For $|c|\le1$, [`Noise.characteristic_scale_le`](LevyIntegration/CharacteristicDCT.lean#L60) gives $|B(ch)|+\Phi_2(ch)\le 2(|B(h)|+\Phi_2(h))$. Compare [CK](#ref-ck), Lemma 4.2. The estimate [`Noise.probability_le_capped_characteristic`](LevyIntegration/Continuity.lean#L208) bounds the tail probability of an integral using the expectation of the integrated characteristic capped at one. Dominated convergence and simple approximation then give the extension.

**Necessity.** The library uses finite partitions, control of collisions and averaging over signs to prove [`Noise.sample_mean`](LevyIntegration/JumpMean.lean#L104),

$$
\mathbb E\!\left[1\wedge\int(1\wedge |Hz|^2)\,dN\right]\le 400 D(H).
$$

Applying this bound to the approximation errors gives almost sure finiteness of the observed sum of capped squares. [`Noise.intensity_finite_of_sample`](LevyIntegration/ReverseCompensation.lean#L277) passes to its compensator by a stopped second moment argument. To recover absolute drift integrability, [`Noise.bad_drift_le_mean`](LevyIntegration/DriftNecessity.lean#L266) tests the sign of the transformed drift outside finite windows. The proof and the constant 400 belong to this implementation. The comparison to [CK](#ref-ck) concerns the two-sided criterion.

## Linearity and deterministic laws

[`Noise.integralLinear`](LevyIntegration/Algebra/Linear.lean#L117) maps predictable admissible fields linearly to almost sure equivalence classes of random variables. [`Noise.integralLinear_congr`](LevyIntegration/Algebra/Linear.lean#L133) respects equality almost everywhere for $\lambda\otimes P$. For disjoint predictable regions, [`Noise.integralOn_iUnion`](LevyIntegration/Algebra/Integral.lean#L159) gives convergence of the partial sums **in probability** when the restriction to the union is admissible. Compare [CK](#ref-ck), Definition 2.1(1)(b) and (2.5).

[`Noise.dominated_mean_limit`](LevyIntegration/WindowMean.lean#L206) controls pointwise vanishing errors under an admissible predictable envelope. [`Noise.IsIntegral.tendsto_of_dominated`](LevyIntegration/Algebra/Integral.lean#L82) gives convergence of integrals when the pointwise errors are dominated in this way. These are forms of the dominated convergence assertion of [CK](#ref-ck), Theorem 2.3. The library defines integrability by simple approximation. It does not export the scaling characterization (2.4) as a theorem.

For deterministic measurable admissible $f$, [`Noise.IsIntegral.phase_deterministic`](LevyIntegration/Law/Deterministic.lean#L89) gives

$$
\mathbb E e^{iu I(f)}
=\exp\!\left(iu\int B(f)\,d\lambda+
 \int\big(e^{iufz}-1-iu\chi(fz)\big)\,d\mu\right).
$$

For a deterministic measurable set $A$ of finite volume, [`Noise.BasisValue.charFun`](LevyIntegration/Law/Exponent.lean#L58) specializes this to $\exp(\lambda(A)\Psi(u))$, where

$$
\Psi(u)=iub+\int\big(e^{iuz}-1-iu\chi(z)\big)\,\nu(dz).
$$

[`Noise.IsIntegral.iIndepFun`](LevyIntegration/Law/Independence.lean#L99) and [`Noise.BasisValue.iIndepFun`](LevyIntegration/Law/Independence.lean#L109) prove joint independence for deterministic functions with pairwise disjoint supports and for disjoint finite-volume sets. Disjointness alone gives no such conclusion for random predictable integrands.

Compare [RR](#ref-rr), Proposition 2.5, Proposition 2.6 and Theorem 2.7(iv), and [CK](#ref-ck), Remark 4.4. [RR](#ref-rr) uses $\tau(z)=z/(1\vee|z|)$. To compare the same law, use $b_\tau=b_\chi+\int(\tau-\chi)\,d\nu$. The library derives these formulas from the stipulated Poisson model. The full classification of infinitely divisible laws is outside its scope.

## Moment estimates

Write $\widetilde N=N-\mu$ for compensated integration. [`Noise.compensation`](LevyIntegration/Compensation.lean#L164) proves $\mathbb E\int U\,dN=\mathbb E\int U\,d\mu$ for nonnegative predictable marked $U$. For finite-intensity future sets $B,C$ and a past event $A$, [`Noise.setIntegral_centeredCount_mul`](LevyIntegration/PoissonCovariance.lean#L214) gives $\mathbb E[\mathbf1_A\widetilde N(B)\widetilde N(C)]=P(A)\mu(B\cap C)$. Compare [E](#ref-e), §2.2, (2.9), Lemma 2.9 and (2.14).

For real predictable marked $R$, assume $Q_p(R)=\mathbb E\int |R|^p\,d\mu<\infty$ in the following statements.

| Range | Result | Proof and comparison |
| --- | --- | --- |
| $0<p\le1$ | The raw sum is absolutely convergent almost surely and its $p$-th absolute moment is at most $Q_p(R)$. | [`Noise.poisson_integrable_ae`](LevyIntegration/SmallPower.lean#L99), [`Noise.poisson_moment_le`](LevyIntegration/SmallPower.lean#L87) · [CDH](#ref-cdh), Lemma A.2(3) |
| $1\le p\le2$ | The centered cutoffs converge in probability to a variable with $p$-th absolute moment at most $C_p Q_p(R)$. | [`Noise.compensated_power`](LevyIntegration/PowerIntegral.lean#L91) · [MR](#ref-mr), Theorem 3.2 with $\alpha=p$, scalar terminal bound. Compare [CDH](#ref-cdh), (A.3), for $1<p\le2$. |
| $p=2$ | The mean-square compensated limit has mean zero and second moment exactly $Q_2(R)$. | [`Noise.CompensatedL2.mean_zero`](LevyIntegration/Variance/Mean.lean#L77), [`Noise.CompensatedL2.energy_eq`](LevyIntegration/Variance/Exact.lean#L180) · [E](#ref-e), Theorem 2.11 |

[`Noise.isometry`](LevyIntegration/Isometry.lean#L148) is the earlier **upper bound** for inputs of finite expected absolute integral. The exact equality above is proved separately. The power estimates concern scalar terminal values. The full maximal inequality in [MR](#ref-mr) is stronger.

### Agreement on a measurable event

[`Noise.local_moment`](LevyIntegration/LocalMoment.lean#L79) combines the two moment regimes. Let $0<p\le2$, let $H$ be predictable with integral $I$, and let $R$ be real predictable with $Q_p(R)<\infty$. Suppose that almost surely on a measurable event $E$, the equality $R=Hz$ holds $N_\omega$-almost everywhere and $\mu\{R\ne Hz\}<\infty$. Then

$$
D_p=\int B(H)\,d\lambda+
\int\big(\mathbf1_{\{p\ge1\}}R-\chi(Hz)\big)\,d\mu,
\qquad
\mathbb E[\mathbf1_E|I-D_p|^p]\le C_p Q_p(R).
$$

The second integral in $D_p$ keeps the difference together. Its two terms need not be integrable separately. Only the left side is restricted to $E$. Centering starts at $p=1$. The event restriction and the correction are proved in [`Noise.retained_identity`](LevyIntegration/LocalMoment.lean#L20) and [`Noise.retained_limit`](LevyIntegration/LocalMoment.lean#L54) as part of this construction.

## Integral processes and stopping

A predictable $H$ is [`Noise.LocallyAdmissible`](LevyIntegration/Process/Stopping.lean#L39) if the criterion holds on every deterministic interval $(0,t]$ over all space. This requires no moment bound at infinity. Write $I_t(H)=I(\mathbf1_{(0,t]}H)$.

[`Noise.LocallyAdmissible.cutoff_ucp`](LevyIntegration/Process/Ucp.lean#L32) proves that the cutoff processes are uniformly Cauchy in probability on bounded intervals. [`Noise.LocallyAdmissible.exists_cadlag_limit`](LevyIntegration/Process/Cadlag.lean#L45) obtains one deterministic subsequence converging almost surely locally uniformly to an adapted càdlàg process. Compare the finite-horizon approximation arguments of [BN](#ref-bn), Lemma 2.1 and Theorems 2.2–2.3. The cutoffs and moment assumptions there differ.

For a stopping time $\tau$ that may equal infinity, the library proves

$$
I_{t\wedge\tau}(H)=I_t(\mathbf1_{(0,\tau]}H).
$$

- At fixed $t$, [`Noise.IsIntegralProcess.before_stop`](LevyIntegration/Process/Interval.lean#L84) gives equality with the original integral on $\{t\le\tau\}$. Compare [J](#ref-j), Lemma A.5, (84), which uses a sequence of localizing stopping times.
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

## Centered white noise

[`Noise.White`](LevyIntegration/Variance/Energy.lean#L29) adds the two hypotheses

$$
m_2=\int z^2\,\nu(dz)<\infty,\qquad b=-\int_{|z|>1}z\,\nu(dz).
$$

This choice of drift centers the large jumps without requiring a finite absolute first moment near zero. Compare [BJ](#ref-bj), (2)–(3). For predictable $H,G$ with finite expected space-time square integrals, [`Noise.White.integral_iff`](LevyIntegration/Variance/White.lean#L65) and [`Noise.White.extension_iff`](LevyIntegration/Variance/White.lean#L80) identify the general and Daniell integrals with

$$
L(H)=\int H(s,y)z\,\widetilde N(ds,dy,dz).
$$

[`Noise.White.mean_zero`](LevyIntegration/Variance/Martingale.lean#L31) and [`Noise.White.covariance`](LevyIntegration/Variance/Covariance.lean#L84) give

$$
\mathbb E L(H)=0,\qquad
\mathbb E[L(H)L(G)]=m_2\,\mathbb E\int HG\,d\lambda.
$$

For finite-volume sets the covariance is $m_2\lambda(A\cap B)$. For a spatial test at two times the time factor is $t\wedge s$. See [`Noise.White.basis_covariance`](LevyIntegration/Variance/Test.lean#L164) and [`Noise.White.test_covariance`](LevyIntegration/Variance/Test.lean#L126). Compare [B](#ref-b), §2, (4)–(8) and Lemma 2.4(b), and [BJ](#ref-bj), (15)–(16) for deterministic inputs and (19)–(20) for predictable inputs.

[`Noise.White.integralL2`](LevyIntegration/Variance/Operator.lean#L90) is a continuous linear map on square-integrable classes admitting a predictable representative. [`Noise.White.norm_integralL2`](LevyIntegration/Variance/Operator.lean#L98) gives $\|L(H)\|_2=\sqrt{m_2}\|H\|_2$, including $m_2=0$.

With finite expected energy on every bounded time interval, [`Noise.White.cadlag_martingale`](LevyIntegration/Variance/Process.lean#L24) gives a càdlàg square-integrable martingale $M_t=L_t(H)$. The process

$$
A_t=m_2\int_0^t\int_{\mathbb R^d}H(s,y)^2\,dy\,ds
$$

is predictable, starts at zero and has almost surely continuous nondecreasing paths. The process $M_t^2-A_t$ is a martingale. See [`Noise.Predictable.varianceProcess_predictable`](LevyIntegration/Variance/Bracket.lean#L146), [`Noise.varianceProcess_paths`](LevyIntegration/Variance/Bracket.lean#L56) and [`Noise.White.square_martingale`](LevyIntegration/Variance/Martingale.lean#L237). Compare [B](#ref-b), Corollary 2.6, and the diagonal case of [W](#ref-w), Theorem 2.5, (2.10) and (2.12). The library proves these properties directly without an abstract uniqueness theorem for predictable brackets.

## Spatially colored noise

For a real measurable kernel $\kappa$, the spatial transform and integral are

$$
(T_\kappa H)(s,y,\omega)=\int_{\mathbb R^d} H(s,x,\omega)\kappa(y-x)\,dx,
\qquad X(H)=L(T_\kappa H).
$$

[`Noise.ColorDomain`](LevyIntegration/Variance/Colored/Basic.lean#L28) requires predictability of $H$, absolute convergence of the spatial integral almost everywhere and finite expected energy of $T_\kappa H$. The transform preserves predictability and commutes with time restriction and stopping.

**Relation to the papers.** The convolution convention is that of [B](#ref-b), Remarks 3.4–3.5, and [BJ](#ref-bj), §3, (35) and (38). In [BJ](#ref-bj), Lemma 3.1 establishes (38) for inputs in $\mathcal P_+$ from a separate construction. Here [`Noise.ColoredIntegral`](LevyIntegration/Variance/Colored/Basic.lean#L38) **defines** $X(H)$ by the transformed white integral. [`Noise.White.colored_iff_daniell`](LevyIntegration/Variance/Colored/Basic.lean#L54) and [`Noise.White.colored_iff_compensated`](LevyIntegration/Variance/Colored/Basic.lean#L49) prove the two representations on this physical-space domain. The inclusion from $\mathcal P_+$, identification with a separately constructed Walsh integral and the Fourier theory for distribution-valued inputs are outside these results.

**Covariance.** [`Noise.ColoredIntegral.isometry`](LevyIntegration/Variance/Colored/Basic.lean#L70) and [`Noise.ColoredIntegral.covariance`](LevyIntegration/Variance/Colored/Basic.lean#L75) give the white-noise identities with $H,G$ replaced by their transforms. For deterministic spatial tests, [`Noise.ColorValue.covariance`](LevyIntegration/Variance/Colored/Test.lean#L77) gives

$$
\mathbb E[X_t(\varphi)X_s(\psi)]
= m_2(t\wedge s)\int(\varphi*\kappa)(y)(\psi*\kappa)(y)\,dy.
$$

Under [`ColorFubini`](LevyIntegration/Variance/Colored/Kernel.lean#L55), [`Noise.ColorValue.kernel_covariance`](LevyIntegration/Variance/Colored/Kernel.lean#L120) rewrites the spatial pairing as

$$
\iint\varphi(x)\psi(y)f(x-y)\,dx\,dy,\qquad
f(h)=\int\kappa(z)\kappa(z+h)\,dz.
$$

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

## Complete declaration index

The 116 modules contain **473 public theorems**, **232 private theorems and lemmas**, 152 named definitions, structures and abbreviations, and three instances. Each entry below links to the declaration in its source file. The names omit the leading `LevyIntegration.` namespace. Private entries identify proof steps within their files. Lean-generated projections, equation lemmas and other generated declarations are included in the axiom audit and excluded from these source counts.

### Imports

| Import | Scope |
| --- | --- |
| [`LevyIntegration`](LevyIntegration.lean) | Entire library |
| [`LevyIntegration.DaniellCriterion`](LevyIntegration/DaniellCriterion.lean) | Daniell criterion and independence of approximation |
| [`LevyIntegration.WindowMean`](LevyIntegration/WindowMean.lean) | Mean and extension on finite windows |
| [`LevyIntegration.PowerIntegral`](LevyIntegration/PowerIntegral.lean) | Compensated power bounds |
| [`LevyIntegration.Algebra.Integral`](LevyIntegration/Algebra/Integral.lean) | Linearity and countable additivity in probability |
| [`LevyIntegration.Law.Independence`](LevyIntegration/Law/Independence.lean) | Characteristic functions and independent scattering |
| [`LevyIntegration.Process`](LevyIntegration/Process.lean) | General integral processes and stopping |
| [`LevyIntegration.Variance.White`](LevyIntegration/Variance/White.lean) | Centered white noise and compensated integration |
| [`LevyIntegration.Variance.Process`](LevyIntegration/Variance/Process.lean) | White martingales and their compensated squares |
| [`LevyIntegration.Variance.Colored`](LevyIntegration/Variance/Colored.lean) | Colored integrals, tests, completion and processes |
| [`LevyIntegration.Variance`](LevyIntegration/Variance.lean) | Both finite-variance constructions and operators |

Four files collect imports only — `LevyIntegration`, `Process`, `Variance` and `Variance.Colored`. Expand a topic to see the remaining 112 modules, grouped by mathematical purpose. The counts below include only explicitly stated theorems and lemmas.

<details>
<summary><strong>1. Noise, predictability and compensation</strong> · 11 modules · 45 public results · 16 private results</summary>

**[Moments](LevyIntegration/Moments.lean)** — Rescaling a capped moment of nonnegative order at a nonzero multiplier.

- **Results** · [`scaledMoment_eq`](LevyIntegration/Moments.lean#L29)
- **Definitions and types** · [`jumpMoment`](LevyIntegration/Moments.lean#L21) · [`scaledMoment`](LevyIntegration/Moments.lean#L25)

**[Noise](LevyIntegration/Noise.lean)** — Noise data, conditional count law, null sets and the first moment on a future set. [E](#ref-e)

- **Results** · [`Noise.count_law`](LevyIntegration/Noise.lean#L83) · [`Noise.zero_count`](LevyIntegration/Noise.lean#L93) · [`Noise.mean_count`](LevyIntegration/Noise.lean#L123)
- **Definitions and types** · [`Space`](LevyIntegration/Noise.lean#L23) · [`ST`](LevyIntegration/Noise.lean#L24) · [`Field`](LevyIntegration/Noise.lean#L25) · [`base`](LevyIntegration/Noise.lean#L28) · [`Noise`](LevyIntegration/Noise.lean#L38) · [`Noise.intensity`](LevyIntegration/Noise.lean#L67) · [`Noise.Predictable`](LevyIntegration/Noise.lean#L77)
- **Instances** · [`SigmaFinite (base d)`](LevyIntegration/Noise.lean#L31) · [`SigmaFinite Z.intensity`](LevyIntegration/Noise.lean#L69)
- **Private proofs** · [`Noise.poisson_mass`](LevyIntegration/Noise.lean#L102) · [`Noise.poisson_shift`](LevyIntegration/Noise.lean#L105) · [`Noise.poisson_mean`](LevyIntegration/Noise.lean#L116)

**[TimeWindow](LevyIntegration/TimeWindow.lean)** — Product measure on an open positive time window.

- **Results** · [`window_eq`](LevyIntegration/TimeWindow.lean#L22)
- **Definitions and types** · [`window`](LevyIntegration/TimeWindow.lean#L15)
- **Instances** · [`SigmaFinite (window d S)`](LevyIntegration/TimeWindow.lean#L18)

**[Predictable](LevyIntegration/Predictable.lean)** — Measurability of time for the predictable σ-algebra.

- **Results** · [`Noise.predictable_time`](LevyIntegration/Predictable.lean#L14)

**[NullTransfer](LevyIntegration/NullTransfer.lean)** — Predictable rectangles and transfer of almost-everywhere equality to the sampled points.

- **Results** · [`Noise.rectangles_inter`](LevyIntegration/NullTransfer.lean#L28) · [`Noise.rectangles_le`](LevyIntegration/NullTransfer.lean#L36) · [`Noise.time_measurable`](LevyIntegration/NullTransfer.lean#L42) · [`Noise.spatial_measurable`](LevyIntegration/NullTransfer.lean#L63) · [`Noise.on_window`](LevyIntegration/NullTransfer.lean#L86) · [`Noise.null_transfer`](LevyIntegration/NullTransfer.lean#L194)
- **Definitions and types** · [`Noise.rectangles`](LevyIntegration/NullTransfer.lean#L24) · [`Noise.countIn`](LevyIntegration/NullTransfer.lean#L81)
- **Private proofs** · [`Noise.predictable_measurable`](LevyIntegration/NullTransfer.lean#L77) · [`Noise.window_null`](LevyIntegration/NullTransfer.lean#L154)
- **Private definitions** · [`Noise.onPoints`](LevyIntegration/NullTransfer.lean#L74)

**[AdaptedCounts](LevyIntegration/AdaptedCounts.lean)** — Measurability of past counts, first for finite intensity and then by exhaustion.

- **Results** · [`Noise.adapted_countIn_finite`](LevyIntegration/AdaptedCounts.lean#L18) · [`Noise.adapted_countIn`](LevyIntegration/AdaptedCounts.lean#L83)

**[Compensation](LevyIntegration/Compensation.lean)** — The compensation identity for nonnegative predictable functions of time, position and mark. [E](#ref-e)

- **Results** · [`Noise.Predictable.marked`](LevyIntegration/Compensation.lean#L29) · [`Noise.MarkedPredictable.aemeasurable`](LevyIntegration/Compensation.lean#L151) · [`Noise.MarkedPredictable.measurable_intensity`](LevyIntegration/Compensation.lean#L157) · [`Noise.compensation`](LevyIntegration/Compensation.lean#L164)
- **Definitions and types** · [`Noise.MarkedPredictable`](LevyIntegration/Compensation.lean#L23)
- **Private proofs** · [`Noise.mark_measurable`](LevyIntegration/Compensation.lean#L36) · [`Noise.integral_window`](LevyIntegration/Compensation.lean#L47) · [`Noise.marked_window`](LevyIntegration/Compensation.lean#L89) · [`Noise.compensate`](LevyIntegration/Compensation.lean#L111)

**[LargeMarks](LevyIntegration/LargeMarks.lean)** — Integer counts, the minimum positive mass of a set and pathwise bounds on large marks.

- **Results** · [`Noise.ae_nat_count`](LevyIntegration/LargeMarks.lean#L26) · [`Noise.ae_window_null_of_lt_one`](LevyIntegration/LargeMarks.lean#L72) · [`Noise.ae_null_of_lt_one`](LevyIntegration/LargeMarks.lean#L94) · [`Noise.ae_eventually_no_large_marks`](LevyIntegration/LargeMarks.lean#L120)
- **Private proofs** · [`Noise.null_of_lt_one_on_basis`](LevyIntegration/LargeMarks.lean#L52)

**[PoissonCovariance](LevyIntegration/PoissonCovariance.lean)** — Centered counts and their second and mixed moments on past events. [E](#ref-e)

- **Results** · [`Noise.measurable_centeredCount`](LevyIntegration/PoissonCovariance.lean#L29) · [`Noise.adapted_centeredCount`](LevyIntegration/PoissonCovariance.lean#L33) · [`Noise.second_moment_count`](LevyIntegration/PoissonCovariance.lean#L50) · [`Noise.memLp_centeredCount`](LevyIntegration/PoissonCovariance.lean#L111) · [`Noise.integrable_centeredCount`](LevyIntegration/PoissonCovariance.lean#L117) · [`Noise.integrable_centeredCount_mul`](LevyIntegration/PoissonCovariance.lean#L123) · [`Noise.setIntegral_centeredCount`](LevyIntegration/PoissonCovariance.lean#L140) · [`Noise.setIntegral_centeredCount_sq`](LevyIntegration/PoissonCovariance.lean#L152) · [`Noise.centeredCount_union`](LevyIntegration/PoissonCovariance.lean#L180) · [`Noise.setIntegral_centeredCount_mul`](LevyIntegration/PoissonCovariance.lean#L214)
- **Definitions and types** · [`Noise.centeredCount`](LevyIntegration/PoissonCovariance.lean#L26)
- **Private proofs** · [`Noise.succ_mass`](LevyIntegration/PoissonCovariance.lean#L38) · [`Noise.count_finite`](LevyIntegration/PoissonCovariance.lean#L91) · [`Noise.memLp_count`](LevyIntegration/PoissonCovariance.lean#L98) · [`Noise.setIntegral_count`](LevyIntegration/PoissonCovariance.lean#L129) · [`Noise.count_identities`](LevyIntegration/PoissonCovariance.lean#L190) · [`Noise.polarize`](LevyIntegration/PoissonCovariance.lean#L200)

**[Scalar](LevyIntegration/Scalar.lean)** — Real marked predictability and the hypotheses for subtraction and event-local moment bounds.

- **Definitions and types** · [`Mark`](LevyIntegration/Scalar.lean#L21) · [`MarkField`](LevyIntegration/Scalar.lean#L22) · [`Noise.RealPredictable`](LevyIntegration/Scalar.lean#L24) · [`Noise.Linear`](LevyIntegration/Scalar.lean#L30) · [`Noise.correction`](LevyIntegration/Scalar.lean#L35) · [`Noise.localDrift`](LevyIntegration/Scalar.lean#L39) · [`Noise.Agrees`](LevyIntegration/Scalar.lean#L45) · [`Noise.LocalMoment`](LevyIntegration/Scalar.lean#L50)

**[RealMark](LevyIntegration/RealMark.lean)** — Predictable jump products, their cutoffs, measurability and pathwise integrability.

- **Results** · [`measurable_above`](LevyIntegration/RealMark.lean#L17) · [`eventually_above`](LevyIntegration/RealMark.lean#L21) · [`above_le`](LevyIntegration/RealMark.lean#L28) · [`Noise.RealPredictable.path`](LevyIntegration/RealMark.lean#L32) · [`Noise.RealPredictable.test_enn`](LevyIntegration/RealMark.lean#L35) · [`Noise.RealPredictable.realtest`](LevyIntegration/RealMark.lean#L40) · [`Noise.RealPredictable.difference`](LevyIntegration/RealMark.lean#L45) · [`Noise.Predictable.jump`](LevyIntegration/RealMark.lean#L52) · [`Noise.RealPredictable.truncate`](LevyIntegration/RealMark.lean#L61) · [`Noise.RealPredictable.sample_meas`](LevyIntegration/RealMark.lean#L64) · [`Noise.RealPredictable.integrable_sample`](LevyIntegration/RealMark.lean#L73) · [`Noise.RealPredictable.finite_path`](LevyIntegration/RealMark.lean#L81) · [`Noise.RealPredictable.integrable_path`](LevyIntegration/RealMark.lean#L87)
- **Definitions and types** · [`jump`](LevyIntegration/RealMark.lean#L50) · [`retain`](LevyIntegration/RealMark.lean#L59)

</details>

<details>
<summary><strong>2. Characteristics and cutoff integrals</strong> · 10 modules · 40 public results · 9 private results</summary>

**[Integral](LevyIntegration/Integral.lean)** — Truncation, transformed drift, admissibility, cutoff limits and agreement of representatives. [CK](#ref-ck)

- **Results** · [`Noise.IsIntegral.congr`](LevyIntegration/Integral.lean#L51)
- **Definitions and types** · [`χ`](LevyIntegration/Integral.lean#L21) · [`Noise.drift`](LevyIntegration/Integral.lean#L23) · [`Noise.characteristic`](LevyIntegration/Integral.lean#L26) · [`Noise.admissible`](LevyIntegration/Integral.lean#L29) · [`above`](LevyIntegration/Integral.lean#L32) · [`Noise.approx`](LevyIntegration/Integral.lean#L35) · [`Noise.finiteApproximants`](LevyIntegration/Integral.lean#L41) · [`Noise.IsIntegral`](LevyIntegration/Integral.lean#L46)

**[Characteristic](LevyIntegration/Characteristic.lean)** — Bounds on the drift correction and pointwise finiteness of the characteristic.

- **Results** · [`abs_iff_enorm`](LevyIntegration/Characteristic.lean#L13) · [`drift_correction_le`](LevyIntegration/Characteristic.lean#L18) · [`Noise.scaled_two_finite`](LevyIntegration/Characteristic.lean#L38) · [`Noise.characteristic_finite`](LevyIntegration/Characteristic.lean#L54)

**[Admissible](LevyIntegration/Admissible.lean)** — Measurability, drift subtraction, bounds on cutoff errors and stability under differences.

- **Results** · [`measurable_χ`](LevyIntegration/Admissible.lean#L24) · [`measurable_scaledMoment`](LevyIntegration/Admissible.lean#L29) · [`Noise.measurable_drift`](LevyIntegration/Admissible.lean#L35) · [`Noise.measurable_characteristic`](LevyIntegration/Admissible.lean#L42) · [`abs_χ_le_one`](LevyIntegration/Admissible.lean#L46) · [`Noise.drift_integrable`](LevyIntegration/Admissible.lean#L70) · [`cutoff_error_le`](LevyIntegration/Admissible.lean#L111) · [`Noise.drift_sub`](LevyIntegration/Admissible.lean#L121) · [`Noise.characteristic_sub_le`](LevyIntegration/Admissible.lean#L139) · [`Noise.admissible_sub`](LevyIntegration/Admissible.lean#L174)
- **Private proofs** · [`ofReal_cut_sq`](LevyIntegration/Admissible.lean#L52) · [`abs_drift_correction`](LevyIntegration/Admissible.lean#L57) · [`abs_cutoff_error`](LevyIntegration/Admissible.lean#L87)

**[Stopping](LevyIntegration/Stopping.lean)** — Accumulated characteristic before a time, its level sets, stopped mass and exhaustion.

- **Results** · [`measurable_past`](LevyIntegration/Stopping.lean#L24) · [`measurable_beforeLevel`](LevyIntegration/Stopping.lean#L32) · [`stopped_mass`](LevyIntegration/Stopping.lean#L42) · [`cover_beforeLevel`](LevyIntegration/Stopping.lean#L64)
- **Definitions and types** · [`past`](LevyIntegration/Stopping.lean#L21) · [`beforeLevel`](LevyIntegration/Stopping.lean#L29)

**[LevelPredictable](LevyIntegration/LevelPredictable.lean)** — Predictability of the accumulated characteristic and of restrictions before or through a level.

- **Results** · [`past_eq_iSup`](LevyIntegration/LevelPredictable.lean#L30) · [`measurable_throughLevel`](LevyIntegration/LevelPredictable.lean#L59) · [`past_eq_iInf`](LevyIntegration/LevelPredictable.lean#L70) · [`throughLevel_iff_beforeLevel`](LevyIntegration/LevelPredictable.lean#L109) · [`Noise.Predictable.measurable_past`](LevyIntegration/LevelPredictable.lean#L118) · [`Noise.Predictable.accumulated`](LevyIntegration/LevelPredictable.lean#L152) · [`Noise.Predictable.beforeLevel_set`](LevyIntegration/LevelPredictable.lean#L199) · [`Noise.Predictable.throughLevel`](LevyIntegration/LevelPredictable.lean#L229) · [`Noise.Predictable.beforeLevel`](LevyIntegration/LevelPredictable.lean#L237)
- **Definitions and types** · [`throughLevel`](LevyIntegration/LevelPredictable.lean#L26)
- **Private proofs** · [`lifted_null_predictable`](LevyIntegration/LevelPredictable.lean#L182)

**[SquareClock](LevyIntegration/SquareClock.lean)** — Predictable stopping and control of the accumulated squared jump contribution.

- **Results** · [`Noise.Predictable.throughSquare`](LevyIntegration/SquareClock.lean#L84) · [`stopped_square_mass`](LevyIntegration/SquareClock.lean#L93)
- **Private proofs** · [`sq_measurable_past`](LevyIntegration/SquareClock.lean#L18) · [`sq_accumulated`](LevyIntegration/SquareClock.lean#L53)

**[Sample](LevyIntegration/Sample.lean)** — Almost sure finiteness of the sampled capped squares under localization.

- **Results** · [`stopped_mass_all`](LevyIntegration/Sample.lean#L22) · [`Noise.sampled_finite_of_bound`](LevyIntegration/Sample.lean#L42) · [`Noise.characteristic_zero`](LevyIntegration/Sample.lean#L64) · [`Noise.sampled_finite_of_stop`](LevyIntegration/Sample.lean#L71)
- **Definitions and types** · [`sampled`](LevyIntegration/Sample.lean#L37)

**[CountFinite](LevyIntegration/CountFinite.lean)** — Finite counts above each positive cutoff from the sampled sum.

- **Results** · [`Noise.counts_of_sampled`](LevyIntegration/CountFinite.lean#L18)

**[Approximants](LevyIntegration/Approximants.lean)** — Bounds on retained counts and existence of the ordinary integrals in each approximant.

- **Results** · [`above_count_bound`](LevyIntegration/Approximants.lean#L17) · [`Noise.finiteApproximants_of_counts`](LevyIntegration/Approximants.lean#L83)
- **Private proofs** · [`retained_compensator_le`](LevyIntegration/Approximants.lean#L33) · [`bounded_of_finite_large_count`](LevyIntegration/Approximants.lean#L44) · [`retained_sum_integrable`](LevyIntegration/Approximants.lean#L67)

**[Integrable](LevyIntegration/Integrable.lean)** — Composition and subtraction of predictable fields, and finiteness of all admissible approximants.

- **Results** · [`Noise.Predictable.sub`](LevyIntegration/Integrable.lean#L21) · [`Noise.Predictable.comp`](LevyIntegration/Integrable.lean#L25) · [`Noise.Predictable.finite`](LevyIntegration/Integrable.lean#L29)

</details>

<details>
<summary><strong>3. Compensation in mean square and the canonical integral</strong> · 12 modules · 36 public results · 49 private results</summary>

**[Centered](LevyIntegration/Centered.lean)** — Pathwise centering for integrable marked fields and the second moment upper bound as a predicate.

- **Definitions and types** · [`Noise.centered`](LevyIntegration/Centered.lean#L19) · [`Noise.Isometry`](LevyIntegration/Centered.lean#L23)

**[EventIsometry](LevyIntegration/EventIsometry.lean)** — Mixed moments and isometry for compensated indicator integrals. [E](#ref-e)

- **Results** · [`Noise.setIntegral_centeredCount_mul_future`](LevyIntegration/EventIsometry.lean#L263) · [`Noise.compensatedEvent_prod`](LevyIntegration/EventIsometry.lean#L298) · [`Noise.memLp_compensatedEvent`](LevyIntegration/EventIsometry.lean#L338) · [`Noise.event_isometry`](LevyIntegration/EventIsometry.lean#L346)
- **Definitions and types** · [`Noise.compensatedEvent`](LevyIntegration/EventIsometry.lean#L30)
- **Private proofs** · [`Noise.event_pi`](LevyIntegration/EventIsometry.lean#L40) · [`Noise.univ_event`](LevyIntegration/EventIsometry.lean#L48) · [`Noise.hasSum_real_disjoint`](LevyIntegration/EventIsometry.lean#L53) · [`Noise.hasSum_real_sections`](LevyIntegration/EventIsometry.lean#L65) · [`Noise.abs_compensatedEvent_le`](LevyIntegration/EventIsometry.lean#L75) · [`Noise.eventBound_le`](LevyIntegration/EventIsometry.lean#L81) · [`Noise.memLp_events`](LevyIntegration/EventIsometry.lean#L92) · [`Noise.compensatedEvent_compl`](LevyIntegration/EventIsometry.lean#L116) · [`Noise.hasSum_event_integrals`](LevyIntegration/EventIsometry.lean#L131) · [`Noise.covEq_swap`](LevyIntegration/EventIsometry.lean#L167) · [`Noise.covEq_extend`](LevyIntegration/EventIsometry.lean#L172) · [`Noise.covEq_of_rectangles`](LevyIntegration/EventIsometry.lean#L216) · [`Noise.past_future_zero`](LevyIntegration/EventIsometry.lean#L230) · [`Noise.covEq_ordered`](LevyIntegration/EventIsometry.lean#L309) · [`Noise.memLp_window_count`](LevyIntegration/EventIsometry.lean#L329)
- **Private definitions** · [`Noise.eventBound`](LevyIntegration/EventIsometry.lean#L35) · [`Noise.covEq`](LevyIntegration/EventIsometry.lean#L162)

**[SimpleIsometry](LevyIntegration/SimpleIsometry.lean)** — Exact second moment and the corresponding bound for simple inputs. [E](#ref-e)

- **Results** · [`Noise.simple_isometry_eq`](LevyIntegration/SimpleIsometry.lean#L101) · [`Noise.simple_isometry`](LevyIntegration/SimpleIsometry.lean#L142)
- **Private proofs** · [`Noise.integral_finite_range`](LevyIntegration/SimpleIsometry.lean#L21) · [`Noise.lintegral_sq_real`](LevyIntegration/SimpleIsometry.lean#L44) · [`Noise.diagonal_sum`](LevyIntegration/SimpleIsometry.lean#L56) · [`Noise.simple_data`](LevyIntegration/SimpleIsometry.lean#L96)

**[Isometry](LevyIntegration/Isometry.lean)** — Extension of the upper bound to predictable inputs of finite expected absolute integral. [E](#ref-e)

- **Results** · [`Noise.isometry`](LevyIntegration/Isometry.lean#L148)
- **Private proofs** · [`Noise.simple_approximation`](LevyIntegration/Isometry.lean#L24) · [`Noise.measurable_lift`](LevyIntegration/Isometry.lean#L65) · [`Noise.approximation`](LevyIntegration/Isometry.lean#L79) · [`Noise.region_measurable`](LevyIntegration/Isometry.lean#L93) · [`Noise.region_finite`](LevyIntegration/Isometry.lean#L97) · [`Noise.integrated_approximation`](LevyIntegration/Isometry.lean#L101) · [`Noise.fatou_sq`](LevyIntegration/Isometry.lean#L132)
- **Private definitions** · [`Noise.region`](LevyIntegration/Isometry.lean#L90)

**[MeanSquare](LevyIntegration/MeanSquare.lean)** — Construction of a mean-square limit and passage to convergence in probability.

- **Results** · [`exists_square_limit`](LevyIntegration/MeanSquare.lean#L44) · [`measure_of_square_limit`](LevyIntegration/MeanSquare.lean#L76)
- **Private proofs** · [`eLpNorm_two_formula`](LevyIntegration/MeanSquare.lean#L22) · [`square_eLpNorm_two`](LevyIntegration/MeanSquare.lean#L27) · [`eLpNorm_two_tendsto`](LevyIntegration/MeanSquare.lean#L32)

**[CompensatedL2](LevyIntegration/CompensatedL2.lean)** — Existence, square convergence and almost sure uniqueness for the compensated integral. [E](#ref-e)

- **Results** · [`Noise.centered_difference_le`](LevyIntegration/CompensatedL2.lean#L35) · [`Noise.retainedGap_tendsto`](LevyIntegration/CompensatedL2.lean#L62) · [`Noise.exists_compensated`](LevyIntegration/CompensatedL2.lean#L142) · [`Noise.CompensatedL2.square_limit`](LevyIntegration/CompensatedL2.lean#L176) · [`Noise.CompensatedL2.converges`](LevyIntegration/CompensatedL2.lean#L191) · [`Noise.CompensatedL2.ae_eq`](LevyIntegration/CompensatedL2.lean#L198)
- **Definitions and types** · [`Noise.CompensatedL2`](LevyIntegration/CompensatedL2.lean#L27) · [`Noise.retainedGap`](LevyIntegration/CompensatedL2.lean#L59)
- **Private proofs** · [`Noise.retain_cauchy`](LevyIntegration/CompensatedL2.lean#L89) · [`Noise.retain_compare_le`](LevyIntegration/CompensatedL2.lean#L99) · [`Noise.retain_compare`](LevyIntegration/CompensatedL2.lean#L112)

**[Patch](LevyIntegration/Patch.lean)** — Combining compatible limits in probability on a countable cover.

- **Results** · [`patch_limit_given`](LevyIntegration/Patch.lean#L46) · [`patch_limit`](LevyIntegration/Patch.lean#L88)
- **Private proofs** · [`limit_on_subset`](LevyIntegration/Patch.lean#L22) · [`limit_on_union`](LevyIntegration/Patch.lean#L29)

**[CanonicalBase](LevyIntegration/CanonicalBase.lean)** — Characteristic levels, localized small jumps, measurability and splitting of approximants.

- **Results** · [`Noise.levelEvent_meas`](LevyIntegration/CanonicalBase.lean#L25) · [`Noise.levelEvent_cover`](LevyIntegration/CanonicalBase.lean#L30) · [`Noise.small_predictable`](LevyIntegration/CanonicalBase.lean#L40) · [`Noise.small_finite`](LevyIntegration/CanonicalBase.lean#L44) · [`Noise.approx_meas`](LevyIntegration/CanonicalBase.lean#L64) · [`Noise.approx_split`](LevyIntegration/CanonicalBase.lean#L92)
- **Definitions and types** · [`Noise.mass`](LevyIntegration/CanonicalBase.lean#L19) · [`Noise.levelEvent`](LevyIntegration/CanonicalBase.lean#L22) · [`Noise.stop`](LevyIntegration/CanonicalBase.lean#L34) · [`Noise.small`](LevyIntegration/CanonicalBase.lean#L37) · [`Noise.largeDrift`](LevyIntegration/CanonicalBase.lean#L61)
- **Private proofs** · [`split_retain`](LevyIntegration/CanonicalBase.lean#L76)

**[Canonical](LevyIntegration/Canonical.lean)** — Measurable existence and equivalence of the cutoff and localized Lévy–Itô descriptions. [CK](#ref-ck)

- **Results** · [`Noise.local_limit`](LevyIntegration/Canonical.lean#L41) · [`Noise.integral_exists_measurable`](LevyIntegration/Canonical.lean#L50) · [`Noise.integral_exists`](LevyIntegration/Canonical.lean#L59) · [`Noise.integral_iff_canonical`](LevyIntegration/Canonical.lean#L64)
- **Definitions and types** · [`Noise.Canonical`](LevyIntegration/Canonical.lean#L37)
- **Private proofs** · [`restrict_limit`](LevyIntegration/Canonical.lean#L19) · [`translate_limit`](LevyIntegration/Canonical.lean#L26)

**[Linear](LevyIntegration/Linear.lean)** — Representation of the subtraction error by a centered integral and convergence of the error.

- **Results** · [`Noise.approx_sub_eq_centered`](LevyIntegration/Linear.lean#L138) · [`Noise.approx_sub_tendsto`](LevyIntegration/Linear.lean#L255)
- **Definitions and types** · [`subError`](LevyIntegration/Linear.lean#L92)
- **Private proofs** · [`above_remainder`](LevyIntegration/Linear.lean#L26) · [`discrepancy_eq`](LevyIntegration/Linear.lean#L33) · [`discrepancy_abs`](LevyIntegration/Linear.lean#L39) · [`discrepancy_square`](LevyIntegration/Linear.lean#L48) · [`discrepancy_first`](LevyIntegration/Linear.lean#L64) · [`subError_eq`](LevyIntegration/Linear.lean#L96) · [`subError_pred`](LevyIntegration/Linear.lean#L100) · [`sampled_meas`](LevyIntegration/Linear.lean#L105) · [`sampled_path_le`](LevyIntegration/Linear.lean#L109) · [`correctionSub_integrable`](LevyIntegration/Linear.lean#L119) · [`truncatedSum_finite`](LevyIntegration/Linear.lean#L179) · [`subError_tendsto`](LevyIntegration/Linear.lean#L201)
- **Private definitions** · [`discrepancy`](LevyIntegration/Linear.lean#L21) · [`truncatedSum`](LevyIntegration/Linear.lean#L23) · [`correctionSub`](LevyIntegration/Linear.lean#L116)

**[Linearity](LevyIntegration/Linearity.lean)** — Localization of the subtraction argument by stopping both characteristics.

- **Results** · [`tendstoInMeasure_sub_real`](LevyIntegration/Linearity.lean#L26) · [`tendstoInMeasure_of_finite_mass`](LevyIntegration/Linearity.lean#L43) · [`Noise.finite_stopped_characteristic`](LevyIntegration/Linearity.lean#L80) · [`Noise.stopped_eq_of_mass_lt`](LevyIntegration/Linearity.lean#L100) · [`Noise.approx_eq_of_path_eq`](LevyIntegration/Linearity.lean#L108) · [`Noise.linear_of_isometry`](LevyIntegration/Linearity.lean#L114)

**[BasicTheory](LevyIntegration/BasicTheory.lean)** — Subtraction for arbitrary predictable admissible inputs.

- **Results** · [`Noise.linear`](LevyIntegration/BasicTheory.lean#L15)

</details>

<details>
<summary><strong>4. Moments and the local drift correction</strong> · 7 modules · 23 public results · 19 private results</summary>

**[SmallPower](LevyIntegration/SmallPower.lean)** — Absolute summability and the raw Poisson moment bound for 0 < p ≤ 1. [CDH](#ref-cdh)

- **Results** · [`ae_le_lintegral_of_null_of_lt_one`](LevyIntegration/SmallPower.lean#L26) · [`lintegral_eNorm_le_of_null_of_lt_one`](LevyIntegration/SmallPower.lean#L45) · [`integrable_of_rpow_of_null_of_lt_one`](LevyIntegration/SmallPower.lean#L63) · [`eNorm_integral_rpow_le_of_null_of_lt_one`](LevyIntegration/SmallPower.lean#L72) · [`Noise.poisson_moment_le`](LevyIntegration/SmallPower.lean#L87) · [`Noise.poisson_integrable_ae`](LevyIntegration/SmallPower.lean#L99)

**[LayerMoment](LevyIntegration/LayerMoment.lean)** — Integration of two tail estimates to bound intermediate moments for 1 < p < 2.

- **Results** · [`layer_moment`](LevyIntegration/LayerMoment.lean#L166)
- **Private proofs** · [`largeLayer_integral`](LevyIntegration/LayerMoment.lean#L32) · [`smallLayer_integral`](LevyIntegration/LayerMoment.lean#L61) · [`largeLayer_measurable`](LevyIntegration/LayerMoment.lean#L94) · [`smallLayer_measurable`](LevyIntegration/LayerMoment.lean#L101) · [`layer_swap`](LevyIntegration/LayerMoment.lean#L108) · [`layer_at_threshold`](LevyIntegration/LayerMoment.lean#L127)
- **Private definitions** · [`largeLayer`](LevyIntegration/LayerMoment.lean#L26) · [`smallLayer`](LevyIntegration/LayerMoment.lean#L29)

**[CenteredMoment](LevyIntegration/CenteredMoment.lean)** — Measurability, first moment, tails and power estimates for centered integrals. [MR](#ref-mr)

- **Results** · [`Noise.centered_aemeasurable`](LevyIntegration/CenteredMoment.lean#L36) · [`Noise.centered_first`](LevyIntegration/CenteredMoment.lean#L51) · [`Noise.centered_tail`](LevyIntegration/CenteredMoment.lean#L159) · [`Noise.centered_moment`](LevyIntegration/CenteredMoment.lean#L186)
- **Private proofs** · [`Noise.centered_integrable_ae`](LevyIntegration/CenteredMoment.lean#L25) · [`Noise.keep_predictable`](LevyIntegration/CenteredMoment.lean#L66) · [`Noise.keep_finite`](LevyIntegration/CenteredMoment.lean#L71) · [`Noise.centered_keep_split`](LevyIntegration/CenteredMoment.lean#L77) · [`Noise.keep_integral`](LevyIntegration/CenteredMoment.lean#L94) · [`Noise.half_tail`](LevyIntegration/CenteredMoment.lean#L110) · [`Noise.centered_large_tail`](LevyIntegration/CenteredMoment.lean#L123) · [`Noise.centered_small_tail`](LevyIntegration/CenteredMoment.lean#L142)
- **Private definitions** · [`Noise.keep`](LevyIntegration/CenteredMoment.lean#L63)

**[Retained](LevyIntegration/Retained.lean)** — Absolute and power bounds for retained jumps, with centering starting at p = 1.

- **Results** · [`retain_first_le`](LevyIntegration/Retained.lean#L17) · [`retain_first_finite`](LevyIntegration/Retained.lean#L31) · [`retain_power_le`](LevyIntegration/Retained.lean#L47) · [`Noise.retained_moment`](LevyIntegration/Retained.lean#L53)
- **Definitions and types** · [`Noise.retainedSum`](LevyIntegration/Retained.lean#L44)

**[PowerIntegral](LevyIntegration/PowerIntegral.lean)** — Limit in probability of compensated cutoffs and a moment bound for 1 ≤ p ≤ 2. [MR](#ref-mr)

- **Results** · [`Noise.compensated_power`](LevyIntegration/PowerIntegral.lean#L91)
- **Private proofs** · [`Noise.small_jump_square`](LevyIntegration/PowerIntegral.lean#L25) · [`Noise.above_decompose`](LevyIntegration/PowerIntegral.lean#L37) · [`Noise.centered_retain_split`](LevyIntegration/PowerIntegral.lean#L47) · [`Noise.centered_retain_limit`](LevyIntegration/PowerIntegral.lean#L68)

**[Correction](LevyIntegration/Correction.lean)** — A single integrable difference for the correction term and its cutoff limit.

- **Results** · [`measurable_adjust`](LevyIntegration/Correction.lean#L25) · [`abs_adjust_self`](LevyIntegration/Correction.lean#L32) · [`tendsto_adjust`](LevyIntegration/Correction.lean#L69)
- **Definitions and types** · [`adjust`](LevyIntegration/Correction.lean#L21)
- **Private proofs** · [`adjust_bound`](LevyIntegration/Correction.lean#L51)

**[LocalMoment](LevyIntegration/LocalMoment.lean)** — Agreement on an event, limiting drift and the localized estimate for 0 < p ≤ 2.

- **Results** · [`Noise.retained_identity`](LevyIntegration/LocalMoment.lean#L20) · [`Noise.localDrift_eq`](LevyIntegration/LocalMoment.lean#L43) · [`Noise.retained_limit`](LevyIntegration/LocalMoment.lean#L54) · [`Noise.local_moment`](LevyIntegration/LocalMoment.lean#L79)

</details>

<details>
<summary><strong>5. Simple fields and the Daniell extension</strong> · 12 modules · 60 public results · 29 private results</summary>

**[CharacteristicDCT](LevyIntegration/CharacteristicDCT.lean)** — Drift under scaling, domination of the characteristic and dominated convergence. [CK](#ref-ck)

- **Results** · [`Noise.drift_scale`](LevyIntegration/CharacteristicDCT.lean#L45) · [`Noise.characteristic_scale_le`](LevyIntegration/CharacteristicDCT.lean#L60) · [`Noise.characteristic_le_two_mul`](LevyIntegration/CharacteristicDCT.lean#L80) · [`Noise.admissible_mono`](LevyIntegration/CharacteristicDCT.lean#L90) · [`Noise.tendsto_characteristic_zero`](LevyIntegration/CharacteristicDCT.lean#L107) · [`Noise.characteristic_dct`](LevyIntegration/CharacteristicDCT.lean#L149)
- **Private proofs** · [`Noise.scaled_sq_le`](LevyIntegration/CharacteristicDCT.lean#L24) · [`Noise.scale_correction_le`](LevyIntegration/CharacteristicDCT.lean#L31) · [`Noise.cutoff_tendsto_zero`](LevyIntegration/CharacteristicDCT.lean#L98)

**[Continuity](LevyIntegration/Continuity.lean)** — Probability bound by the capped characteristic and convergence in probability.

- **Results** · [`Noise.probability_le_capped_characteristic`](LevyIntegration/Continuity.lean#L208) · [`Noise.tendsto_of_characteristic`](LevyIntegration/Continuity.lean#L232)
- **Private proofs** · [`Noise.charTotal_meas`](LevyIntegration/Continuity.lean#L35) · [`Noise.integral_limit_meas`](LevyIntegration/Continuity.lean#L38) · [`Noise.charTotal_atUnit_le`](LevyIntegration/Continuity.lean#L50) · [`Noise.sampled_path_bound`](LevyIntegration/Continuity.lean#L73) · [`Noise.unit_eq`](LevyIntegration/Continuity.lean#L81) · [`Noise.real_abs_le_one_iff`](LevyIntegration/Continuity.lean#L85) · [`Noise.retainedUnit_square_le`](LevyIntegration/Continuity.lean#L88) · [`Noise.unit_agreement`](LevyIntegration/Continuity.lean#L96) · [`Noise.unit_localDrift_le`](LevyIntegration/Continuity.lean#L154) · [`Noise.sq_difference_le`](LevyIntegration/Continuity.lean#L162) · [`Noise.unit_second_moment`](LevyIntegration/Continuity.lean#L170)
- **Private definitions** · [`Noise.charTotal`](LevyIntegration/Continuity.lean#L26) · [`Noise.atUnit`](LevyIntegration/Continuity.lean#L29) · [`Noise.retainedUnit`](LevyIntegration/Continuity.lean#L32)

**[SimpleFields](LevyIntegration/SimpleFields.lean)** — Simple approximation, closure under differences and uniqueness of a Daniell limit. [CK](#ref-ck)

- **Results** · [`Noise.SimpleField.sub`](LevyIntegration/SimpleFields.lean#L30) · [`Noise.SimpleField.admissible`](LevyIntegration/SimpleFields.lean#L43) · [`Noise.simple_approximation`](LevyIntegration/SimpleFields.lean#L70) · [`Noise.Daniell.unique`](LevyIntegration/SimpleFields.lean#L181)
- **Definitions and types** · [`Noise.SimpleField`](LevyIntegration/SimpleFields.lean#L25) · [`Noise.Daniell`](LevyIntegration/SimpleFields.lean#L116)
- **Private proofs** · [`Noise.predictable_restrict`](LevyIntegration/SimpleFields.lean#L58) · [`Noise.split_half`](LevyIntegration/SimpleFields.lean#L125)

**[SimpleLinear](LevyIntegration/SimpleLinear.lean)** — Real linearity on simple fields, indicator sums and decomposition into level sets.

- **Results** · [`Noise.Predictable.smul`](LevyIntegration/SimpleLinear.lean#L26) · [`Noise.Predictable.add`](LevyIntegration/SimpleLinear.lean#L29) · [`Noise.SimpleField.smul`](LevyIntegration/SimpleLinear.lean#L33) · [`Noise.simpleField_zero`](LevyIntegration/SimpleLinear.lean#L42) · [`Noise.SimpleField.add`](LevyIntegration/SimpleLinear.lean#L46) · [`Noise.isIntegral_zero`](LevyIntegration/SimpleLinear.lean#L50) · [`Noise.IsIntegral.add`](LevyIntegration/SimpleLinear.lean#L60) · [`Noise.IsIntegral.int_smul`](LevyIntegration/SimpleLinear.lean#L66) · [`Noise.SimpleField.isIntegral_rat_smul`](LevyIntegration/SimpleLinear.lean#L88) · [`Noise.SimpleField.isIntegral_smul`](LevyIntegration/SimpleLinear.lean#L120) · [`Noise.simpleField_finsetSum`](LevyIntegration/SimpleLinear.lean#L147) · [`Noise.isIntegral_finsetSum`](LevyIntegration/SimpleLinear.lean#L157) · [`Noise.isIntegral_weighted_sum`](LevyIntegration/SimpleLinear.lean#L172) · [`Noise.isIntegral_indicator_sum`](LevyIntegration/SimpleLinear.lean#L182) · [`Noise.SimpleField.indicator_fiber`](LevyIntegration/SimpleLinear.lean#L194) · [`Noise.SimpleField.sum_fibers`](LevyIntegration/SimpleLinear.lean#L209) · [`Noise.SimpleField.isIntegral_fibers`](LevyIntegration/SimpleLinear.lean#L228)
- **Definitions and types** · [`Noise.SimpleExistence`](LevyIntegration/SimpleLinear.lean#L78) · [`Noise.SimpleContinuityInput`](LevyIntegration/SimpleLinear.lean#L82) · [`Noise.SimpleField.nonzeroValues`](LevyIntegration/SimpleLinear.lean#L191)
- **Private proofs** · [`Noise.rational_scalars`](LevyIntegration/SimpleLinear.lean#L103)

**[IndicatorBasis](LevyIntegration/IndicatorBasis.lean)** — Basis values on predictable sets and their identification with indicator integrals. [CK](#ref-ck)

- **Results** · [`Noise.SimpleField.level_indicator`](LevyIntegration/IndicatorBasis.lean#L27) · [`Noise.SimpleField.exists_full_level`](LevyIntegration/IndicatorBasis.lean#L41) · [`Noise.SimpleField.integral_iff_compensated`](LevyIntegration/IndicatorBasis.lean#L63) · [`Noise.basis_iff_integral`](LevyIntegration/IndicatorBasis.lean#L87)
- **Definitions and types** · [`Noise.BasisValue`](LevyIntegration/IndicatorBasis.lean#L80)

**[Basis](LevyIntegration/Basis.lean)** — Evaluation of a simple field by finite sums of basis values. [CK](#ref-ck)

- **Results** · [`Noise.simple_value_iff`](LevyIntegration/Basis.lean#L28) · [`Noise.basis_sum`](LevyIntegration/Basis.lean#L53)
- **Definitions and types** · [`Noise.SimpleValue`](LevyIntegration/Basis.lean#L23)

**[Majorants](LevyIntegration/Majorants.lean)** — Representation of the absolute value of a predictable field as a supremum from below.

- **Results** · [`Noise.abs_fromBelow`](LevyIntegration/Majorants.lean#L31)
- **Definitions and types** · [`Noise.FromBelow`](LevyIntegration/Majorants.lean#L25)

**[DaniellMean](LevyIntegration/DaniellMean.lean)** — The simple-test supremum, its bounds and its sequential convergence criterion. [CK](#ref-ck)

- **Results** · [`Noise.integral_mean_le`](LevyIntegration/DaniellMean.lean#L30) · [`Noise.daniellMean_mono`](LevyIntegration/DaniellMean.lean#L36) · [`Noise.daniellMean_le_one`](LevyIntegration/DaniellMean.lean#L43) · [`Noise.in_measure_of_mean`](LevyIntegration/DaniellMean.lean#L83) · [`Noise.daniell_iff_mean`](LevyIntegration/DaniellMean.lean#L115)
- **Definitions and types** · [`Noise.daniellMean`](LevyIntegration/DaniellMean.lean#L26)
- **Private proofs** · [`Noise.mean_le_level`](LevyIntegration/DaniellMean.lean#L52) · [`Noise.mean_of_in_measure`](LevyIntegration/DaniellMean.lean#L69) · [`Noise.select_test`](LevyIntegration/DaniellMean.lean#L102)

**[DominatedMean](LevyIntegration/DominatedMean.lean)** — Dominated simple approximation and control of an integral by the mean of an envelope.

- **Results** · [`Noise.simple_dominated`](LevyIntegration/DominatedMean.lean#L65) · [`Noise.integral_dominated_mean`](LevyIntegration/DominatedMean.lean#L108)
- **Private proofs** · [`Noise.lower_bounds`](LevyIntegration/DominatedMean.lean#L27) · [`Noise.lower_tendsto`](LevyIntegration/DominatedMean.lean#L35) · [`Noise.inward_bounds`](LevyIntegration/DominatedMean.lean#L42) · [`Noise.inward_tendsto`](LevyIntegration/DominatedMean.lean#L58)
- **Private definitions** · [`Noise.lower`](LevyIntegration/DominatedMean.lean#L24) · [`Noise.inward`](LevyIntegration/DominatedMean.lean#L40)

**[Daniell](LevyIntegration/Daniell.lean)** — Existence on simple fields and sufficiency of the characteristic conditions for extension. [CK](#ref-ck)

- **Results** · [`Noise.simple_exists`](LevyIntegration/Daniell.lean#L22) · [`Noise.simple_continuity`](LevyIntegration/Daniell.lean#L25) · [`Noise.dominated_limit`](LevyIntegration/Daniell.lean#L30) · [`Noise.IsIntegral.daniell`](LevyIntegration/Daniell.lean#L37) · [`Noise.integral_iff_daniell`](LevyIntegration/Daniell.lean#L57) · [`Noise.integral_iff_admissible_daniell`](LevyIntegration/Daniell.lean#L64)

**[Extension](LevyIntegration/Extension.lean)** — Outer mean, agreement on predictable fields, existence and uniqueness of the extension. [CK](#ref-ck)

- **Results** · [`Noise.outerMean_eq`](LevyIntegration/Extension.lean#L39) · [`Noise.extension_iff_daniell`](LevyIntegration/Extension.lean#L52) · [`Noise.Extension.unique`](LevyIntegration/Extension.lean#L64) · [`Noise.integral_iff_extension`](LevyIntegration/Extension.lean#L70) · [`Noise.extension_exists`](LevyIntegration/Extension.lean#L74)
- **Definitions and types** · [`Noise.simpleMean`](LevyIntegration/Extension.lean#L24) · [`Noise.outerMean`](LevyIntegration/Extension.lean#L29) · [`Noise.Extension`](LevyIntegration/Extension.lean#L34)

**[WindowMean](LevyIntegration/WindowMean.lean)** — Invariance of the means, integrability and integral under a fixed finite-window exhaustion. [CK](#ref-ck)

- **Results** · [`Noise.windowMean_eq`](LevyIntegration/WindowMean.lean#L94) · [`Noise.window_fromBelow_iff`](LevyIntegration/WindowMean.lean#L127) · [`Noise.windowOuterMean_eq`](LevyIntegration/WindowMean.lean#L159) · [`Noise.dominated_mean_limit`](LevyIntegration/WindowMean.lean#L206) · [`Noise.window_extension_iff`](LevyIntegration/WindowMean.lean#L235) · [`Noise.window_integrable_iff`](LevyIntegration/WindowMean.lean#L252)
- **Definitions and types** · [`WindowExhaustion`](LevyIntegration/WindowMean.lean#L27) · [`Noise.InWindow`](LevyIntegration/WindowMean.lean#L35) · [`Noise.WindowValue`](LevyIntegration/WindowMean.lean#L38) · [`Noise.windowMean`](LevyIntegration/WindowMean.lean#L41) · [`Noise.WindowFromBelow`](LevyIntegration/WindowMean.lean#L121) · [`Noise.windowOuterMean`](LevyIntegration/WindowMean.lean#L155) · [`Noise.WindowIntegrable`](LevyIntegration/WindowMean.lean#L177) · [`Noise.WindowExtension`](LevyIntegration/WindowMean.lean#L181)
- **Private proofs** · [`Noise.cut_support`](LevyIntegration/WindowMean.lean#L49) · [`Noise.cut_eventually`](LevyIntegration/WindowMean.lean#L54) · [`Noise.window_approx`](LevyIntegration/WindowMean.lean#L60) · [`Noise.approx_limit`](LevyIntegration/WindowMean.lean#L79) · [`Noise.test_distance_le`](LevyIntegration/WindowMean.lean#L187)
- **Private definitions** · [`Noise.cut`](LevyIntegration/WindowMean.lean#L45)

</details>

<details>
<summary><strong>6. Necessity and the two-sided criterion</strong> · 19 modules · 48 public results · 59 private results</summary>

**[CellPartition](LevyIntegration/CellPartition.lean)** — A finite measurable partition with disjoint cells and a specified union.

- **Definitions and types** · [`CellPartition`](LevyIntegration/CellPartition.lean#L16)

**[CellExistence](LevyIntegration/CellExistence.lean)** — Existence of sufficiently fine finite partitions.

- **Results** · [`exists_cells`](LevyIntegration/CellExistence.lean#L70)
- **Private proofs** · [`small_cover`](LevyIntegration/CellExistence.lean#L22)

**[CellSums](LevyIntegration/CellSums.lean)** — Additivity of measures and integrals over the cells of a partition.

- **Results** · [`CellPartition.iUnion`](LevyIntegration/CellSums.lean#L17) · [`CellPartition.sum_lintegral`](LevyIntegration/CellSums.lean#L20) · [`CellPartition.sum_integral`](LevyIntegration/CellSums.lean#L25) · [`CellPartition.sum_measure`](LevyIntegration/CellSums.lean#L30)

**[CellSimple](LevyIntegration/CellSimple.lean)** — Restricting simple predictable fields to cells.

- **Results** · [`Noise.Predictable.cell`](LevyIntegration/CellSimple.lean#L18) · [`Noise.SimpleField.cell`](LevyIntegration/CellSimple.lean#L28)

**[CellDrift](LevyIntegration/CellDrift.lean)** — Controlling the drift of a simple field by the mesh of the partition.

- **Results** · [`Noise.SimpleField.drift_mesh`](LevyIntegration/CellDrift.lean#L75)
- **Private proofs** · [`Noise.cell_compensation_bound`](LevyIntegration/CellDrift.lean#L25) · [`Noise.drift_approx_bound`](LevyIntegration/CellDrift.lean#L34) · [`Noise.SimpleField.drift_density_bound`](LevyIntegration/CellDrift.lean#L52)

**[CapTriangle](LevyIntegration/CapTriangle.lean)** — Subtraction and partition inequalities for capped squares.

- **Results** · [`cap_sub_le`](LevyIntegration/CapTriangle.lean#L15) · [`cap_partition_le`](LevyIntegration/CapTriangle.lean#L46)
- **Private proofs** · [`cap_step`](LevyIntegration/CapTriangle.lean#L31) · [`cap_two_steps`](LevyIntegration/CapTriangle.lean#L37)

**[Rademacher](LevyIntegration/Rademacher.lean)** — A finite random-sign estimate for a family of real numbers.

- **Results** · [`random_sign_bound`](LevyIntegration/Rademacher.lean#L117)
- **Private proofs** · [`pair_signs`](LevyIntegration/Rademacher.lean#L25) · [`sign_moments`](LevyIntegration/Rademacher.lean#L51) · [`quartic_minorant`](LevyIntegration/Rademacher.lean#L71) · [`real_sign_bound`](LevyIntegration/Rademacher.lean#L92)
- **Private definitions** · [`signSum`](LevyIntegration/Rademacher.lean#L22)

**[SignMean](LevyIntegration/SignMean.lean)** — Bounding the cell integrals by the Daniell mean via sign averaging.

- **Results** · [`Noise.cell_mean_le`](LevyIntegration/SignMean.lean#L71)
- **Private proofs** · [`Noise.signed_field_dom`](LevyIntegration/SignMean.lean#L28) · [`Noise.signed_mean`](LevyIntegration/SignMean.lean#L49)

**[Collision](LevyIntegration/Collision.lean)** — Probability bounds for multiple retained points in one cell.

- **Results** · [`Noise.collision_probability`](LevyIntegration/Collision.lean#L51) · [`Noise.collision_control`](LevyIntegration/Collision.lean#L69)
- **Private proofs** · [`Noise.collision_positive`](LevyIntegration/Collision.lean#L26)

**[OnePoint](LevyIntegration/OnePoint.lean)** — An exact capped-square identity for a cell carrying at most one point.

- **Results** · [`one_point_sq`](LevyIntegration/OnePoint.lean#L46)
- **Private proofs** · [`constant_at_unit_mass`](LevyIntegration/OnePoint.lean#L20)

**[OnePerCell](LevyIntegration/OnePerCell.lean)** — Comparing retained jumps to cell values outside the collision event.

- **Results** · [`Noise.SimpleField.retained_cells`](LevyIntegration/OnePerCell.lean#L49)
- **Private proofs** · [`Noise.possible_marks`](LevyIntegration/OnePerCell.lean#L27)

**[CutoffError](LevyIntegration/CutoffError.lean)** — The omitted centered contribution, its limit and bounds for individual cells and sums.

- **Results** · [`measurable_omitted`](LevyIntegration/CutoffError.lean#L23) · [`omitted_zero`](LevyIntegration/CutoffError.lean#L26) · [`Noise.SimpleField.error_limit`](LevyIntegration/CutoffError.lean#L32) · [`Noise.SimpleField.approx_error`](LevyIntegration/CutoffError.lean#L62) · [`Noise.SimpleField.sum_error`](LevyIntegration/CutoffError.lean#L80) · [`Noise.SimpleField.cell_error`](LevyIntegration/CutoffError.lean#L104)
- **Definitions and types** · [`omitted`](LevyIntegration/CutoffError.lean#L20) · [`Noise.errorMass`](LevyIntegration/CutoffError.lean#L29)

**[SampleFatou](LevyIntegration/SampleFatou.lean)** — Lower semicontinuity of sampled and retained sums in the approximation argument.

- **Results** · [`Noise.sample_fatou`](LevyIntegration/SampleFatou.lean#L46) · [`Noise.retained_fatou`](LevyIntegration/SampleFatou.lean#L59)
- **Private proofs** · [`Noise.marked_fatou`](LevyIntegration/SampleFatou.lean#L23)

**[JumpMean](LevyIntegration/JumpMean.lean)** — The bound with constant 400 for simple and then arbitrary predictable fields.

- **Results** · [`Noise.SimpleField.retained_mean`](LevyIntegration/JumpMean.lean#L29) · [`Noise.SimpleField.sample_mean`](LevyIntegration/JumpMean.lean#L89) · [`Noise.sample_mean`](LevyIntegration/JumpMean.lean#L104)
- **Private proofs** · [`retain_le_of_le`](LevyIntegration/JumpMean.lean#L78)

**[ReverseCompensation](LevyIntegration/ReverseCompensation.lean)** — Almost sure finiteness of the jump compensator from finiteness of the observed sum.

- **Results** · [`Noise.intensity_finite_of_sample`](LevyIntegration/ReverseCompensation.lean#L277)
- **Private proofs** · [`mass_fills_level`](LevyIntegration/ReverseCompensation.lean#L29) · [`Noise.sqclip_pred`](LevyIntegration/ReverseCompensation.lean#L61) · [`Noise.sqclip_finite`](LevyIntegration/ReverseCompensation.lean#L76) · [`Noise.sqclip_tends`](LevyIntegration/ReverseCompensation.lean#L91) · [`Noise.sqclip_grows`](LevyIntegration/ReverseCompensation.lean#L101) · [`Noise.sqprobe_pred`](LevyIntegration/ReverseCompensation.lean#L125) · [`Noise.sampled_le_one`](LevyIntegration/ReverseCompensation.lean#L131) · [`Noise.sqprobe_norm`](LevyIntegration/ReverseCompensation.lean#L135) · [`Noise.sqprobe_le`](LevyIntegration/ReverseCompensation.lean#L140) · [`Noise.sqprobe_mass`](LevyIntegration/ReverseCompensation.lean#L150) · [`Noise.sqprobe_mass_le`](LevyIntegration/ReverseCompensation.lean#L171) · [`Noise.sqprobe_fills`](LevyIntegration/ReverseCompensation.lean#L176) · [`Noise.sqprobe_first`](LevyIntegration/ReverseCompensation.lean#L184) · [`Noise.sqprobe_second`](LevyIntegration/ReverseCompensation.lean#L189) · [`Noise.sqprobe_lower`](LevyIntegration/ReverseCompensation.lean#L198) · [`Noise.sqprobe_null`](LevyIntegration/ReverseCompensation.lean#L232)
- **Private definitions** · [`Noise.sqclip`](LevyIntegration/ReverseCompensation.lean#L57) · [`Noise.sqstop`](LevyIntegration/ReverseCompensation.lean#L118) · [`Noise.sqprobe`](LevyIntegration/ReverseCompensation.lean#L122)

**[DriftNoise](LevyIntegration/DriftNoise.lean)** — A tail estimate for the jump contribution independent of the drift.

- **Results** · [`Noise.jumpMass_meas`](LevyIntegration/DriftNoise.lean#L29) · [`Noise.scaled_sq_at_zero`](LevyIntegration/DriftNoise.lean#L39) · [`Noise.drift_tail`](LevyIntegration/DriftNoise.lean#L164)
- **Definitions and types** · [`Noise.jumpMass`](LevyIntegration/DriftNoise.lean#L26)
- **Private proofs** · [`Noise.jumpMass_atUnit_le`](LevyIntegration/DriftNoise.lean#L42) · [`Noise.sampled_path`](LevyIntegration/DriftNoise.lean#L69) · [`Noise.unit_eq`](LevyIntegration/DriftNoise.lean#L77) · [`Noise.real_abs_le_one_iff`](LevyIntegration/DriftNoise.lean#L84) · [`Noise.retainedUnit_square_le`](LevyIntegration/DriftNoise.lean#L87) · [`Noise.unit_agreement`](LevyIntegration/DriftNoise.lean#L95) · [`Noise.unit_localDrift`](LevyIntegration/DriftNoise.lean#L154)
- **Private definitions** · [`Noise.atUnit`](LevyIntegration/DriftNoise.lean#L33) · [`Noise.retainedUnit`](LevyIntegration/DriftNoise.lean#L36)

**[DriftNecessity](LevyIntegration/DriftNecessity.lean)** — Controlling the probability of a large absolute drift using the Daniell mean.

- **Results** · [`Noise.bad_drift_le_mean`](LevyIntegration/DriftNecessity.lean#L266) · [`Noise.bad_drift_le`](LevyIntegration/DriftNecessity.lean#L284)
- **Private proofs** · [`Noise.box_mono`](LevyIntegration/DriftNecessity.lean#L29) · [`Noise.box_eventually`](LevyIntegration/DriftNecessity.lean#L32) · [`Noise.box_meas`](LevyIntegration/DriftNecessity.lean#L38) · [`Noise.box_pred`](LevyIntegration/DriftNecessity.lean#L43) · [`Noise.box_finite`](LevyIntegration/DriftNecessity.lean#L55) · [`Noise.jumpMass_indicator`](LevyIntegration/DriftNecessity.lean#L69) · [`Noise.orient_meas`](LevyIntegration/DriftNecessity.lean#L80) · [`Noise.drift_negate`](LevyIntegration/DriftNecessity.lean#L84) · [`Noise.drift_orient`](LevyIntegration/DriftNecessity.lean#L94) · [`Noise.jump_orient`](LevyIntegration/DriftNecessity.lean#L100) · [`Noise.char_orient`](LevyIntegration/DriftNecessity.lean#L107) · [`Noise.box_drift_eq`](LevyIntegration/DriftNecessity.lean#L117) · [`Noise.mass_infinite_boxes`](LevyIntegration/DriftNecessity.lean#L145) · [`Noise.box_test_bound`](LevyIntegration/DriftNecessity.lean#L165) · [`Noise.outside_le`](LevyIntegration/DriftNecessity.lean#L211) · [`Noise.jump_outside_le`](LevyIntegration/DriftNecessity.lean#L217) · [`Noise.outside_pred`](LevyIntegration/DriftNecessity.lean#L223) · [`Noise.outside_infinite`](LevyIntegration/DriftNecessity.lean#L226) · [`Noise.outside_vanish`](LevyIntegration/DriftNecessity.lean#L240)
- **Private definitions** · [`Noise.box`](LevyIntegration/DriftNecessity.lean#L26) · [`Noise.orient`](LevyIntegration/DriftNecessity.lean#L78) · [`Noise.boxDrift`](LevyIntegration/DriftNecessity.lean#L114) · [`Noise.outside`](LevyIntegration/DriftNecessity.lean#L208)

**[Necessity](LevyIntegration/Necessity.lean)** — Necessity of both conditions and equivalence of the three representations. [CK](#ref-ck)

- **Results** · [`Noise.obs_meas`](LevyIntegration/Necessity.lean#L25) · [`Noise.obs_sub_finite`](LevyIntegration/Necessity.lean#L30) · [`Noise.SimpleField.obs_finite`](LevyIntegration/Necessity.lean#L42) · [`Noise.obs_infinite_le_mean`](LevyIntegration/Necessity.lean#L46) · [`Noise.mass_sub_finite`](LevyIntegration/Necessity.lean#L64) · [`Noise.mass_infinite_le_mean`](LevyIntegration/Necessity.lean#L79) · [`Noise.DaniellIntegrable.admissible`](LevyIntegration/Necessity.lean#L105) · [`Noise.Extension.integrable`](LevyIntegration/Necessity.lean#L119) · [`Noise.Extension.admissible`](LevyIntegration/Necessity.lean#L124) · [`Noise.daniell_integrable_iff`](LevyIntegration/Necessity.lean#L128) · [`Noise.extension_iff_integral`](LevyIntegration/Necessity.lean#L134) · [`Noise.extension_iff_canonical`](LevyIntegration/Necessity.lean#L139)
- **Definitions and types** · [`Noise.obs`](LevyIntegration/Necessity.lean#L22) · [`Noise.DaniellIntegrable`](LevyIntegration/Necessity.lean#L98)

**[DaniellCriterion](LevyIntegration/DaniellCriterion.lean)** — The explicit two-sided criterion, existence and convergence for every valid approximation. [CK](#ref-ck)

- **Results** · [`Noise.daniell_criterion`](LevyIntegration/DaniellCriterion.lean#L23) · [`Noise.DaniellIntegrable.exists_extension`](LevyIntegration/DaniellCriterion.lean#L35) · [`Noise.Extension.tendsto`](LevyIntegration/DaniellCriterion.lean#L41)

</details>

<details>
<summary><strong>7. Algebra and deterministic laws</strong> · 9 modules · 52 public results · 7 private results</summary>

**[Algebra.Deterministic](LevyIntegration/Algebra/Deterministic.lean)** — Deterministic lifts, indicators of finite-volume sets and existence of their basis values.

- **Results** · [`Noise.deterministic_predictable`](LevyIntegration/Algebra/Deterministic.lean#L23) · [`Noise.simpleField_set`](LevyIntegration/Algebra/Deterministic.lean#L35) · [`Noise.basisValue_exists`](LevyIntegration/Algebra/Deterministic.lean#L43) · [`Noise.basis_deterministic_iff`](LevyIntegration/Algebra/Deterministic.lean#L50) · [`Noise.exists_basis_deterministic`](LevyIntegration/Algebra/Deterministic.lean#L61)
- **Definitions and types** · [`deterministic`](LevyIntegration/Algebra/Deterministic.lean#L17)

**[Algebra.Linear](LevyIntegration/Algebra/Linear.lean)** — Almost-everywhere congruence and the real linear map to random variables modulo equality almost surely.

- **Results** · [`Noise.IsIntegral.aemeasurable`](LevyIntegration/Algebra/Linear.lean#L31) · [`Noise.IsIntegral.congr_ae`](LevyIntegration/Algebra/Linear.lean#L38) · [`Noise.admissible_smul`](LevyIntegration/Algebra/Linear.lean#L43) · [`Noise.IsIntegral.smul`](LevyIntegration/Algebra/Linear.lean#L54) · [`Noise.mem_integrableFields`](LevyIntegration/Algebra/Linear.lean#L97) · [`Noise.mem_integrableFields_iff_daniell`](LevyIntegration/Algebra/Linear.lean#L100) · [`Noise.isIntegral_value`](LevyIntegration/Algebra/Linear.lean#L110) · [`Noise.isIntegral_integralLinear`](LevyIntegration/Algebra/Linear.lean#L129) · [`Noise.integralLinear_congr`](LevyIntegration/Algebra/Linear.lean#L133)
- **Definitions and types** · [`Noise.integrableFields`](LevyIntegration/Algebra/Linear.lean#L85) · [`Noise.value`](LevyIntegration/Algebra/Linear.lean#L106) · [`Noise.integralLinear`](LevyIntegration/Algebra/Linear.lean#L117)

**[Algebra.Integral](LevyIntegration/Algebra/Integral.lean)** — Restrictions to predictable regions, finite sums, dominated convergence and countable additivity in probability. [CK](#ref-ck)

- **Results** · [`Noise.PredictableRegion.iUnion`](LevyIntegration/Algebra/Integral.lean#L32) · [`Noise.predictableRegion_of_measurable`](LevyIntegration/Algebra/Integral.lean#L38) · [`Noise.PredictableRegion.indicator`](LevyIntegration/Algebra/Integral.lean#L47) · [`Noise.admissible_indicator_of_subset`](LevyIntegration/Algebra/Integral.lean#L51) · [`Noise.predictable_finset_sum`](LevyIntegration/Algebra/Integral.lean#L59) · [`Noise.integral_finset_sum`](LevyIntegration/Algebra/Integral.lean#L69) · [`Noise.IsIntegral.tendsto_of_dominated`](LevyIntegration/Algebra/Integral.lean#L82) · [`Noise.integral_countably_additive`](LevyIntegration/Algebra/Integral.lean#L133) · [`Noise.isIntegral_integralOn`](LevyIntegration/Algebra/Integral.lean#L153) · [`Noise.integralOn_iUnion`](LevyIntegration/Algebra/Integral.lean#L159)
- **Definitions and types** · [`Noise.PredictableRegion`](LevyIntegration/Algebra/Integral.lean#L27) · [`Noise.integralOn`](LevyIntegration/Algebra/Integral.lean#L148)
- **Private proofs** · [`Noise.partial_indicators`](LevyIntegration/Algebra/Integral.lean#L96)

**[Law.CountLaw](LevyIntegration/Law/CountLaw.lean)** — Characteristic functions of Poisson counts and joint laws for finite disjoint families. [E](#ref-e)

- **Results** · [`phase_zero`](LevyIntegration/Law/CountLaw.lean#L26) · [`norm_phase`](LevyIntegration/Law/CountLaw.lean#L28) · [`phase_continuous`](LevyIntegration/Law/CountLaw.lean#L31) · [`phase_add`](LevyIntegration/Law/CountLaw.lean#L33) · [`phase_sub`](LevyIntegration/Law/CountLaw.lean#L36) · [`phase_sum`](LevyIntegration/Law/CountLaw.lean#L41) · [`phase_poisson`](LevyIntegration/Law/CountLaw.lean#L45) · [`Noise.counts_measurable`](LevyIntegration/Law/CountLaw.lean#L61) · [`Noise.counts_law`](LevyIntegration/Law/CountLaw.lean#L65) · [`Noise.phase_counts`](LevyIntegration/Law/CountLaw.lean#L90)
- **Definitions and types** · [`phase`](LevyIntegration/Law/CountLaw.lean#L24) · [`Noise.counts`](LevyIntegration/Law/CountLaw.lean#L57)

**[Law.Window](LevyIntegration/Law/Window.lean)** — Characteristic functions on a finite-intensity window by simple approximation. [E](#ref-e)

- **Results** · [`phase_limit`](LevyIntegration/Law/Window.lean#L45) · [`Noise.phase_simple_window`](LevyIntegration/Law/Window.lean#L59) · [`Noise.simple_window_measurable`](LevyIntegration/Law/Window.lean#L78) · [`Noise.phase_window`](LevyIntegration/Law/Window.lean#L91)
- **Private proofs** · [`finite_window_sum`](LevyIntegration/Law/Window.lean#L24) · [`finite_window_phase`](LevyIntegration/Law/Window.lean#L33)

**[Law.JumpExponent](LevyIntegration/Law/JumpExponent.lean)** — Bounds and integrability of the compensated complex exponential, then removal of the cutoff.

- **Results** · [`jumpTerm_zero`](LevyIntegration/Law/JumpExponent.lean#L24) · [`measurable_jumpTerm`](LevyIntegration/Law/JumpExponent.lean#L26) · [`norm_jumpTerm_le`](LevyIntegration/Law/JumpExponent.lean#L30) · [`jumpTerm_integrable`](LevyIntegration/Law/JumpExponent.lean#L55) · [`activeMarks_measurable`](LevyIntegration/Law/JumpExponent.lean#L74) · [`activeMarks_finite`](LevyIntegration/Law/JumpExponent.lean#L77) · [`jumpTerm_limit`](LevyIntegration/Law/JumpExponent.lean#L87)
- **Definitions and types** · [`jumpTerm`](LevyIntegration/Law/JumpExponent.lean#L22) · [`activeMarks`](LevyIntegration/Law/JumpExponent.lean#L71)

**[Law.Deterministic](LevyIntegration/Law/Deterministic.lean)** — The characteristic function of a deterministic admissible integrand. [RR](#ref-rr)

- **Results** · [`Noise.IsIntegral.phase_deterministic`](LevyIntegration/Law/Deterministic.lean#L89)
- **Private proofs** · [`Noise.phase_window'`](LevyIntegration/Law/Deterministic.lean#L28) · [`Noise.phase_centered_window`](LevyIntegration/Law/Deterministic.lean#L53)

**[Law.Exponent](LevyIntegration/Law/Exponent.lean)** — The Lévy–Khintchine exponent for finite-volume basis values. [RR](#ref-rr) [E](#ref-e)

- **Results** · [`Noise.exponent_integrable`](LevyIntegration/Law/Exponent.lean#L26) · [`Noise.BasisValue.levy_khintchine`](LevyIntegration/Law/Exponent.lean#L30) · [`Noise.BasisValue.charFun`](LevyIntegration/Law/Exponent.lean#L58)
- **Definitions and types** · [`Noise.exponent`](LevyIntegration/Law/Exponent.lean#L23)

**[Law.Independence](LevyIntegration/Law/Independence.lean)** — Factorization and independence for deterministic functions with disjoint supports and for disjoint sets. [RR](#ref-rr)

- **Results** · [`Noise.IsIntegral.phase_sum_of_disjoint`](LevyIntegration/Law/Independence.lean#L38) · [`Noise.IsIntegral.iIndepFun`](LevyIntegration/Law/Independence.lean#L99) · [`Noise.BasisValue.iIndepFun`](LevyIntegration/Law/Independence.lean#L109)
- **Private proofs** · [`Noise.map_disjoint_sum`](LevyIntegration/Law/Independence.lean#L25) · [`Noise.independent_finite`](LevyIntegration/Law/Independence.lean#L70)

</details>

<details>
<summary><strong>8. Integral processes and stopping times</strong> · 13 modules · 47 public results · 12 private results</summary>

**[Process.Stopping](LevyIntegration/Process/Stopping.lean)** — Local admissibility, existence at every deterministic time, uniqueness at fixed times and locality.

- **Results** · [`Noise.Predictable.upTo`](LevyIntegration/Process/Stopping.lean#L28) · [`Noise.abs_indicator_le`](LevyIntegration/Process/Stopping.lean#L43) · [`Noise.admissible.locally`](LevyIntegration/Process/Stopping.lean#L47) · [`Noise.integral_process_exists`](LevyIntegration/Process/Stopping.lean#L54) · [`Noise.IsIntegralProcess.locally`](LevyIntegration/Process/Stopping.lean#L59) · [`Noise.IsIntegralProcess.unique`](LevyIntegration/Process/Stopping.lean#L62) · [`Noise.IsIntegral.locality`](LevyIntegration/Process/Stopping.lean#L69)
- **Definitions and types** · [`Noise.upTo`](LevyIntegration/Process/Stopping.lean#L25) · [`Noise.LocallyAdmissible`](LevyIntegration/Process/Stopping.lean#L39) · [`Noise.IsIntegralProcess`](LevyIntegration/Process/Stopping.lean#L51)

**[Process.Adapted](LevyIntegration/Process/Adapted.lean)** — Adapted approximants, integrals up to a time and integral processes.

- **Results** · [`Noise.Predictable.measurable_upTo`](LevyIntegration/Process/Adapted.lean#L27) · [`Noise.adapted_sum`](LevyIntegration/Process/Adapted.lean#L53) · [`Noise.Predictable.approx_adapted`](LevyIntegration/Process/Adapted.lean#L127) · [`Noise.IsIntegral.adapted_at`](LevyIntegration/Process/Adapted.lean#L152) · [`Noise.IsIntegralProcess.adapted`](LevyIntegration/Process/Adapted.lean#L165)
- **Private proofs** · [`Noise.mark_coordinate`](LevyIntegration/Process/Adapted.lean#L84) · [`Noise.adapted_sample`](LevyIntegration/Process/Adapted.lean#L95)

**[Process.Interval](LevyIntegration/Process/Interval.lean)** — Predictable stochastic intervals and the integral identity before a stopping time. [J](#ref-j)

- **Results** · [`Noise.predictable_stochastic_interval`](LevyIntegration/Process/Interval.lean#L23) · [`Noise.Predictable.stopAt`](LevyIntegration/Process/Interval.lean#L48) · [`Noise.LocallyAdmissible.stopAt`](LevyIntegration/Process/Interval.lean#L64) · [`Noise.upTo_stopAt`](LevyIntegration/Process/Interval.lean#L74) · [`Noise.IsIntegralProcess.before_stop`](LevyIntegration/Process/Interval.lean#L84)
- **Definitions and types** · [`Noise.stopAt`](LevyIntegration/Process/Interval.lean#L45)

**[Process.Approximation](LevyIntegration/Process/Approximation.lean)** — Capped times and decreasing finite-valued stopping-time approximations.

- **Results** · [`Noise.capTime_coe`](LevyIntegration/Process/Approximation.lean#L27) · [`Noise.capTime_le`](LevyIntegration/Process/Approximation.lean#L33) · [`Noise.capTime_mono`](LevyIntegration/Process/Approximation.lean#L36) · [`Noise.capTime_eq_measurable`](LevyIntegration/Process/Approximation.lean#L40) · [`Noise.le_upper`](LevyIntegration/Process/Approximation.lean#L56) · [`Noise.upper_antitone`](LevyIntegration/Process/Approximation.lean#L64) · [`Noise.upper_stopping`](LevyIntegration/Process/Approximation.lean#L67) · [`Noise.upper_finite`](LevyIntegration/Process/Approximation.lean#L93) · [`Noise.upper_tendsto`](LevyIntegration/Process/Approximation.lean#L111)
- **Definitions and types** · [`Noise.capTime`](LevyIntegration/Process/Approximation.lean#L25) · [`Noise.upper`](LevyIntegration/Process/Approximation.lean#L52)

**[Process.Integral](LevyIntegration/Process/Integral.lean)** — Passing from countably valued times to the stopped integral identity for right-continuous versions.

- **Results** · [`Noise.IsIntegralProcess.stopped_countable`](LevyIntegration/Process/Integral.lean#L24) · [`Noise.IsIntegralProcess.stopped_limit`](LevyIntegration/Process/Integral.lean#L77) · [`Noise.IsIntegralProcess.stopped`](LevyIntegration/Process/Integral.lean#L99)
- **Private proofs** · [`Noise.abs_cutoff_sub_le`](LevyIntegration/Process/Integral.lean#L42) · [`Noise.cutoff_sub_tendsto`](LevyIntegration/Process/Integral.lean#L51)

**[Process.StoppedValue](LevyIntegration/Process/StoppedValue.lean)** — The terminal identity at almost surely finite stopping times, including the bounded case. [ZBH](#ref-zbh)

- **Results** · [`Noise.upTo_stopAt_of_le`](LevyIntegration/Process/StoppedValue.lean#L23) · [`Noise.LocallyAdmissible.stopAt_finite`](LevyIntegration/Process/StoppedValue.lean#L41) · [`Noise.IsIntegralProcess.stoppedValue`](LevyIntegration/Process/StoppedValue.lean#L49) · [`Noise.IsIntegralProcess.stoppedValue_of_le`](LevyIntegration/Process/StoppedValue.lean#L67)
- **Private proofs** · [`Noise.cover_finite_time`](LevyIntegration/Process/StoppedValue.lean#L33)

**[Process.CutoffPaths](LevyIntegration/Process/CutoffPaths.lean)** — Almost sure càdlàg paths of the cutoff processes.

- **Results** · [`Noise.LocallyAdmissible.approx_cadlag`](LevyIntegration/Process/CutoffPaths.lean#L95) · [`Noise.LocallyAdmissible.approx_isCadlag`](LevyIntegration/Process/CutoffPaths.lean#L117)
- **Private proofs** · [`Noise.time_cadlag`](LevyIntegration/Process/CutoffPaths.lean#L23) · [`Noise.cutoff_cadlag`](LevyIntegration/Process/CutoffPaths.lean#L61)
- **Private definitions** · [`Noise.restrictTime`](LevyIntegration/Process/CutoffPaths.lean#L20)

**[Process.Maximal](LevyIntegration/Process/Maximal.lean)** — A maximal probability bound from stopped estimates on finite grids and right continuity.

- **Results** · [`Noise.maximal_lt`](LevyIntegration/Process/Maximal.lean#L77)
- **Private proofs** · [`Noise.crossing_time`](LevyIntegration/Process/Maximal.lean#L22)

**[Process.Tail](LevyIntegration/Process/Tail.lean)** — Vanishing probability of leaving the localization events.

- **Results** · [`Noise.level_compl_tendsto`](LevyIntegration/Process/Tail.lean#L25)

**[Process.StoppedGap](LevyIntegration/Process/StoppedGap.lean)** — A probability bound for differences of stopped approximants.

- **Results** · [`Noise.cutoff_tail`](LevyIntegration/Process/StoppedGap.lean#L47)
- **Private proofs** · [`Noise.cutoff_gap_mono`](LevyIntegration/Process/StoppedGap.lean#L23)

**[Process.Ucp](LevyIntegration/Process/Ucp.lean)** — The uniform Cauchy property in probability on every bounded time interval. See also [BN](#ref-bn).

- **Results** · [`Noise.LocallyAdmissible.cutoff_ucp`](LevyIntegration/Process/Ucp.lean#L32)
- **Private proofs** · [`Noise.eval_approx`](LevyIntegration/Process/Ucp.lean#L23)

**[Process.Uniform](LevyIntegration/Process/Uniform.lean)** — Extraction of a locally uniform subsequence and preservation of càdlàg paths.

- **Results** · [`exists_uniform_subseq`](LevyIntegration/Process/Uniform.lean#L58) · [`cadlag_of_local_uniform`](LevyIntegration/Process/Uniform.lean#L92)
- **Private proofs** · [`uniform_geometric_tail`](LevyIntegration/Process/Uniform.lean#L24) · [`strict_dominating`](LevyIntegration/Process/Uniform.lean#L47)

**[Process.Cadlag](LevyIntegration/Process/Cadlag.lean)** — Adapted càdlàg versions, indistinguishability and simultaneous-in-time stopping for each fixed stopping time.

- **Results** · [`Noise.IsIntegralProcess.indistinguishable`](LevyIntegration/Process/Cadlag.lean#L28) · [`Noise.LocallyAdmissible.exists_cadlag_limit`](LevyIntegration/Process/Cadlag.lean#L45) · [`Noise.rightContinuous_capTime`](LevyIntegration/Process/Cadlag.lean#L83) · [`Noise.IsIntegralProcess.stopped_indistinguishable`](LevyIntegration/Process/Cadlag.lean#L104) · [`Noise.LocallyAdmissible.exists_cadlag`](LevyIntegration/Process/Cadlag.lean#L116) · [`Noise.LocallyAdmissible.exists_cadlag_stopped`](LevyIntegration/Process/Cadlag.lean#L122)

</details>

<details>
<summary><strong>9. Finite variance and white noise</strong> · 12 modules · 59 public results · 29 private results</summary>

**[Variance.Exact](LevyIntegration/Variance/Exact.lean)** — Exact compensated Poisson isometry for square-integrable predictable marked inputs. [E](#ref-e)

- **Results** · [`Noise.CompensatedL2.energy_eq`](LevyIntegration/Variance/Exact.lean#L180)
- **Private proofs** · [`Noise.slice_predictable`](LevyIntegration/Variance/Exact.lean#L31) · [`Noise.slice_first`](LevyIntegration/Variance/Exact.lean#L45) · [`Noise.slice_isometry`](LevyIntegration/Variance/Exact.lean#L64) · [`Noise.approx_marks`](LevyIntegration/Variance/Exact.lean#L91) · [`Noise.root_two`](LevyIntegration/Variance/Exact.lean#L145) · [`Noise.norm_triang`](LevyIntegration/Variance/Exact.lean#L151) · [`Noise.norm_limit_le`](LevyIntegration/Variance/Exact.lean#L156) · [`Noise.sq_limit_norm`](LevyIntegration/Variance/Exact.lean#L170)
- **Private definitions** · [`Noise.slice`](LevyIntegration/Variance/Exact.lean#L28)

**[Variance.Mean](LevyIntegration/Variance/Mean.lean)** — Square integrability and mean zero of the compensated limit. [E](#ref-e)

- **Results** · [`Noise.centered_mean`](LevyIntegration/Variance/Mean.lean#L52) · [`Noise.CompensatedL2.memLp_two`](LevyIntegration/Variance/Mean.lean#L66) · [`Noise.CompensatedL2.integrable`](LevyIntegration/Variance/Mean.lean#L72) · [`Noise.CompensatedL2.mean_zero`](LevyIntegration/Variance/Mean.lean#L77)
- **Private proofs** · [`Noise.expected_mark_integral`](LevyIntegration/Variance/Mean.lean#L24)

**[Variance.Energy](LevyIntegration/Variance/Energy.lean)** — The centered finite-variance hypothesis and factorization of the marked energy. [BJ](#ref-bj)

- **Results** · [`Noise.mark_energy`](LevyIntegration/Variance/Energy.lean#L37) · [`Noise.jump_energy_path`](LevyIntegration/Variance/Energy.lean#L44) · [`Noise.jump_energy`](LevyIntegration/Variance/Energy.lean#L54) · [`Noise.White.finite_energy`](LevyIntegration/Variance/Energy.lean#L61)
- **Definitions and types** · [`Noise.variance`](LevyIntegration/Variance/Energy.lean#L25) · [`Noise.White`](LevyIntegration/Variance/Energy.lean#L29) · [`Noise.fieldEnergy`](LevyIntegration/Variance/Energy.lean#L34)

**[Variance.Centering](LevyIntegration/Variance/Centering.lean)** — Large-jump centering, drift identities, admissibility and cancellation of the local drift at p = 2 for the full jump product.

- **Results** · [`Noise.White.tail_integrable`](LevyIntegration/Variance/Centering.lean#L27) · [`Noise.White.drift_base`](LevyIntegration/Variance/Centering.lean#L37) · [`Noise.White.drift_eq`](LevyIntegration/Variance/Centering.lean#L50) · [`Noise.White.characteristic_le`](LevyIntegration/Variance/Centering.lean#L63) · [`Noise.White.admissible_of_path`](LevyIntegration/Variance/Centering.lean#L80) · [`Noise.White.admissible`](LevyIntegration/Variance/Centering.lean#L90) · [`Noise.White.localDrift_zero`](LevyIntegration/Variance/Centering.lean#L95)

**[Variance.White](LevyIntegration/Variance/White.lean)** — Equivalence of the general, Daniell and compensated white integrals. [B](#ref-b) [BJ](#ref-bj)

- **Results** · [`Noise.White.approx_eq`](LevyIntegration/Variance/White.lean#L37) · [`Noise.CompensatedL2.congr_right`](LevyIntegration/Variance/White.lean#L54) · [`Noise.White.integral_iff`](LevyIntegration/Variance/White.lean#L65) · [`Noise.White.extension_iff`](LevyIntegration/Variance/White.lean#L80) · [`Noise.White.exists_integral`](LevyIntegration/Variance/White.lean#L86)
- **Private proofs** · [`Noise.retained_adjust`](LevyIntegration/Variance/White.lean#L26)

**[Variance.Covariance](LevyIntegration/Variance/Covariance.lean)** — Finite-energy criteria, the exact second moment and mixed covariance for predictable integrands. [BJ](#ref-bj)

- **Results** · [`Noise.fieldEnergy_prod`](LevyIntegration/Variance/Covariance.lean#L28) · [`Noise.fieldEnergy_ne_top_iff`](LevyIntegration/Variance/Covariance.lean#L32) · [`Noise.White.energy_eq`](LevyIntegration/Variance/Covariance.lean#L64) · [`Noise.White.memLp`](LevyIntegration/Variance/Covariance.lean#L70) · [`Noise.White.second_moment`](LevyIntegration/Variance/Covariance.lean#L75) · [`Noise.White.covariance`](LevyIntegration/Variance/Covariance.lean#L84)
- **Private proofs** · [`Noise.integral_square`](LevyIntegration/Variance/Covariance.lean#L39) · [`Noise.polarize`](LevyIntegration/Variance/Covariance.lean#L49)

**[Variance.Test](LevyIntegration/Variance/Test.lean)** — Deterministic space-time functions, spatial tests and indicator covariances. [B](#ref-b) [BJ](#ref-bj)

- **Results** · [`Noise.deterministic_energy_eq`](LevyIntegration/Variance/Test.lean#L26) · [`Noise.deterministic_energy`](LevyIntegration/Variance/Test.lean#L30) · [`Noise.White.deterministic_covariance`](LevyIntegration/Variance/Test.lean#L39) · [`Noise.testField_predictable`](LevyIntegration/Variance/Test.lean#L52) · [`Noise.testField_energy`](LevyIntegration/Variance/Test.lean#L95) · [`Noise.White.test_process_exists`](LevyIntegration/Variance/Test.lean#L100) · [`Noise.White.test_covariance`](LevyIntegration/Variance/Test.lean#L126) · [`Noise.White.test_variance`](LevyIntegration/Variance/Test.lean#L137) · [`Noise.White.indicator_covariance`](LevyIntegration/Variance/Test.lean#L143) · [`Noise.White.basis_covariance`](LevyIntegration/Variance/Test.lean#L164)
- **Definitions and types** · [`Noise.testField`](LevyIntegration/Variance/Test.lean#L50)
- **Private proofs** · [`Noise.timed_meas`](LevyIntegration/Variance/Test.lean#L59) · [`Noise.timed_test`](LevyIntegration/Variance/Test.lean#L64) · [`Noise.timed_energy`](LevyIntegration/Variance/Test.lean#L70) · [`Noise.timed_mem`](LevyIntegration/Variance/Test.lean#L85) · [`Noise.timed_product`](LevyIntegration/Variance/Test.lean#L105)
- **Private definitions** · [`Noise.timed`](LevyIntegration/Variance/Test.lean#L56)

**[Variance.Operator](LevyIntegration/Variance/Operator.lean)** — Continuous linear integration on predictable square-integrable classes and its exact norm scaling.

- **Results** · [`Noise.White.l2_exists`](LevyIntegration/Variance/Operator.lean#L40) · [`Noise.White.l2_norm`](LevyIntegration/Variance/Operator.lean#L76) · [`Noise.White.integralL2_eq`](LevyIntegration/Variance/Operator.lean#L93) · [`Noise.White.norm_integralL2`](LevyIntegration/Variance/Operator.lean#L98)
- **Definitions and types** · [`Noise.predictableL2`](LevyIntegration/Variance/Operator.lean#L25) · [`Noise.White.l2Map`](LevyIntegration/Variance/Operator.lean#L52) · [`Noise.White.integralL2`](LevyIntegration/Variance/Operator.lean#L90)
- **Private proofs** · [`Noise.l2_energy`](LevyIntegration/Variance/Operator.lean#L35) · [`Noise.norm_sq_real`](LevyIntegration/Variance/Operator.lean#L71)

**[Variance.Martingale](LevyIntegration/Variance/Martingale.lean)** — Increment identities, the martingale property, integrated variance and the compensated square. [W](#ref-w)

- **Results** · [`Noise.White.mean_zero`](LevyIntegration/Variance/Martingale.lean#L31) · [`Noise.White.locally_admissible`](LevyIntegration/Variance/Martingale.lean#L35) · [`Noise.White.memLp_process`](LevyIntegration/Variance/Martingale.lean#L39) · [`Noise.White.setIntegral_increment`](LevyIntegration/Variance/Martingale.lean#L95) · [`Noise.White.increment_isometry`](LevyIntegration/Variance/Martingale.lean#L106) · [`Noise.White.martingale`](LevyIntegration/Variance/Martingale.lean#L138) · [`Noise.White.exists_martingale`](LevyIntegration/Variance/Martingale.lean#L154) · [`Noise.Predictable.varianceProcess_adapted`](LevyIntegration/Variance/Martingale.lean#L163) · [`Noise.LocallySquareIntegrable.memLp_two`](LevyIntegration/Variance/Martingale.lean#L170) · [`Noise.varianceProcess_integrable`](LevyIntegration/Variance/Martingale.lean#L175) · [`Noise.White.setIntegral_square`](LevyIntegration/Variance/Martingale.lean#L202) · [`Noise.White.square_martingale`](LevyIntegration/Variance/Martingale.lean#L237)
- **Definitions and types** · [`Noise.LocallySquareIntegrable`](LevyIntegration/Variance/Martingale.lean#L28) · [`Noise.varianceProcess`](LevyIntegration/Variance/Martingale.lean#L160)
- **Private proofs** · [`Noise.predictable_test`](LevyIntegration/Variance/Martingale.lean#L47) · [`Noise.test_energy`](LevyIntegration/Variance/Martingale.lean#L57) · [`Noise.masked_increment`](LevyIntegration/Variance/Martingale.lean#L65) · [`Noise.indicatorSq_integrable`](LevyIntegration/Variance/Martingale.lean#L184) · [`Noise.integral_varianceProcess`](LevyIntegration/Variance/Martingale.lean#L189)
- **Private definitions** · [`Noise.testField`](LevyIntegration/Variance/Martingale.lean#L44) · [`Noise.indicatorSq`](LevyIntegration/Variance/Martingale.lean#L181)

**[Variance.Bracket](LevyIntegration/Variance/Bracket.lean)** — Predictability of the integrated variance and almost sure continuity and monotonicity of its paths.

- **Results** · [`Noise.varianceProcess_paths`](LevyIntegration/Variance/Bracket.lean#L56) · [`Noise.Predictable.varianceProcess_predictable`](LevyIntegration/Variance/Bracket.lean#L146)
- **Private proofs** · [`Noise.square_mono`](LevyIntegration/Variance/Bracket.lean#L27) · [`Noise.square_limit`](LevyIntegration/Variance/Bracket.lean#L37) · [`Noise.squareWeight_past`](LevyIntegration/Variance/Bracket.lean#L92) · [`Noise.squareWeight_meas`](LevyIntegration/Variance/Bracket.lean#L109) · [`Noise.squareWeight_predictable`](LevyIntegration/Variance/Bracket.lean#L116)
- **Private definitions** · [`Noise.squareWeight`](LevyIntegration/Variance/Bracket.lean#L89)

**[Variance.Process](LevyIntegration/Variance/Process.lean)** — Càdlàg square-integrable martingale versions for local fields and tests. [B](#ref-b)

- **Results** · [`Noise.White.cadlag_martingale`](LevyIntegration/Variance/Process.lean#L24) · [`Noise.White.test_cadlag`](LevyIntegration/Variance/Process.lean#L35)

**[Variance.Extension](LevyIntegration/Variance/Extension.lean)** — Extension of a continuous linear map with a fixed norm scaling to the closure of a subspace.

- **Results** · [`extendIntegral_apply`](LevyIntegration/Variance/Extension.lean#L28) · [`norm_extendIntegral`](LevyIntegration/Variance/Extension.lean#L36)
- **Definitions and types** · [`extendIntegral`](LevyIntegration/Variance/Extension.lean#L24)

</details>

<details>
<summary><strong>10. Spatially colored noise</strong> · 7 modules · 63 public results · 3 private results</summary>

**[Variance.Colored.Convolution](LevyIntegration/Variance/Colored/Convolution.lean)** — Spatial convolution, measurability, predictability and algebra under the convolution hypotheses. [B](#ref-b) [BJ](#ref-bj)

- **Results** · [`spatial_measurable`](LevyIntegration/Variance/Colored/Convolution.lean#L37) · [`Noise.Predictable.color`](LevyIntegration/Variance/Colored/Convolution.lean#L46) · [`color_indicator`](LevyIntegration/Variance/Colored/Convolution.lean#L64) · [`color_smul`](LevyIntegration/Variance/Colored/Convolution.lean#L71) · [`Convolvable.sub`](LevyIntegration/Variance/Colored/Convolution.lean#L76) · [`Convolvable.color_sub`](LevyIntegration/Variance/Colored/Convolution.lean#L82)
- **Definitions and types** · [`spatial`](LevyIntegration/Variance/Colored/Convolution.lean#L25) · [`color`](LevyIntegration/Variance/Colored/Convolution.lean#L29) · [`Convolvable`](LevyIntegration/Variance/Colored/Convolution.lean#L33)

**[Variance.Colored.Basic](LevyIntegration/Variance/Colored/Basic.lean)** — Physical domain, compensated and Daniell equivalences, uniqueness, covariance and the difference isometry. [BJ](#ref-bj)

- **Results** · [`Noise.ColorDomain.transformed`](LevyIntegration/Variance/Colored/Basic.lean#L34) · [`Noise.White.exists_colored`](LevyIntegration/Variance/Colored/Basic.lean#L44) · [`Noise.White.colored_iff_compensated`](LevyIntegration/Variance/Colored/Basic.lean#L49) · [`Noise.White.colored_iff_daniell`](LevyIntegration/Variance/Colored/Basic.lean#L54) · [`Noise.ColoredIntegral.unique`](LevyIntegration/Variance/Colored/Basic.lean#L59) · [`Noise.ColoredIntegral.mean_zero`](LevyIntegration/Variance/Colored/Basic.lean#L63) · [`Noise.ColoredIntegral.memLp`](LevyIntegration/Variance/Colored/Basic.lean#L67) · [`Noise.ColoredIntegral.isometry`](LevyIntegration/Variance/Colored/Basic.lean#L70) · [`Noise.ColoredIntegral.covariance`](LevyIntegration/Variance/Colored/Basic.lean#L75) · [`Noise.ColorDomain.sub`](LevyIntegration/Variance/Colored/Basic.lean#L81) · [`Noise.ColoredIntegral.sub`](LevyIntegration/Variance/Colored/Basic.lean#L90) · [`Noise.ColoredIntegral.difference_isometry`](LevyIntegration/Variance/Colored/Basic.lean#L100)
- **Definitions and types** · [`Noise.ColorDomain`](LevyIntegration/Variance/Colored/Basic.lean#L28) · [`Noise.ColoredIntegral`](LevyIntegration/Variance/Colored/Basic.lean#L38)

**[Variance.Colored.Test](LevyIntegration/Variance/Colored/Test.lean)** — Spatial tests, commutation with time restrictions and stopping, and mixed covariance. [BJ](#ref-bj)

- **Results** · [`Noise.ColorTest.transformed`](LevyIntegration/Variance/Colored/Test.lean#L32) · [`Noise.color_upTo`](LevyIntegration/Variance/Colored/Test.lean#L36) · [`Noise.color_stopAt`](LevyIntegration/Variance/Colored/Test.lean#L41) · [`Noise.color_testField`](LevyIntegration/Variance/Colored/Test.lean#L46) · [`Noise.ColorTest.domain`](LevyIntegration/Variance/Colored/Test.lean#L49) · [`Noise.White.colorValue_exists`](LevyIntegration/Variance/Colored/Test.lean#L66) · [`Noise.ColorValue.integral`](LevyIntegration/Variance/Colored/Test.lean#L71) · [`Noise.ColorValue.covariance`](LevyIntegration/Variance/Colored/Test.lean#L77)
- **Definitions and types** · [`Noise.ColorTest`](LevyIntegration/Variance/Colored/Test.lean#L26) · [`Noise.ColorValue`](LevyIntegration/Variance/Colored/Test.lean#L63)

**[Variance.Colored.Kernel](LevyIntegration/Variance/Colored/Kernel.lean)** — Kernel symmetry, sufficient Fubini conditions and the double-integral covariance formula. [BJ](#ref-bj)

- **Results** · [`covarianceKernel_measurable`](LevyIntegration/Variance/Colored/Kernel.lean#L28) · [`covarianceKernel_integrable`](LevyIntegration/Variance/Colored/Kernel.lean#L35) · [`covarianceKernel_sub`](LevyIntegration/Variance/Colored/Kernel.lean#L40) · [`covarianceKernel_neg`](LevyIntegration/Variance/Colored/Kernel.lean#L46) · [`ColorFubini.of_abs_square`](LevyIntegration/Variance/Colored/Kernel.lean#L60) · [`ColorFubini.of_nonneg`](LevyIntegration/Variance/Colored/Kernel.lean#L83) · [`ColorFubini.integrable`](LevyIntegration/Variance/Colored/Kernel.lean#L96) · [`ColorFubini.inner`](LevyIntegration/Variance/Colored/Kernel.lean#L102) · [`Noise.ColorValue.kernel_covariance`](LevyIntegration/Variance/Colored/Kernel.lean#L120)
- **Definitions and types** · [`covarianceKernel`](LevyIntegration/Variance/Colored/Kernel.lean#L25) · [`ColorFubini`](LevyIntegration/Variance/Colored/Kernel.lean#L55)
- **Private proofs** · [`shift_product`](LevyIntegration/Variance/Colored/Kernel.lean#L90)

**[Variance.Colored.Examples](LevyIntegration/Variance/Colored/Examples.lean)** — Both endpoint Young bounds and the resulting test and indicator classes. [G](#ref-g)

- **Results** · [`spatial_young`](LevyIntegration/Variance/Colored/Examples.lean#L82) · [`spatial_comm`](LevyIntegration/Variance/Colored/Examples.lean#L111) · [`spatial_young_left`](LevyIntegration/Variance/Colored/Examples.lean#L118) · [`Noise.ColorTest.of_integrable`](LevyIntegration/Variance/Colored/Examples.lean#L132) · [`Noise.ColorTest.indicator`](LevyIntegration/Variance/Colored/Examples.lean#L138) · [`Noise.ColorTest.of_integrable_kernel`](LevyIntegration/Variance/Colored/Examples.lean#L145) · [`Noise.ColorTest.indicator_of_integrable_kernel`](LevyIntegration/Variance/Colored/Examples.lean#L151)
- **Private proofs** · [`weighted_square_integrable`](LevyIntegration/Variance/Colored/Examples.lean#L24) · [`weighted_cauchy`](LevyIntegration/Variance/Colored/Examples.lean#L39)

**[Variance.Colored.Completion](LevyIntegration/Variance/Colored/Completion.lean)** — The transformed span and its closure, norm scaling and independence of the approximating sequence.

- **Results** · [`Noise.ColorDomain.smul`](LevyIntegration/Variance/Colored/Completion.lean#L26) · [`Noise.ColoredIntegral.smul`](LevyIntegration/Variance/Colored/Completion.lean#L36) · [`Noise.ColoredIntegral.add`](LevyIntegration/Variance/Colored/Completion.lean#L42) · [`Noise.ColorDomain.coe_transformL2`](LevyIntegration/Variance/Colored/Completion.lean#L51) · [`Noise.ColorDomain.mem_colorSpan`](LevyIntegration/Variance/Colored/Completion.lean#L60) · [`Noise.colorSpan_le`](LevyIntegration/Variance/Colored/Completion.lean#L64) · [`Noise.White.norm_coloredL2`](LevyIntegration/Variance/Colored/Completion.lean#L87) · [`Noise.White.coloredL2_eq`](LevyIntegration/Variance/Colored/Completion.lean#L94) · [`Noise.White.coloredL2_limit`](LevyIntegration/Variance/Colored/Completion.lean#L104)
- **Definitions and types** · [`Noise.ColorDomain.transformL2`](LevyIntegration/Variance/Colored/Completion.lean#L47) · [`Noise.colorSpan`](LevyIntegration/Variance/Colored/Completion.lean#L57) · [`Noise.colorSpace`](LevyIntegration/Variance/Colored/Completion.lean#L71) · [`Noise.ColorDomain.toColorSpace`](LevyIntegration/Variance/Colored/Completion.lean#L74) · [`Noise.White.onColorSpan`](LevyIntegration/Variance/Colored/Completion.lean#L77) · [`Noise.White.coloredL2`](LevyIntegration/Variance/Colored/Completion.lean#L83)

**[Variance.Colored.Process](LevyIntegration/Variance/Colored/Process.lean)** — Local domains, càdlàg martingales, compensated squares, stopping and terminal values.

- **Results** · [`Noise.LocalColorDomain.transformed`](LevyIntegration/Variance/Colored/Process.lean#L31) · [`Noise.LocalColorDomain.restrict`](LevyIntegration/Variance/Colored/Process.lean#L34) · [`Noise.LocalColorDomain.stopped`](LevyIntegration/Variance/Colored/Process.lean#L44) · [`Noise.ColoredProcess.at_time`](LevyIntegration/Variance/Colored/Process.lean#L69) · [`Noise.ColoredProcess.martingale`](LevyIntegration/Variance/Colored/Process.lean#L75) · [`Noise.ColoredProcess.square_martingale`](LevyIntegration/Variance/Colored/Process.lean#L79) · [`Noise.ColoredProcess.stopped`](LevyIntegration/Variance/Colored/Process.lean#L83) · [`Noise.White.colored_process_exists`](LevyIntegration/Variance/Colored/Process.lean#L90) · [`Noise.White.colored_cadlag`](LevyIntegration/Variance/Colored/Process.lean#L97) · [`Noise.ColoredProcess.stopped_indistinguishable`](LevyIntegration/Variance/Colored/Process.lean#L108) · [`Noise.White.colorTest_cadlag`](LevyIntegration/Variance/Colored/Process.lean#L118) · [`Noise.ColoredProcess.stoppedValue`](LevyIntegration/Variance/Colored/Process.lean#L126)
- **Definitions and types** · [`Noise.LocalColorDomain`](LevyIntegration/Variance/Colored/Process.lean#L25) · [`Noise.ColoredProcess`](LevyIntegration/Variance/Colored/Process.lean#L63)

</details>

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

### White and colored noise

<a name="ref-b"></a>

**B** · **Raluca M. Balan** (2015). [*Integration with respect to Lévy colored noise, with applications to SPDEs*](https://doi.org/10.1080/17442508.2014.956103). *Stochastics* **87**(3), 363–381. [arXiv:1307.8426v1](https://arxiv.org/pdf/1307.8426v1), §2, (4)–(8), Lemma 2.4(b) and Corollary 2.6 for white integration, and Remarks 3.4–3.5 for the convolution construction.

<a name="ref-bj"></a>

**BJ** · **Raluca M. Balan and Juan J. Jiménez** (2026). [*Moment estimates for solutions of SPDEs with Lévy colored noise*](https://doi.org/10.1007/s40072-026-00412-4). *Stochastics and Partial Differential Equations: Analysis and Computations* **14**, 1910–1969. [arXiv:2504.21648v2](https://arxiv.org/pdf/2504.21648v2), (2)–(3), (15)–(16), (19)–(20), (28), (32), (35)–(38), Lemma 3.1 and Appendix A, Lemma A.2. The comparison concerns real-valued second moments and the integral representations. Higher-moment estimates from the paper are outside this formalization.

<a name="ref-w"></a>

**W** · **John B. Walsh** (1986). [*An introduction to stochastic partial differential equations*](https://doi.org/10.1007/BFb0074920). In *École d’Été de Probabilités de Saint-Flour XIV – 1984*, Lecture Notes in Mathematics **1180**, 265–439. See §2, Theorem 2.5, (2.10), (2.12) and the argument at (2.14) on covariation and second moments.

<a name="ref-g"></a>

**G** · **Loukas Grafakos** (2014). [*Classical Fourier Analysis*](https://doi.org/10.1007/978-1-4939-1194-3), 3rd ed., Graduate Texts in Mathematics **249**, Springer. Theorem 1.2.12, (1.2.14), p. 22, gives William Henry Young’s convolution inequality. The library uses its two $L^1$–$L^2$ cases.

### Citing the formalization

**Juan J. Jiménez.** *Lévy integration in Lean*. Lean 4 software. Version 1.0.0 is archived under DOI [10.5281/zenodo.25430055](https://doi.org/10.5281/zenodo.25430055). Include the release or commit used, as requested in [CITATION.cff](CITATION.cff). Please cite the underlying mathematical sources above for the results you use.

### Acknowledgments

Juan J. Jiménez guided the mathematical formalization, with assistance from Astra 6.3.

I acknowledge the use of [stablePAM-lean v1.0.1](https://github.com/JuanJimenez961/stablePAM-lean/releases/tag/v1.0.1) by Juan J. Jiménez and Barkat Mian, archived on Zenodo under DOI [10.5281/zenodo.25112976](https://doi.org/10.5281/zenodo.25112976). The [companion paper](https://arxiv.org/abs/2612.19663) has DOI [10.48550/arXiv.2612.19663](https://doi.org/10.48550/arXiv.2612.19663).

I used Le Chen’s [lean-pkg](https://github.com/lean-pkg/lean-pkg) to validate the build and axiom receipt described [above](#audit-with-lean-pkg). The Zenodo DOI for all versions is [10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098).

The formalization builds on [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4). Credit for the proof assistant, the mathematical foundations used here and the supporting tactics goes to their contributors.

### Missing references or credits

If you believe your work should be cited for a result formalized here, please email me at [jjuanjose719@gmail.com](mailto:jjuanjose719@gmail.com) with the result and the relevant reference. I’ll be happy to review it and update the list as appropriate.
