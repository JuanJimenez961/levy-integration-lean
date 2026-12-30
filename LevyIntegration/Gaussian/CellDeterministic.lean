module

public import LevyIntegration.Gaussian.Scattering
public import LevyIntegration.CellSums

@[expose] public section

/-! # Quadratic covariation on deterministic space-time partitions

On disjoint cells the Gaussian integrals are independent. Gaussian
scaling bounds the variance of a sum of squares by a constant times
mesh times volume. Polarization yields the L¹ limit for two sets.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {D A B : Set (ST d)}

private def fourth := ∫ x : ℝ, (x ^ 2)^2 ∂gaussianReal 0 1

private theorem fourth_nonneg : 0 ≤ fourth := integral_nonneg fun _ => sq_nonneg _

private theorem fourth_gaussian {Z : Ω → ℝ} (hm : AEMeasurable Z P)
    {v : ℝ} (hv : 0 ≤ v) (h : P.map Z = gaussianReal 0 v.toNNReal) :
    MemLp (fun ω => Z ω ^ 2) 2 P ∧
    (∫ ω, (Z ω ^ 2)^2 ∂P) = fourth * v ^ 2 := by
  have h4 : MemLp Z (↑(4:ℕ)) P := by
    have ht : MemLp id (↑(4:ℕ)) (P.map Z) := by
      rw [h]
      exact memLp_id_gaussianReal' _ (by simp)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm).mp ht
  constructor
  · apply (memLp_two_iff_integrable_sq (hm.pow_const (2:ℕ)).aestronglyMeasurable).mpr
    have hi := h4.integrable_norm_pow (by decide)
    convert hi using 1
    funext ω
    rw [Real.norm_eq_abs, ← pow_mul, Even.pow_abs (by decide : Even 4)]
  · have hs : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v.toNNReal := by
      rw [gaussianReal_map_const_mul,mul_zero,mul_one]
      congr 1
      exact NNReal.eq ((Real.sq_sqrt hv).trans (Real.coe_toNNReal _ hv).symm)
    rw [← integral_map hm (f := fun x : ℝ => (x ^ 2)^2) (by fun_prop),h,← hs,
      integral_map (by fun_prop) (by fun_prop)]
    simp_rw [mul_pow,Real.sq_sqrt hv]
    rw [integral_const_mul,mul_comm]
    rfl

private theorem dev_le [IsProbabilityMeasure P] {Z : Ω → ℝ} (hm : MemLp Z 2 P) :
    (∫ ω, |Z ω - ∫ x, Z x ∂P| ∂P) ≤ Real.sqrt (ProbabilityTheory.variance Z P) := by
  have hz : MemLp (fun ω => |Z ω - ∫ x, Z x ∂P|) 2 P :=
    (hm.sub (memLp_const _)).abs
  have h := variance_nonneg
    (X := fun ω => |Z ω - ∫ x, Z x ∂P|) (μ := P)
  rw [variance_eq_sub hz] at h
  simp only [Pi.pow_apply,sq_abs] at h
  rw [variance_eq_integral hm.aestronglyMeasurable.aemeasurable]
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

private theorem sq_bound {n : ℕ} (C : CellPartition D n)
    (hf : base d D ≠ ∞) {δ : ℝ} (hc : ∀ i, (base d).real (C.cell i) ≤ δ)
    {f : Fin n → ST d → ℝ} {X : Fin n → Ω → ℝ}
    (hi : ∀ i, W.Integral (deterministic (f i)) (X i)) (hm : ∀ i, Measurable (f i))
    (hb : ∀ i z, |f i z| ≤ 1) (hs : ∀ i z, z ∉ C.cell i → f i z = 0) :
    (∫ ω, |(∑ i, (X i ω)^2) - ∫ w, ∑ i, (X i w)^2 ∂P| ∂P) ≤
      Real.sqrt (fourth * δ * (base d).real D) := by
  let _ := ξ.isProbability
  let V := fun i => ∫ z, f i z ^ 2 ∂base d
  let Z := fun i ω => X i ω ^ 2
  have hn i : 0 ≤ V i := integral_nonneg fun _ => sq_nonneg _
  have hp i := fourth_gaussian (hi i).memLp.aestronglyMeasurable.aemeasurable
    (hn i) ((hi i).gaussian (hm i))
  have hZ i : MemLp (Z i) 2 P := (hp i).1
  have hi' : iIndepFun X P := by
    refine Integral.iIndepFun hi hm fun i j hij z => ?_
    by_cases h : z ∈ C.cell i
    · exact Or.inr (hs j z (disjoint_left.mp (C.disj hij) h))
    · exact Or.inl (hs i z h)
  have hiZ : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) P := fun i j hij =>
    (hi'.indepFun hij).comp (show Measurable (fun x : ℝ => x ^ 2) by fun_prop)
      (show Measurable (fun x : ℝ => x ^ 2) by fun_prop)
  have hfin i := ne_top_of_le_ne_top hf (measure_mono (C.sub i))
  have hv i : V i ≤ (base d).real (C.cell i) := by
    have he : Integrable ((C.cell i).indicator (fun _ => (1:ℝ))) (base d) :=
      (integrableOn_const (hfin i)).integrable_indicator (C.meas i)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) he
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · by_cases h : z ∈ C.cell i
      · rw [indicator_of_mem h]
        rw [← sq_abs]
        nlinarith [hb i z,abs_nonneg (f i z)]
      · simp [h,hs i z h]
    · rw [integral_indicator_const _ (C.meas i),smul_eq_mul,mul_one]
  have hvar i : ProbabilityTheory.variance (Z i) P ≤ fourth * δ * (base d).real (C.cell i) := by
    refine (variance_le_expectation_sq (hZ i).aestronglyMeasurable).trans ?_
    change (∫ ω, (X i ω ^ 2)^2 ∂P) ≤ _
    rw [(hp i).2,mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((hv i).trans (hc i)) (hv i)
      (hn i) ((hn i).trans ((hv i).trans (hc i)))) fourth_nonneg
  have hvsum := IndepFun.variance_sum (X := Z) (s := Finset.univ)
    (fun i _ => hZ i) (fun i _ j _ hij => hiZ i j hij)
  have hZsum := memLp_finsetSum' Finset.univ (fun i _ => hZ i)
  have he := (dev_le hZsum).trans (Real.sqrt_le_sqrt
    (hvsum.trans_le (Finset.sum_le_sum fun i _ => hvar i)))
  rw [← Finset.mul_sum] at he
  have hsum : (∑ i, (base d).real (C.cell i)) = (base d).real D := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ => hfin i),C.sum_measure]
  simpa only [hsum,Finset.sum_apply,Z] using he


private theorem dev_product [IsProbabilityMeasure P] {F G H R : Ω → ℝ}
    (hf : Integrable F P) (hg : Integrable G P) (hh : Integrable H P)
    (hr : Integrable R P) (he : ∀ ω, F ω + G ω - H ω = 2 * R ω) :
    (∫ ω, |R ω - ∫ w, R w ∂P| ∂P) ≤
      (∫ ω, |F ω - ∫ w, F w ∂P| ∂P) + (∫ ω, |G ω - ∫ w, G w ∂P| ∂P) +
        (∫ ω, |H ω - ∫ w, H w ∂P| ∂P) := by
  have h : (∫ ω, F ω + G ω - H ω ∂P) = (∫ ω, 2 * R ω ∂P) := by simp_rw [he]
  have hfg : Integrable (fun ω => F ω + G ω) P := hf.add hg
  rw [integral_sub hfg hh,integral_add hf hg,integral_const_mul] at h
  have hi {u : Ω → ℝ} (hu : Integrable u P) :
      Integrable (fun ω => |u ω - ∫ w, u w ∂P|) P :=
    (hu.sub (integrable_const _)).abs
  rw [← integral_add (hi hf) (hi hg),← integral_add
    (show Integrable (fun ω => |F ω - ∫ w, F w ∂P| + |G ω - ∫ w, G w ∂P|) P from
      (hi hf).add (hi hg)) (hi hh)]
  apply integral_mono (hi hr) (((hi hf).add (hi hg)).add (hi hh))
  intro ω
  have hl : |2 * (R ω - ∫ w, R w ∂P)| ≤ |F ω - ∫ w, F w ∂P| +
      |G ω - ∫ w, G w ∂P| + |H ω - ∫ w, H w ∂P| := by
    rw [mul_sub,← he,← h,show F ω + G ω - H ω -
      ((∫ w, F w ∂P) + (∫ w, G w ∂P) - ∫ w, H w ∂P) =
      (F ω - ∫ w, F w ∂P) + (G ω - ∫ w, G w ∂P) - (H ω - ∫ w, H w ∂P) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hl
  exact (show |R ω - ∫ w, R w ∂P| ≤ 2 * |R ω - ∫ w, R w ∂P| by
    linarith [abs_nonneg (R ω - ∫ w, R w ∂P)]).trans hl

private theorem cell_mean {n : ℕ} (C : CellPartition D n) (hf : base d D ≠ ∞)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (haD : A ⊆ D)
    {X Y : Fin n → Ω → ℝ}
    (hx : ∀ i, W.Integral (deterministic ((A ∩ C.cell i).indicator 1)) (X i))
    (hy : ∀ i, W.Integral (deterministic ((B ∩ C.cell i).indicator 1)) (Y i)) :
    (∫ ω, ∑ i, X i ω * Y i ω ∂P) = (base d).real (A ∩ B) := by
  let _ := ξ.isProbability
  have hi i : Integrable (fun ω => X i ω * Y i ω) P :=
    (hx i).memLp.integrable_mul (hy i).memLp
  rw [integral_finsetSum _ (fun i _ => hi i)]
  let F := (A ∩ B).indicator (fun _ => (1:ℝ))
  have hfin := ne_top_of_le_ne_top hf (measure_mono (inter_subset_left.trans haD :
    A ∩ B ⊆ D))
  have hF : Integrable F (base d) :=
    (integrableOn_const hfin).integrable_indicator (ha.inter hb)
  refine Eq.trans (b := ∑ i, ∫ z in C.cell i, F z ∂base d) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hx i).covariance (hy i),← integral_indicator (C.meas i)]
    have h := integral_fun_fst (μ := base d) (ν := P) ((C.cell i).indicator F)
    rw [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
    refine Eq.trans (integral_congr_ae ?_) h
    apply ae_of_all
    intro z
    by_cases hc : z.1 ∈ C.cell i <;> by_cases ha : z.1 ∈ A <;>
      by_cases hb : z.1 ∈ B <;> simp [F,deterministic,hc,ha,hb]
  · rw [C.sum_integral hF.integrableOn,← integral_indicator (by
      rw [← C.iUnion]; exact MeasurableSet.iUnion C.meas)]
    have he : D.indicator F = F := by
      unfold F
      rw [indicator_indicator,inter_eq_self_of_subset_right (inter_subset_left.trans haD)]
    rw [he]
    unfold F
    rw [integral_indicator_const _ (ha.inter hb),smul_eq_mul,mul_one]

private theorem product_bound {n : ℕ} (C : CellPartition D n) (hf : base d D ≠ ∞)
    {δ : ℝ} (hc : ∀ i, (base d).real (C.cell i) ≤ δ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (haD : A ⊆ D)
    {X Y : Fin n → Ω → ℝ}
    (hx : ∀ i, W.Integral (deterministic ((A ∩ C.cell i).indicator 1)) (X i))
    (hy : ∀ i, W.Integral (deterministic ((B ∩ C.cell i).indicator 1)) (Y i)) :
    (∫ ω, |(∑ i, X i ω * Y i ω) - (base d).real (A ∩ B)| ∂P) ≤
      3 * Real.sqrt (fourth * δ * (base d).real D) := by
  let _ := ξ.isProbability
  let f := fun i => (A ∩ C.cell i).indicator (1 : ST d → ℝ)
  let g := fun i => (B ∩ C.cell i).indicator (1 : ST d → ℝ)
  have h₁ i : Measurable (f i) := measurable_const.indicator (ha.inter (C.meas i))
  have h₂ i : Measurable (g i) := measurable_const.indicator (hb.inter (C.meas i))
  have hz i : W.Integral (deterministic (f i - g i)) (X i - Y i) := (hx i).sub (hy i)
  have hf' := sq_bound C hf hc hx h₁
    (fun i z => by simp [indicator]; split <;> simp) (fun i z h => by simp [h])
  have hg' := sq_bound C hf hc hy h₂
    (fun i z => by simp [indicator]; split <;> simp) (fun i z h => by simp [h])
  have hfg := sq_bound C hf hc hz (fun i => (h₁ i).sub (h₂ i))
    (fun i z => by simp only [f,g,Pi.sub_apply,indicator,Pi.one_apply]; split_ifs <;> norm_num)
    (fun i z h => by simp [f,g,h])
  have hsq {Z : Fin n → Ω → ℝ} (hm : ∀ i, MemLp (Z i) 2 P) :
      Integrable (fun ω => ∑ i, Z i ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => (hm i).integrable_sq
  have hi : Integrable (fun ω => ∑ i, X i ω * Y i ω) P :=
    integrable_finsetSum _ fun i _ => (hx i).memLp.integrable_mul (hy i).memLp
  rw [← cell_mean C hf ha hb haD hx hy]
  refine (dev_product (hsq fun i => (hx i).memLp) (hsq fun i => (hy i).memLp)
    (hsq fun i => (hz i).memLp) hi ?_).trans ?_
  · intro ω
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.sub_apply]
    ring
  · exact (add_le_add (add_le_add hf' hg') hfg).trans_eq (by ring)

/-- Products of the Gaussian masses of two deterministic sets on refining
cells converge in L¹ to the volume of their intersection. -/
theorem Integral.cell_product_limit {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (haD : A ⊆ D) (_hbD : B ⊆ D)
    {X Y : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral (deterministic ((A ∩ (C j).cell i).indicator 1)) (X j i))
    (hy : ∀ j i, W.Integral (deterministic ((B ∩ (C j).cell i).indicator 1)) (Y j i)) :
    Tendsto (fun j => ∫ ω, |(∑ i, X j i ω * Y j i ω) - (base d).real (A ∩ B)| ∂P)
      atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => 3 * Real.sqrt
      (fourth * (1/((j:ℝ)+1)) * (base d).real D)) atTop (𝓝 0) := by
    simpa using ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul fourth).mul_const
      ((base d).real D)).sqrt.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_)
  apply product_bound (C j) hf _ ha hb haD (hx j) (hy j)
  intro i
  have he := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity)) (hc j i)
  simpa [measureReal_def,ENNReal.toReal_add,one_div] using he

end LevyIntegration.Noise.GaussianWhite
