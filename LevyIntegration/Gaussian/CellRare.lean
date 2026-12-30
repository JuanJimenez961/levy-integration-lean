module

public import LevyIntegration.Gaussian.CellLimit
import all LevyIntegration.Gaussian.CellLimit
import all LevyIntegration.Gaussian.CellDeterministic

@[expose] public section

/-! # Gaussian quadratic sums on rare events

For each partition the event can depend on the cell and on the entire
noise. A fourth moment bound on predictable rectangles and the isometry
extend the estimate to all predictable L² fields on the window.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {D : Set (ST d)}

namespace Cell
open GaussianConstruction GaussianData

private theorem square_event [IsProbabilityMeasure P] {A : Set Ω} (ha : MeasurableSet A)
    {Z : Ω → ℝ} (hm : MemLp (fun ω => Z ω ^ 2) 2 P) :
    (∫ ω in A, Z ω ^ 2 ∂P) ≤ Real.sqrt (P.real A) * Real.sqrt (∫ ω, (Z ω ^ 2)^2 ∂P) := by
  let f := hm.toLp _
  have he : ⇑f =ᵐ[P] (fun ω => Z ω ^ 2) := hm.coeFn_toLp
  have hu : (∫ ω in A, Z ω ^ 2 ∂P) = ∫ ω in A, f ω ∂P :=
    integral_congr_ae (ae_restrict_of_ae he.symm)
  have hv : (∫ ω, (Z ω ^ 2)^2 ∂P) = ‖f‖ ^ 2 := by
    rw [sq_norm]
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω]
  rw [hu,hv,Real.sqrt_sq (norm_nonneg _),← L2.inner_indicatorConstLp_one ha (measure_ne_top P A)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_indicatorConstLp (by simp) (by simp),norm_one,one_mul,ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow]

private theorem gaussian_event {A : Set Ω} (ha : MeasurableSet A)
    {S : Set (ST d)} (hs : MeasurableSet S) {X : Ω → ℝ}
    (hx : W.Integral (deterministic (S.indicator 1)) X) :
    (∫ ω in A, X ω ^ 2 ∂P) ≤
      Real.sqrt (P.real A) * Real.sqrt fourth * (base d).real S := by
  let _ := ξ.isProbability
  have hv : (∫ z, (S.indicator (1 : ST d → ℝ) z)^2 ∂base d) = (base d).real S := by
    have he : (fun z => (S.indicator (1 : ST d → ℝ) z)^2) = S.indicator (fun _ => 1) := by
      funext z
      by_cases h : z ∈ S <;> simp [h]
    rw [he,integral_indicator_const _ hs,smul_eq_mul,mul_one]
  have hg := hx.gaussian (show Measurable (S.indicator (1 : ST d → ℝ)) from
    measurable_const.indicator hs)
  rw [hv] at hg
  obtain ⟨hm,h4⟩ := fourth_gaussian hx.memLp.aestronglyMeasurable.aemeasurable
    measureReal_nonneg hg
  refine (square_event ha hm).trans_eq ?_
  rw [h4,Real.sqrt_mul fourth_nonneg,Real.sqrt_sq measureReal_nonneg,mul_assoc]

private theorem norm_mask_sq {A : Set Ω} (ha : MeasurableSet A) (x : Lp ℝ 2 P) :
    ‖mask P ha x‖ ^ 2 = ∫ ω in A, x ω ^ 2 ∂P := by
  rw [sq_norm,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [mask_apply P ha x] with ω hω
  by_cases h : ω ∈ A <;> simp [hω,h]

variable (W : ξ.GaussianWhite) {N : ℕ} (C : CellPartition D N)
    {A : Fin N → Set Ω} (ha : ∀ i, MeasurableSet (A i))

private def mass (x : ξ.predictableL2) : ℝ :=
  ∑ i, ‖mask P (ha i) (W.op (restrict (C.meas i) x))‖ ^ 2

private theorem mass_nonneg (x : ξ.predictableL2) : 0 ≤ mass W C ha x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mass_le (x : ξ.predictableL2) : mass W C ha x ≤ ‖x‖ ^ 2 := by
  refine le_trans ?_ (restrict_sum_sq C x)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← W.op.norm_map (restrict (C.meas i) x)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_apply P (ha i) (W.op (restrict (C.meas i) x))] with ω hω
  rw [hω]
  exact norm_indicator_le_norm_self _ _

private theorem mass_add (x y : ξ.predictableL2) :
    mass W C ha (x+y) ≤ 2 * mass W C ha x + 2 * mass W C ha y := by
  simp only [mass,map_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [← mul_add]
  exact add_sq_le

private theorem mass_smul (c : ℝ) (x : ξ.predictableL2) :
    mass W C ha (c • x) = ‖c‖ ^ 2 * mass W C ha x := by
  simp only [mass,map_smul,norm_smul,mul_pow,Finset.mul_sum]

private theorem rect_mass {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    {A : ∀ j, Fin (n j) → Set Ω} (ha : ∀ j i, MeasurableSet (A j i))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hp : ∀ j i, P (A j i) ≤ base d ((C j).cell i) * M)
    (x : ξ.predictableL2) (hr : Rect D x) :
    Tendsto (fun j => mass W (C j) (ha j) x) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  obtain ⟨s,B,S,hb,hs,hfs,_,hts,hx⟩ := hr
  choose X hX hX' using fun j i => rect_piece W hb hs hfs hts hx ((C j).meas i)
  let r (j : ℕ) := Real.sqrt ((1/((j:ℝ)+1))*M.toReal) * Real.sqrt fourth
  have hr : Tendsto (fun j => r j * (base d).real D) atTop (𝓝 0) := by
    simpa [r] using ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      M.toReal).sqrt.mul_const (Real.sqrt fourth)).mul_const ((base d).real D))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun j => mass_nonneg _ _ _ _) (fun j => ?_)
  have hfin i := ne_top_of_le_ne_top hf (measure_mono ((C j).sub i))
  have hsum : (∑ i, (base d).real ((C j).cell i)) = (base d).real D := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ => hfin i),(C j).sum_measure]
  rw [← hsum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mask_sq]
  have hA : P.real (A j i) ≤ (1/((j:ℝ)+1))*M.toReal := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin i) hM) (hp j i)).trans ?_
    rw [ENNReal.toReal_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    have he := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity)) (hc j i)
    simpa [ENNReal.toReal_add,one_div] using he
  refine le_trans ?_ ((gaussian_event (ha j i) (hs.inter ((C j).meas i)) (hX j i)).trans ?_)
  · refine integral_mono_ae (Lp.memLp _).integrable_sq.integrableOn
      (hX j i).memLp.integrable_sq.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (hX' j i)] with ω hω
    by_cases h : ω ∈ B <;> simp [hω,h,sq_nonneg]
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _))
      (measureReal_mono inter_subset_right (hfin i)) measureReal_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem dense_mass {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hd : MeasurableSet D)
    {B : ∀ j, Fin (n j) → Set Ω} (hb : ∀ j i, MeasurableSet (B j i))
    (hrect : ∀ x, Rect D x → Tendsto (fun j => mass W (C j) (hb j) x) atTop (𝓝 0))
    (x : ξ.predictableL2) (hx : Supported D x) :
    Tendsto (fun j => mass W (C j) (hb j) x) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let M : Submodule ℝ (SpaceL2 d P) := {
    carrier := {u | ∃ x : ξ.predictableL2, x.val = u ∧
      Tendsto (fun j => mass W (C j) (hb j) x) atTop (𝓝 0)}
    zero_mem' := ⟨0,rfl,by simp [mass]⟩
    add_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      refine ⟨u+v,rfl,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun j => mass_nonneg _ _ _ _) (fun j => mass_add W (C j) (hb j) u v)⟩
      simpa only [mul_zero,zero_add] using (hu.const_mul 2).add (hv.const_mul 2)
    smul_mem' := by
      rintro c _ ⟨u,rfl,hu⟩
      exact ⟨c • u,rfl,by simpa only [mass_smul,mul_zero] using hu.const_mul (‖c‖^2)⟩ }
  have hcl : x.val ∈ closure (M : Set (SpaceL2 d P)) := by
    apply predictable_density hd M.topologicalClosure M.isClosed_topologicalClosure _ x hx
    intro s A S hA hS hf hsd hs
    let T := S ×ˢ A
    have hp : ξ.PredictableRegion T := by
      refine ⟨hS.prod (ξ.F.le _ _ hA),?_⟩
      have h := (ξ.predictableRegion_of_measurable hS).predictable
      have he : ξ.PredictableRegion {z | (s:ℝ) < z.1.1 ∧ z.2 ∈ A} :=
        ⟨(measurableSet_lt measurable_const measurable_fst.fst).inter
          ((ξ.F.le s _ hA).preimage measurable_snd),
          (measurableSet_predictable_Ioi_prod hA).preimage measurable_fst⟩
      have heq : T = Prod.fst ⁻¹' S ∩ {z | (s:ℝ) < z.1.1 ∧ z.2 ∈ A} := by
        ext z
        exact ⟨fun h => ⟨h.1,hs _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      rw [heq,preimage_inter]
      exact h.inter he.predictable
    have hfin : (base d).prod P T ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hf (measure_ne_top _ _)
    let z := indicatorConstLp 2 hp.measurable hfin (1:ℝ)
    have hze : ⇑z =ᵐ[(base d).prod P] T.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    let u : ξ.predictableL2 := ⟨z,_,hp.indicator ⟨measurable_const,measurable_const⟩,hze.symm⟩
    exact ⟨z,subset_closure (show z ∈ M from ⟨u,rfl,hrect u ⟨s,A,S,hA,hS,hf,hsd,hs,hze⟩⟩),hze⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,⟨v,rfl,hv⟩,hu⟩ := Metric.mem_closure_iff.mp hcl _ (Real.sqrt_pos.2
    (show 0 < ε/4 by positivity))
  rw [dist_eq_norm] at hu
  have hsq : ‖x-v‖^2 < ε/4 := (Real.lt_sqrt (norm_nonneg _)).mp hu
  filter_upwards [hv.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nonneg _ _ _ _)]
  rw [← sub_add_cancel x v]
  refine (mass_add _ _ _ _ _).trans_lt ?_
  change mass W (C j) (hb j) v < ε/4 at hj
  linarith [mass_le W (C j) (hb j) (x-v)]

end Cell

/-- Rare events contribute negligible Gaussian quadratic energy for every
predictable square-integrable field on a finite window. -/
theorem cell_rare_limit_of_finite_energy {H : Field d Ω}
    {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hs : ξ.Predictable H) (hi : MemLp H 2 ((base d).prod P))
    (hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    {A : ∀ j, Fin (n j) → Set Ω} (ha : ∀ j i, MeasurableSet (A j i))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hp : ∀ j i, P (A j i) ≤ base d ((C j).cell i) * M) :
    Tendsto (fun j => ∑ i, ∫⁻ ω in A j i, ‖X j i ω‖ₑ ^ (2:ℕ) ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let x : ξ.predictableL2 := ⟨hi.toLp H,H,hs,hi.coeFn_toLp.symm⟩
  have he : ⇑x.val =ᵐ[(base d).prod P] H := hi.coeFn_toLp
  have hsx : Cell.Supported D x := by
    filter_upwards [he,hD] with z hz h
    exact fun hn => hz.trans (h hn)
  have ht := ENNReal.tendsto_ofReal (Cell.dense_mass W C hd ha
    (Cell.rect_mass W C hf hc ha hM hp) x hsx)
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr fun j => ?_
  unfold Cell.mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cell.norm_mask_sq,ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp _).integrable_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)]
  have hg : W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H)
      (W.op (Cell.restrict ((C j).meas i) x)) :=
    ⟨(hx j i).1,_,he.symm.indicator.trans (Cell.restrict_apply _ x).symm,EventuallyEq.rfl⟩
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ((hx j i).unique hg)] with ω hω
  rw [hω,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

/-- Specialization to simple fields supported in the partition window. -/
theorem cell_rare_limit {H : Field d Ω} {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hs : ξ.SimpleField H) (hD : ∀ z : ST d × Ω, z.1 ∉ D → H z = 0)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    {A : ∀ j, Fin (n j) → Set Ω} (ha : ∀ j i, MeasurableSet (A j i))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hp : ∀ j i, P (A j i) ≤ base d ((C j).cell i) * M) :
    Tendsto (fun j => ∑ i, ∫⁻ ω in A j i, ‖X j i ω‖ₑ ^ (2:ℕ) ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  exact cell_rare_limit_of_finite_energy C hf hd hc hs.1
    ((fieldEnergy_ne_top_iff hs.1.measurable).mp hs.finite_energy)
    (ae_of_all _ hD) hx ha hM hp

end LevyIntegration.Noise.GaussianWhite
