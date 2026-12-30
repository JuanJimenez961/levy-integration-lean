module

public import LevyIntegration.Gaussian.Construction
public import LevyIntegration.CellExistence
public import LevyIntegration.Gaussian.Locality

@[expose] public section

/-! # Weighted Gaussian square sums and predictable rectangle density -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite.Cell
open GaussianConstruction GaussianData

variable {d n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {D : Set (ST d)} (W : ξ.GaussianWhite)

def restrict {S : Set (ST d)} (hs : MeasurableSet S) : ξ.predictableL2 →ₗ[ℝ] ξ.predictableL2 where
  toFun x := ⟨mask ((base d).prod P) (hs.preimage measurable_fst) x.val, by
    obtain ⟨F,hp,he⟩ := x.property
    exact ⟨_,(ξ.predictableRegion_of_measurable hs).indicator hp,
      he.indicator.trans (mask_apply _ _ x.val).symm⟩⟩
  map_add' x y := Subtype.ext (map_add (mask _ (hs.preimage measurable_fst)) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (mask _ (hs.preimage measurable_fst)) c x.val)

theorem restrict_apply {S : Set (ST d)} (hs : MeasurableSet S) (x : ξ.predictableL2) :
    ⇑(restrict hs x).val =ᵐ[(base d).prod P] (Prod.fst ⁻¹' S).indicator (⇑x.val) :=
  mask_apply _ _ _

theorem sq_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} (x : Lp ℝ 2 μ) :
    ‖x‖ ^ 2 = ∫ z, x z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem restrict_sum_sq (C : CellPartition D n) (x : ξ.predictableL2) :
    ∑ i, ‖restrict (C.meas i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let _ := ξ.isProbability
  let M := (base d).prod P
  let E := fun i => (Prod.fst : ST d × Ω → ST d) ⁻¹' C.cell i
  have hm i : MeasurableSet (E i) := (C.meas i).preimage measurable_fst
  have hd : Pairwise (Function.onFun Disjoint E) := fun i j h =>
    Disjoint.preimage _ (C.disj h)
  have hi := (Lp.memLp x.val).integrable_sq
  calc
    _ = ∑ i, ∫ z in E i, x.val z ^ 2 ∂M := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(restrict (C.meas i) x).val‖ ^ 2 = _
      rw [sq_norm,← integral_indicator (hm i)]
      apply integral_congr_ae
      filter_upwards [restrict_apply (C.meas i) x] with z hz
      by_cases ha : z ∈ E i
      · rw [hz,indicator_of_mem ha,indicator_of_mem ha]
      · rw [hz,indicator_of_notMem ha,indicator_of_notMem ha]; simp
    _ = ∫ z in ⋃ i, E i, x.val z ^ 2 ∂M :=
      (integral_iUnion_fintype hm hd (fun _ => hi.integrableOn)).symm
    _ ≤ _ := by
      change _ ≤ ‖x.val‖ ^ 2
      rw [sq_norm]
      exact setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)

def err (C : CellPartition D n) {A : Set Ω} (ha : MeasurableSet A)
    (x y : ξ.predictableL2) : ℝ :=
  (∑ i, inner ℝ (mask P ha (W.op (restrict (C.meas i) x))) (W.op (restrict (C.meas i) y))) -
    inner ℝ (mask ((base d).prod P) (ha.preimage measurable_snd) x.val) y.val

theorem masked_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hs : MeasurableSet S) (x y : Lp ℝ 2 μ) :
    inner ℝ (mask μ hs x) y = ∫ z in S, x z * y z ∂μ := by
  rw [L2.inner_def,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [mask_apply μ hs x] with z hz
  rw [Real.inner_apply,hz]
  by_cases h : z ∈ S <;> simp [h]

private theorem masked_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hs : MeasurableSet S) (x y : Lp ℝ 2 μ) :
    |inner ℝ (mask μ hs x) y| ≤ ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_apply μ hs x] with z hz
  rw [hz]
  exact norm_indicator_le_norm_self _ _

variable (C : CellPartition D n) {A : Set Ω} (ha : MeasurableSet A)

theorem err_symm (x y : ξ.predictableL2) : err W C ha x y = err W C ha y x := by
  unfold err
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [masked_inner,masked_inner]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  · rw [masked_inner,masked_inner]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem err_add (x y z : ξ.predictableL2) :
    err W C ha (x+y) z = err W C ha x z + err W C ha y z := by
  simp only [err,map_add,Submodule.coe_add,inner_add_left,Finset.sum_add_distrib]
  ring

theorem err_smul (c : ℝ) (x y : ξ.predictableL2) :
    err W C ha (c • x) y = c * err W C ha x y := by
  simp only [err,map_smul,Submodule.coe_smul,real_inner_smul_left,Finset.mul_sum,mul_sub]

theorem err_bound (x y : ξ.predictableL2) :
    |err W C ha x y| ≤ 2 * ‖y‖ * ‖x‖ := by
  have hs (x : ξ.predictableL2) : Real.sqrt (∑ i, ‖W.op (restrict (C.meas i) x)‖^2) ≤ ‖x‖ := by
    simp only [W.op.norm_map]
    exact (Real.sqrt_le_sqrt (restrict_sum_sq C x)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [show 2 * ‖y‖ * ‖x‖ = ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ (masked_bound _ x.val y.val))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    masked_bound ha (W.op (restrict (C.meas i) x)) (W.op (restrict (C.meas i) y))).trans ?_)
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul (hs x) (hs y) (Real.sqrt_nonneg _) (norm_nonneg _))

def Rect (D : Set (ST d)) (x : ξ.predictableL2) : Prop :=
  ∃ (s : ℝ≥0) (A : Set Ω) (B : Set (ST d)), MeasurableSet[ξ.F s] A ∧ MeasurableSet B ∧
    base d B ≠ ∞ ∧ B ⊆ D ∧ (∀ y ∈ B, (s:ℝ) < y.1) ∧
    ⇑x.val =ᵐ[(base d).prod P] (B ×ˢ A).indicator (fun _ => (1:ℝ))

def Supported (D : Set (ST d)) (x : ξ.predictableL2) : Prop :=
  ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → x.val z = 0

theorem Rect.supported {x : ξ.predictableL2} (hr : Rect D x) : Supported D x := by
  obtain ⟨_,_,_,_,_,_,hB,_,he⟩ := hr
  filter_upwards [he] with z hz
  intro h
  rw [hz]
  apply indicator_of_notMem
  exact fun hy => h (hB hy.1)

theorem dense_err {N : ℕ → ℕ} (E : ∀ j, CellPartition D (N j))
    {B : ℕ → Set Ω} (hb : ∀ j, MeasurableSet (B j)) (hd : MeasurableSet D)
    (y : ξ.predictableL2)
    (hrect : ∀ x, Rect D x → Tendsto (fun j => err W (E j) (hb j) x y) atTop (𝓝 0))
    (x : ξ.predictableL2) (hx : Supported D x) :
    Tendsto (fun j => err W (E j) (hb j) x y) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let M : Submodule ℝ (SpaceL2 d P) := {
    carrier := {u | ∃ x : ξ.predictableL2, x.val = u ∧
      Tendsto (fun j => err W (E j) (hb j) x y) atTop (𝓝 0)}
    zero_mem' := ⟨0,rfl,by simp [err]⟩
    add_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u+v,rfl,by simpa only [err_add,zero_add] using hu.add hv⟩
    smul_mem' := by
      rintro c _ ⟨u,rfl,hu⟩
      exact ⟨c • u,rfl,by simpa only [err_smul,mul_zero] using hu.const_mul c⟩ }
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
  have hc : 0 < 2 * ‖y‖ + 1 := by positivity
  obtain ⟨u,⟨v,rfl,hv⟩,hu⟩ := Metric.mem_closure_iff.mp hcl _ (div_pos (half_pos hε) hc)
  rw [dist_eq_norm,lt_div_iff₀ hc] at hu
  filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos hε)] with j hj
  rw [Real.dist_eq] at hj ⊢
  rw [sub_zero] at hj ⊢
  have h := err_bound W (E j) (hb j) (x-v) y
  have hl : ‖x.val - v.val‖ = ‖x-v‖ := rfl
  rw [hl] at hu
  rw [← sub_add_cancel x v,err_add]
  exact (abs_add_le _ _).trans_lt (by nlinarith [norm_nonneg (x-v)])

end LevyIntegration.Noise.GaussianWhite.Cell
