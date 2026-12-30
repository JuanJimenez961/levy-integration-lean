module

public import LevyIntegration.Gaussian.Construction.Deterministic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

@[expose] public section

/-! # Constructing Gaussian white integration from deterministic tests

Closed graph arguments preserve the mean, the time filtration and
multiplication by events known at the beginning of a future interval.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianData
open GaussianConstruction

def mask {α : Type*} [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (hs : MeasurableSet S) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let F (x : Lp ℝ 2 μ) := ((Lp.memLp x).indicator hs.nullMeasurableSet).toLp _
  have he (x : Lp ℝ 2 μ) : ⇑(F x) =ᵐ[μ] S.indicator (⇑x) := MemLp.coeFn_toLp _
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := F
    map_add' := by
      intro x y
      apply Lp.ext
      refine ((he _).trans (Lp.coeFn_add x y).indicator).trans ?_
      refine EventuallyEq.trans ?_ (((he x).add (he y)).symm.trans (Lp.coeFn_add _ _).symm)
      exact ae_of_all _ fun z => by by_cases hz : z ∈ S <;> simp [hz]
    map_smul' := by
      intro r x
      apply Lp.ext
      refine ((he _).trans (Lp.coeFn_smul r x).indicator).trans ?_
      refine EventuallyEq.trans ?_ (((he x).const_smul r).symm.trans (Lp.coeFn_smul _ _).symm)
      exact ae_of_all _ fun z => by by_cases hz : z ∈ S <;> simp [hz] }
  refine L.mkContinuous 1 (fun x => ?_)
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he x] with z hz
  change ‖F x z‖ ≤ _
  rw [hz]
  exact norm_indicator_le_norm_self _ _

theorem mask_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (hs : MeasurableSet S) (x : Lp ℝ 2 μ) :
    ⇑(mask μ hs x) =ᵐ[μ] S.indicator (⇑x) :=
  ((Lp.memLp x).indicator hs.nullMeasurableSet).coeFn_toLp

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} (D : ξ.GaussianData)

theorem mean_zero {z} (hz : z ∈ graph (D.elementary univ)) :
    (∫ ω, z.2 ω ∂P) = 0 := by
  let _ := ξ.isProbability
  let c := (memLp_const (μ := P) (p := 2) (1:ℝ)).toLp _
  have he (u : Lp ℝ 2 P) : inner ℝ u c = ∫ ω, u ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := P) (p := 2) (1:ℝ)).coeFn_toLp] with ω hω
    change c ω = 1 at hω
    simp [hω]
  rw [← he]
  refine graph_induction (fun u => inner ℝ u.2 c = 0)
    (isClosed_eq (continuous_snd.inner continuous_const) continuous_const) ?_ ?_ ?_ ?_ hz
  · rintro p ⟨s,A,f,hA,hf,mf,hs,_,_,h⟩
    rw [he,integral_congr_ae h,integral_indicator (ξ.F.le s A hA)]
    exact D.centered s A hA f hf mf hs
  · simp
  · intro x y hx hy
    rw [Prod.snd_add,inner_add_left,hx,hy,zero_add]
  · intro r x hx
    change inner ℝ (r • x.2) c = 0
    rw [real_inner_smul_left,hx,mul_zero]

theorem past_meas (t : ℝ≥0) {z}
    (hz : z ∈ graph (D.elementary {y | y.1 ≤ (t:ℝ)})) :
    AEStronglyMeasurable[ξ.F t] (⇑z.2) P := by
  have hc : IsClosed {v : Lp ℝ 2 P | AEStronglyMeasurable[ξ.F t] (⇑v) P} :=
    isClosed_aestronglyMeasurable (ξ.F.le t)
  refine graph_induction (fun z : SpaceL2 d P × Lp ℝ 2 P => AEStronglyMeasurable[ξ.F t] (⇑z.2) P)
    (hc.preimage continuous_snd) ?_ ?_ ?_ ?_ hz
  · rintro p ⟨s,A,f,hA,hf,mf,hs,hu,hp,hp'⟩
    by_cases hst : s ≤ t
    · have h := D.past t f hf mf (fun y h => hu y (not_le.mpr h))
      exact ⟨_,h.stronglyMeasurable_mk.indicator (ξ.F.mono hst _ hA),
        hp'.trans h.ae_eq_mk.indicator⟩
    · have hz : p.1 = 0 := by
        apply Lp.ext
        refine hp.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))] with z h
        have he : f z.1 = 0 := by
          by_cases ht : z.1.1 ≤ (t:ℝ)
          · exact hs _ h (ht.trans (NNReal.coe_le_coe.mpr (le_of_not_ge hst)))
          · exact hu _ ht
        simp [indicator,deterministic,he]
      have h := (D.gram univ).norm (graph_mem (show p ∈ D.elementary univ from
        ⟨s,A,f,hA,hf,mf,hs,fun _ h => (h trivial).elim,hp,hp'⟩))
      rw [hz,norm_zero,norm_eq_zero] at h
      rw [h]
      exact aestronglyMeasurable_const.congr (Lp.coeFn_zero _ _ _).symm
  · exact aestronglyMeasurable_const.congr (Lp.coeFn_zero _ _ _).symm
  · intro u v hu hv
    exact (hu.add hv).congr (Lp.coeFn_add u.2 v.2).symm
  · intro r u hu
    exact (hu.const_smul r).congr (Lp.coeFn_smul r u.2).symm

theorem event_graph {t : ℝ≥0} {A : Set Ω} (ha : MeasurableSet[ξ.F t] A)
    {z} (hz : z ∈ graph (D.elementary {y | (t:ℝ) < y.1})) :
    (mask ((base d).prod P) ((ξ.F.le _ _ ha).preimage measurable_snd) z.1,
      mask P (ξ.F.le _ _ ha) z.2) ∈ graph (D.elementary univ) := by
  let F := mask ((base d).prod P) ((ξ.F.le _ _ ha).preimage (measurable_snd (α := ST d)))
  let G := mask P (ξ.F.le _ _ ha)
  have hc : IsClosed (graph (D.elementary univ) : Set (SpaceL2 d P × Lp ℝ 2 P)) :=
    (Submodule.span ℝ _).isClosed_topologicalClosure
  refine graph_induction (fun z => (F z.1,G z.2) ∈ graph (D.elementary univ))
    (hc.preimage ((F.continuous.comp continuous_fst).prodMk (G.continuous.comp continuous_snd)))
    ?_ ?_ ?_ ?_ hz
  · rintro p ⟨s,B,f,hB,hf,mf,hs,hu,hp,hp'⟩
    apply graph_mem
    refine ⟨max t s,A ∩ B,f,(ξ.F.mono (le_max_left _ _) _ ha).inter
      (ξ.F.mono (le_max_right _ _) _ hB),hf,mf,?_,fun _ h => (h trivial).elim,?_,?_⟩
    · intro y hy h
      rcases le_or_gt y.1 (t:ℝ) with ht|ht
      · exact hu _ (not_lt.mpr ht)
      · exact hs _ hy ((le_max_iff.mp h).resolve_left (not_le.mpr ht))
    · have he := (mask_apply ((base d).prod P)
        ((ξ.F.le _ _ ha).preimage measurable_snd) p.1).trans hp.indicator
      rw [indicator_indicator] at he
      exact he
    · have he := (mask_apply P (ξ.F.le _ _ ha) p.2).trans hp'.indicator
      rw [indicator_indicator] at he
      exact he
  · simp
    exact (graph _).zero_mem
  · intro u v hu hv
    rw [Prod.fst_add,Prod.snd_add,map_add,map_add]
    exact (graph _).add_mem hu hv
  · intro r u hu
    change (F (r • u.1),G (r • u.2)) ∈ _
    rw [map_smul,map_smul]
    exact (graph _).smul_mem r hu


/-- The extension operator on predictable L² classes. -/
def ito : ξ.predictableL2 →ₗᵢ[ℝ] Lp ℝ 2 P := D.exists_isometry.choose

theorem ito_mem (x : ξ.predictableL2) : (x.val,D.ito x) ∈ graph (D.elementary univ) :=
  D.exists_isometry.choose_spec x

theorem ito_window {U : Set (ST d)} (hu : MeasurableSet U) (x : ξ.predictableL2)
    (hx : ∀ᵐ z ∂(base d).prod P, z.1 ∉ U → x.val z = 0) :
    (x.val,D.ito x) ∈ graph (D.elementary U) := by
  obtain ⟨y,hy⟩ := D.on_window hu x hx
  rwa [(D.gram univ).unique (D.ito_mem x) (D.graph_le hy)]

theorem det_mem {x : ξ.predictableL2} {f : ST d → ℝ} (hf : Measurable f)
    (he : deterministic f =ᵐ[(base d).prod P] x.val) : MemLp f 2 (base d) := by
  let _ := ξ.isProbability
  have h : MemLp (f ∘ Prod.fst) 2 ((base d).prod P) := (Lp.memLp x.val).ae_eq he.symm
  have hx := (memLp_map_measure_iff hf.aestronglyMeasurable measurable_fst.aemeasurable).mpr h
  rwa [(measurePreserving_fst (μ := base d) (ν := P)).map_eq] at hx

theorem ito_deterministic (x : ξ.predictableL2) (f : ST d → ℝ) (hf : Measurable f)
    (he : deterministic f =ᵐ[(base d).prod P] x.val) : D.ito x = D.W f := by
  apply (D.gram univ).unique (D.ito_mem x)
  apply graph_mem
  refine ⟨0,univ,f,MeasurableSet.univ,hf,det_mem hf he,fun _ h h' =>
    (not_le.mpr h h').elim,fun _ h => (h trivial).elim,?_,?_⟩
  · simpa only [preimage_univ,indicator_univ] using he.symm
  · simp

/-- The deterministic Gaussian noise supplies every field required by
the Daniell integration interface. -/
def toGaussianWhite : ξ.GaussianWhite where
  op := D.ito
  centered h := D.mean_zero (D.ito_mem h)
  law := by
    intro x f hf he
    let _ := ξ.isProbability
    rw [D.ito_deterministic x f hf he,D.law f hf (det_mem hf he)]
    have hs : ‖x‖ ^ 2 = ∫ z, f z ^ 2 ∂base d := by
      change ‖x.val‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [Real.inner_apply,← sq]
      refine (integral_congr_ae (he.symm.pow_const 2)).trans ?_
      simpa [deterministic,Pi.pow_apply] using
        (integral_fun_fst (μ := base d) (ν := P) (fun z => f z ^ 2))
    rw [hs]
  past := by
    intro t x hx
    have h := D.past_meas t (D.ito_window
      (measurableSet_le measurable_fst measurable_const)
      x (hx.mono fun _ h h' => h (lt_of_not_ge h')))
    exact ⟨_,h.stronglyMeasurable_mk.measurable,h.ae_eq_mk.symm⟩
  future := by
    intro s A ha x f hf he hs B hB
    rw [D.ito_deterministic x f hf he]
    exact D.future s A ha f hf (det_mem hf he) hs B hB
  pullout := by
    intro t A ha x y hx hy
    have h := D.ito_window
      (show MeasurableSet {z : ST d | (t:ℝ) < z.1} from
        measurableSet_lt measurable_const measurable_fst) x
      (hx.mono fun _ h h' => h (le_of_not_gt h'))
    have he := D.event_graph ha h
    have hy' : mask ((base d).prod P) ((ξ.F.le _ _ ha).preimage measurable_snd) x.val = y.val :=
      Lp.ext ((mask_apply _ _ x.val).trans hy.symm)
    rw [hy'] at he
    rw [(D.gram univ).unique (D.ito_mem y) he]
    exact mask_apply _ _ _

end LevyIntegration.Noise.GaussianData
