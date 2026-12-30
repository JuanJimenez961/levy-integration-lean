module

public import LevyIntegration.Gaussian.GridContinuity
public import LevyIntegration.Gaussian.Martingale
import all LevyIntegration.Gaussian.CellDeterministic

@[expose] public section

/-! # Continuous Gaussian processes on predictable rectangles -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

variable {S : Set (ST d)} {D : Set (Space d)} {A : Set Ω} {X : ℝ≥0 → Ω → ℝ}

private theorem set_simple (ξ : Noise d P) (hm : MeasurableSet S) (hf : base d S ≠ ∞) :
    ξ.SimpleField (deterministic (S.indicator 1)) := by
  have he : deterministic (Ω := Ω) (S.indicator 1) =
      (Prod.fst ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases h : z.1 ∈ S <;> simp [deterministic,indicator,h]
  rw [he]
  exact ξ.simpleField_set hm hf

private theorem set_increment (hx : W.IsProcess (deterministic (S.indicator 1)) X)
    (hm : MeasurableSet S) (hf : base d S ≠ ∞) {s t : ℝ≥0} (hst : s ≤ t) :
    W.Integral (deterministic ((S ∩ (Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ))).indicator 1))
      (X t - X s) := by
  have he : LocallySquareIntegrable (deterministic (S.indicator 1)) P :=
    fun _ => indicator_energy (set_simple ξ hm hf).finite_energy
  have h : deterministic (Ω := Ω) ((S ∩ (Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ))).indicator 1) =
      upTo t (deterministic (S.indicator 1)) - upTo s (deterministic (S.indicator 1)) := by
    funext z
    have hst' : (s:ℝ) ≤ t := hst
    have h0 := s.coe_nonneg
    simp only [upTo,deterministic,Pi.sub_apply,indicator,mem_ofPred_eq,mem_inter_iff,
      mem_preimage,mem_Ioc,Pi.one_apply]
    split_ifs <;> grind
  rw [h]
  exact (hx.integral he t).sub (hx.integral he s)

omit m in
private theorem strip_bound (hd : volume D ≠ ∞) (hs : ∀ y ∈ S, y.2 ∈ D)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (base d).real (S ∩ (Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ))) ≤
      ((t:ℝ)-s) * volume.real D := by
  have h : S ∩ (Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ)) ⊆ Ioc (s:ℝ) (t:ℝ) ×ˢ D :=
    fun _ h => ⟨h.2,hs _ h.1⟩
  have he : base d (Ioc (s:ℝ) (t:ℝ) ×ˢ D) = ENNReal.ofReal ((t:ℝ)-s) * volume D := by
    rw [base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (s:ℝ) (t:ℝ) ⊆ Ioi (0:ℝ) from
        fun _ hy => s.coe_nonneg.trans_lt hy.1),Real.volume_Ioc]
  refine (measureReal_mono h (by rw [he]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)).trans_eq ?_
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr
    (show (s:ℝ) ≤ t from hst))]
  rfl

private theorem set_tail (hx : W.IsProcess (deterministic (S.indicator 1)) X)
    (hm : MeasurableSet S) (hf : base d S ≠ ∞) (hd : volume D ≠ ∞) (hs : ∀ y ∈ S, y.2 ∈ D)
    (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) (hl : (t:ℝ)-s ≤ (1/32:ℝ)^n) :
    P.real {ω | (1/2:ℝ)^n < |X s ω - X t ω|} ≤
      (fourth * (volume.real D)^2) * (1/64:ℝ)^n := by
  let _ := ξ.isProbability
  let B := S ∩ (Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ))
  have hi := set_increment hx hm hf hst
  have hlaw := hi.set_law (hm.inter (measurableSet_Ioc.preimage measurable_fst))
  have hg : P.map (X t - X s) = ProbabilityTheory.gaussianReal 0 ((base d).real B).toNNReal := by
    simpa [measureReal_def,B] using hlaw
  obtain ⟨h4,hv⟩ := fourth_gaussian hi.memLp.aestronglyMeasurable.aemeasurable
    measureReal_nonneg hg
  let e := (1/2:ℝ)^n
  have he : 0 < e := by unfold e; positivity
  have hm4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    h4.integrable_sq ((e^2)^2)
  rw [hv] at hm4
  apply le_of_mul_le_mul_left _ (show 0 < (e^2)^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg (e^2))).trans
    (hm4.trans ?_)
  · intro ω hω
    have h : e ≤ |(X t-X s) ω| := by rw [Pi.sub_apply,abs_sub_comm]; exact le_of_lt hω
    have h' := pow_le_pow_left₀ he.le h 2
    rw [sq_abs] at h'
    exact pow_le_pow_left₀ (sq_nonneg _) h' 2
  have hb := (strip_bound hd hs hst).trans (mul_le_mul_of_nonneg_right hl measureReal_nonneg)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hb 2)
    fourth_nonneg).trans_eq ?_
  dsimp only [e]
  have heq : (((1/2:ℝ)^n)^2)^2 = ((1/2:ℝ)^4)^n := by
    rw [← pow_mul,← pow_mul,← pow_mul,show n * (2 * 2) = 4 * n by omega]
  rw [heq,mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul]
  calc
    _ = fourth * (volume.real D)^2 * ((1/32:ℝ)^2)^n := by ring
    _ = _ := by
      rw [show (1/32:ℝ)^2 = (1/2:ℝ)^4 * (1/64) by norm_num,mul_pow]
      ring

theorem continuous_set (W : ξ.GaussianWhite) (hm : MeasurableSet S) (hf : base d S ≠ ∞)
    (hd : volume D ≠ ∞) (hs : ∀ y ∈ S, y.2 ∈ D) :
    ∃ X, W.IsProcess (deterministic (S.indicator 1)) X ∧
      ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
  let _ := ξ.isProbability
  have hp := set_simple ξ hm hf
  have he : LocallyFiniteEnergy (deterministic (S.indicator 1)) P := fun t =>
    (ae_lt_top (measurable_pathEnergy (hp.1.upTo t))
      (indicator_energy hp.finite_energy)).mono (fun _ h => h.ne)
  obtain ⟨X,hx⟩ := W.exists_process hp.1 he
  obtain ⟨Y,hy,hc⟩ := GridContinuity.exists_continuous
    (mul_nonneg fourth_nonneg (sq_nonneg _)) (set_tail hx hm hf hd hs)
  exact ⟨Y,hx.congr hy,hc⟩

theorem continuous_rectangle (W : ξ.GaussianWhite) {s : ℝ≥0} (ha : MeasurableSet[ξ.F s] A)
    (hm : MeasurableSet S) (hf : base d S ≠ ∞) (ht : ∀ y ∈ S, (s:ℝ) < y.1)
    (hd : volume D ≠ ∞) (hs : ∀ y ∈ S, y.2 ∈ D) :
    ∃ X, W.IsProcess ((S ×ˢ A).indicator (fun _ => 1)) X ∧
      ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
  have hr : ξ.PredictableRegion (S ×ˢ A) := by
    refine ⟨hm.prod (ξ.F.le _ _ ha),?_⟩
    have h := (ξ.predictableRegion_of_measurable hm).predictable
    have he : S ×ˢ A = Prod.fst ⁻¹' S ∩ {z : ST d × Ω | (s:ℝ) < z.1.1 ∧ z.2 ∈ A} := by
      ext z
      exact ⟨fun h => ⟨h.1,ht _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [he,preimage_inter]
    exact h.inter ((measurableSet_predictable_Ioi_prod ha).preimage measurable_fst)
  have hp := hr.indicator (show ξ.Predictable (fun _ => 1) from ⟨measurable_const,measurable_const⟩)
  obtain ⟨X,hx,hc⟩ := W.continuous_set hm hf hd hs
  refine ⟨fun t => A.indicator (X t),⟨hp,fun t => ?_⟩,?_⟩
  · have he : LocallySquareIntegrable (deterministic (S.indicator 1)) P :=
      fun _ => indicator_energy (set_simple ξ hm hf).finite_energy
    have eq : upTo t ((S ×ˢ A).indicator (fun _ => (1:ℝ))) =
        (Prod.snd ⁻¹' A).indicator (upTo t (deterministic (S.indicator 1))) := by
      funext z
      simp only [upTo,deterministic,indicator,mem_ofPred_eq,mem_prod,mem_preimage,Pi.one_apply]
      split_ifs <;> grind
    rw [eq]
    refine ((hx.integral he t).pullout ha ?_ (eq ▸ hp.upTo t)).localIntegral
    intro z hz
    have hn : z.1 ∉ S := fun h => hz.not_gt (ht _ h)
    simp [upTo,indicator,deterministic,hn]
  filter_upwards [hc] with ω hω
  by_cases h : ω ∈ A
  · simpa only [indicator_of_mem h] using hω
  simp [h]
  exact continuous_const

end LevyIntegration.Noise.GaussianWhite
