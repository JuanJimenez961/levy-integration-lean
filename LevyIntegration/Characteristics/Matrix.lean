module

public import LevyIntegration.Characteristics.Large
public import LevyIntegration.Calculus.Mixed

@[expose] public section

/-! # Positive semidefinite increments of the continuous bracket matrix -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

namespace GaussianWhite

theorem bracket_regular (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P) :
    ∀ᵐ ω ∂P, Continuous (fun t => bracket H G t ω) ∧
      ∀ T : ℝ≥0, BoundedVariationOn (fun t => bracket H G t ω) (Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => bracket_density hp hg he hf (Nat.cast_nonneg n)]
    with ω hω
  let g := density H G ω
  have h (n : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ≤ n) :
      bracket H G t ω = ∫ s in Ioc 0 (t:ℝ), g s := by
    simpa only [realPath,Real.toNNReal_coe] using (hω n).2 t ⟨t.coe_nonneg,ht⟩
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
    have hc := intervalIntegral.continuousOn_primitive (hω n).1 (t:ℝ) ⟨t.coe_nonneg,hn.le⟩
    have hn' : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s:ℝ) < n :=
      NNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hn)
    have hi : Tendsto NNReal.toReal (𝓝 t) (𝓝[Icc 0 (n:ℝ)] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt,
        hn'.mono fun s hs => ⟨s.coe_nonneg,hs.le⟩⟩
    change Tendsto (fun s => bracket H G s ω) (𝓝 t) (𝓝 (bracket H G t ω))
    rw [h n t hn.le]
    exact (hc.tendsto.comp hi).congr' (hn'.mono fun _ hs => (h n _ hs.le).symm)
  · intro T
    obtain ⟨n,hn⟩ := exists_nat_gt (T:ℝ)
    let μ := (volume : Measure ℝ).restrict (Icc 0 (n:ℝ))
    have hi : Integrable g μ := (hω n).1
    have heq : EqOn (fun t => bracket H G t ω)
        (fun t : ℝ≥0 => cumulative id μ g t) (Icc 0 T) := by
      intro t ht
      have hu := (NNReal.coe_le_coe.mpr ht.2).trans hn.le
      dsimp only
      rw [h n t hu,cumulative,preimage_id]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr ((Ioc_subset_Ioc le_rfl hu).trans Ioc_subset_Icc_self)]
    rw [BoundedVariationOn,eVariationOn.congr heq]
    exact ((cumulative_variation measurable_id hi T).trans_lt ENNReal.ofReal_lt_top).ne

variable [Fintype ι]

theorem bracket_psd (hp : ∀ i, ξ.Predictable (F i)) (he : ∀ i, LocallyFiniteEnergy (F i) P) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a ≤ b → ∀ v : ι → ℝ,
      0 ≤ ∑ i, ∑ j, v i * v j * (bracket (F i) (F j) b ω - bracket (F i) (F j) a ω) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => product_integrableOn (hp i) (hp j) (he i) (he j) (Nat.cast_nonneg n)]
    with ω hω
  intro a b hab v
  obtain ⟨n,hn⟩ := exists_nat_gt (b:ℝ)
  let q (y : ST d) := (∑ i, v i * F i (y,ω)) ^ 2
  have hm (t : ℝ≥0) (ht : t ≤ b) :
      IntegrableOn q (slab d t) (base d) ∧
      (∑ i, ∑ j, v i * v j * bracket (F i) (F j) t ω) =
        ∫ y in slab d t, q y ∂base d := by
    let u (i j : ι) (y : ST d) := v i * v j * (F i (y,ω) * F j (y,ω))
    have hu (i j) : Integrable (u i j) ((base d).restrict (slab d t)) :=
      ((hω n i j).mono_set (slab_mono d ((NNReal.coe_le_coe.mpr ht).trans hn.le))).const_mul _
    have hq : q = fun y => ∑ i, ∑ j, u i j y := by
      funext y
      rw [show q y = (∑ i, v i * F i (y,ω)) ^ 2 from rfl,sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold u; ring
    rw [hq]
    have hi (i) : Integrable (fun y => ∑ j, u i j y) ((base d).restrict (slab d t)) :=
      integrable_finsetSum _ fun j _ => hu i j
    refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hu i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show bracket (F i) (F j) t ω =
        ∫ y in slab d t, F i (y,ω) * F j (y,ω) ∂base d from by
          simpa only [realPath,Real.toNNReal_coe] using
            bracket_eq_setIntegral t.coe_nonneg (F i) (F j) ω,← integral_const_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,(hm b le_rfl).2,(hm a hab).2]
  exact sub_nonneg.mpr (setIntegral_mono_set (hm b le_rfl).1
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => slab_mono d (NNReal.coe_le_coe.mpr hab) hx))

end GaussianWhite
end LevyIntegration.Noise
