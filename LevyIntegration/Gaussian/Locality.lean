module

public import LevyIntegration.Gaussian.LocalClock

@[expose] public section

/-! # Locality of the Gaussian isometry under energy stopping

Remove finitely many predictable future rectangles and use the predictable
event rule on each of them. A dominated L² limit then removes all rectangles.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

theorem Integral.energy (hi : W.Integral H I) : fieldEnergy H P ≠ ∞ := by
  let _ := ξ.isProbability
  obtain ⟨hp,h,he,_⟩ := hi
  exact (fieldEnergy_ne_top_iff hp.measurable).mpr ((Lp.memLp h.val).ae_eq he.symm)

theorem indicator_energy {S : Set (ST d × Ω)} (he : fieldEnergy H P ≠ ∞) :
    fieldEnergy (S.indicator H) P ≠ ∞ := by
  refine ne_top_of_le_ne_top he (lintegral_mono fun ω => lintegral_mono fun y => ?_)
  by_cases hy : (y,ω) ∈ S <;> simp [hy]

theorem dominated_norm (hp : ξ.Predictable H) (he : fieldEnergy H P ≠ ∞)
    {S : ℕ → Field d Ω} (hs : ∀ n, ξ.Predictable (S n))
    (hb : ∀ n z, |S n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (S n) 2 ((base d).prod P)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  rw [fieldEnergy_prod hp.measurable] at he
  have hm n := (hs n).measurable
  have h : Tendsto (fun n => ∫⁻ z, ‖S n z‖ₑ ^ (2:ℝ) ∂(base d).prod P)
      atTop (𝓝 (∫⁻ _ : ST d × Ω, (0:ℝ≥0∞) ∂(base d).prod P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun z => ‖H z‖ₑ ^ (2:ℝ))
      (fun n => (hm n).eNorm.pow_const _) (fun n => ae_of_all _ fun z => ?_) he
      (ae_of_all _ fun z => ?_)
    · apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb n z)
    · simpa only [eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
        using (ht z).eNorm.ennrpow_const (2:ℝ)
  rw [lintegral_zero] at h
  have hnorm n : eLpNorm (S n) 2 ((base d).prod P) =
      (∫⁻ z, ‖S n z‖ₑ ^ (2:ℝ) ∂(base d).prod P) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hm n).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [hnorm]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
    using h.ennrpow_const (1/2:ℝ)

theorem dominated_probability (hp : ξ.Predictable H) (he : fieldEnergy H P ≠ ∞)
    {S : ℕ → Field d Ω} {K : ℕ → Ω → ℝ} (hs : ∀ n, W.Integral (S n) (K n))
    (hi : W.Integral G I) (hb : ∀ n z, |G z - S n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 (G z))) :
    TendstoInMeasure P K atTop I := by
  have hu := dominated_norm hp he (fun n => (hi.sub (hs n)).1) hb
    (fun z => by simpa only [Pi.sub_apply,sub_self]
      using (tendsto_const_nhds (x := G z)).sub (ht z))
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
  refine hu.congr fun n => ?_
  rw [← (hi.sub (hs n)).isometry,eLpNorm_sub_comm]

private theorem agree_step (hp : ξ.Predictable H) (n : ℕ) (s : ℝ≥0)
    (hi : W.Integral G I) {F : Field d Ω} (hj : W.Integral F J)
    (he : ∀ z, z ∉ afterExcess H n s → G z = F z) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≤ n → I ω = J ω := by
  let A := excess H n s
  have hm : MeasurableSet[ξ.F s] A := measurable_excess hp n s
  have hzero (z) (hz : z.1.1 ≤ (s:ℝ)) : (G-F) z = 0 := by
    rw [Pi.sub_apply,he z (fun h => not_lt_of_ge hz h.1),sub_self]
  have hrest : (Prod.snd ⁻¹' A).indicator (G-F) = G-F := by
    funext z
    by_cases hz : z.2 ∈ A
    · exact indicator_of_mem (show z ∈ Prod.snd ⁻¹' A from hz) _
    · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' A from hz),Pi.sub_apply,
        he z (fun h => hz h.2),sub_self]
  have hd := hi.sub hj
  have hf := hd.pullout hm hzero (by rw [hrest]; exact hd.1)
  rw [hrest] at hf
  filter_upwards [hd.unique hf] with ω hω
  intro h
  have ha : ω ∉ A := fun h' =>
    not_lt_of_ge ((lintegral_mono' Measure.restrict_le_self le_rfl).trans h) h'
  rw [indicator_of_notMem ha,Pi.sub_apply] at hω
  exact sub_eq_zero.mp hω

/-- Restricting the integrand to the interval before an energy excess
preserves its value on paths whose total energy stays within the budget. -/
theorem Integral.stopped_eq (hp : ξ.Predictable H) (n : ℕ)
    (hi : W.Integral G I) (hj : W.Integral ((stopRegion H n).indicator G) J) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≤ n → I ω = J ω := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let s := fun i => (q i : ℝ).toNNReal
  let S := fun k : ℕ => {z | ∀ i < k, z ∉ afterExcess H n (s i)}
  have hS : ∀ k, ξ.PredictableRegion (S k) := by
    intro k
    have he : S k = ⋂ i, ⋂ _ : i < k, (afterExcess H n (s i))ᶜ := by
      ext z
      simp [S]
    rw [he]
    refine ⟨MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (predictable_afterExcess hp n (s i)).measurable.compl,?_⟩
    simp only [preimage_iInter,preimage_compl]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (predictable_afterExcess hp n (s i)).predictable.compl
  choose K hk using fun k => W.exists_integral ((hS k).indicator hi.1) (indicator_energy hi.energy)
  have hagree k : ∀ᵐ ω ∂P, pathEnergy H ω ≤ n → K k ω = K (k+1) ω := by
    refine agree_step hp n (s k) (hk k) (hk (k+1)) ?_
    intro z hz
    have he : z ∈ S (k+1) ↔ z ∈ S k := by
      constructor
      · exact fun h i hi => h i (Nat.lt_succ_of_lt hi)
      · intro h i hi
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h'
        · exact hz
        · exact h i h'
    by_cases hy : z ∈ S k
    · rw [indicator_of_mem hy,indicator_of_mem (he.mpr hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt he.mp hy)]
  have hlim : TendstoInMeasure P K atTop J := by
    apply dominated_probability hi.1 hi.energy hk hj
    · intro k z
      simp only [indicator]
      split_ifs <;> simp
    · intro z
      apply tendsto_const_nhds.congr'
      by_cases hz : z ∈ stopRegion H n
      · have hnot : ∀ i, z ∉ afterExcess H n (s i) := by
          intro i h
          have hn : z ∈ (stopRegion H n)ᶜ :=
            (stopRegion_compl H n).symm ▸ (mem_iUnion.mpr ⟨q i,h⟩)
          exact hn hz
        exact Eventually.of_forall fun k => by
          dsimp only
          rw [indicator_of_mem hz,indicator_of_mem (show z ∈ S k from fun i _ => hnot i)]
      · obtain ⟨r,hr⟩ := mem_iUnion.mp (show z ∈ ⋃ r : ℚ, afterExcess H n (r:ℝ).toNNReal by
          rw [← stopRegion_compl]; exact hz)
        obtain ⟨i,rfl⟩ := hq r
        filter_upwards [eventually_gt_atTop i] with k hk
        rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ S k from fun h => h i hk hr)]
  have h0 : K 0 =ᵐ[P] I := by
    have he : S 0 = univ := by ext; simp [S]
    have h := hk 0
    rw [he,indicator_univ] at h
    exact h.unique hi
  obtain ⟨l,_,hl⟩ := hlim.exists_seq_tendsto_ae
  filter_upwards [h0,ae_all_iff.mpr hagree,hl] with ω hz hω hl'
  intro h
  have hu : ∀ k, K k ω = I ω := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => exact (hω k h).symm.trans ih
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (hu (l i)).symm) hl'

end LevyIntegration.Noise.GaussianWhite
