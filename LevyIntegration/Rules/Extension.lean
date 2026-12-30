module

public import LevyIntegration.Rules.Dominated

@[expose] public section

/-! # Algebra and convergence of extended integral values -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem extension_of_simple (D : ξ.SimpleRule) (hs : ξ.SimpleField S) (hi : D.value S I) :
    D.Extension S I := by
  let _ := ξ.isProbability
  refine ⟨fun _ => S,fun _ => I,fun _ => hs,fun _ => hi,?_,?_⟩
  · simp only [sub_self,D.outerMean_eq ξ.simpleField_zero.1,D.mean_zero]
    exact tendsto_const_nhds
  · exact tendstoInMeasure_of_tendsto_ae (fun _ => (D.measurable hs hi).aestronglyMeasurable)
      (ae_of_all _ fun _ => tendsto_const_nhds)

theorem extension_zero (D : ξ.SimpleRule) : D.Extension 0 0 :=
  D.extension_of_simple ξ.simpleField_zero D.value_zero

theorem Extension.aemeasurable (hi : D.Extension H I) : AEMeasurable I P := by
  obtain ⟨_,_,hs,hk,_,ht⟩ := hi
  exact ht.aemeasurable fun n => D.measurable (hs n) (hk n)

theorem Extension.congr (hi : D.Extension H I) (he : I =ᵐ[P] J) : D.Extension H J := by
  obtain ⟨S,K,hs,hk,hm,ht⟩ := hi
  exact ⟨S,K,hs,hk,hm,ht.congr_right he⟩

theorem Extension.sub (hi : D.Extension H I) (hj : D.Extension G J)
    (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    D.Extension (H-G) (I-J) := by
  obtain ⟨S,K,hs,hk,hm,h1⟩ := hi
  obtain ⟨T,L,ht,hl,hn,h2⟩ := hj
  refine ⟨fun j => S j - T j,fun j => K j - L j,fun j => (hs j).sub (ht j),
    fun j => D.sub (hs j) (ht j) (hk j) (hl j),?_,tendstoInMeasure_sub_real h1 h2⟩
  simp only [fun j => D.outerMean_eq (hp.sub (hs j).1)] at hm
  simp only [fun j => D.outerMean_eq (hg.sub (ht j).1)] at hn
  have h := hm.add hn
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun j => ?_)
  change D.outerMean (H-G-(S j-T j)) ≤ _
  rw [D.outerMean_eq ((hp.sub hg).sub ((hs j).1.sub (ht j).1)),sub_sub_sub_comm]
  exact hd.mean_sub_le (hp.sub (hs j).1) _

theorem Extension.add (hi : D.Extension H I) (hj : D.Extension G J)
    (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    D.Extension (H+G) (I+J) := by
  have hz := ξ.simpleField_zero.1
  simpa only [zero_sub,sub_neg_eq_add] using
    hi.sub (D.extension_zero.sub hj hd hz hg) hd hp (hz.sub hg)

theorem Extension.mean_bound (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ D.mean H := by
  obtain ⟨S,hs,hb,he,ht⟩ := ξ.simple_dominated hp
  choose X hx using fun n => D.exists_value _ (hs n)
  have hl := hi.tendsto hp hs hx (hi.integrable.approximation hd hp hs he ht)
  obtain ⟨φ,_,hφ⟩ := hl.exists_seq_tendsto_ae
  let U := fun n ω => min 1 ‖X (φ n) ω‖ₑ
  have hu n : AEMeasurable (U n) P :=
    aemeasurable_const.min (D.measurable (hs _) (hx _)).eNorm
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hu).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      D.cap_le (hs (φ n)) (hx (φ n)) (hb (φ n))).frequently))
  filter_upwards [hφ] with ω hω
  exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.ge

theorem Extension.tendsto_of_mean (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hf : ∀ n, ξ.Predictable (F n)) (hk : ∀ n, D.Extension (F n) (K n))
    (ht : Tendsto (fun n => D.mean (F n-H)) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  have hu n := (hk n).sub hi hd (hf n) hp
  have h : TendstoInMeasure P (fun n => K n - I) atTop (fun _ => 0) :=
    in_measure_of_mean (fun n => (hu n).aemeasurable)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
        (fun n => (hu n).mean_bound hd ((hf n).sub hp)))
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  simpa only [Pi.sub_apply,sub_zero] using h ε hε

end SimpleRule
end LevyIntegration.Noise
