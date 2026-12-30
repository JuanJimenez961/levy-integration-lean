module

public import LevyIntegration.Quadratic.Cutoff
public import LevyIntegration.Quadratic.Gaussian
public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # Quadratic variation with jumps and a continuous summand -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {Z : ℝ≥0 → Ω → ℝ} {A : Ω → ℝ → ℝ}

private theorem cutoff_small_eq (hp : ξ.Predictable H) {n : ℕ}
    (hb : ∀ ω, ξ.mass H ω ≤ n) (j : ℕ) (t : ℝ≥0) :
    ξ.cutoffPath H j t =ᵐ[P]
      ξ.largeDrift (upTo t H) + ξ.markCutoff (smallMark H) j t := by
  have hu (ω) := (ξ.mass_upTo_le H ω t).trans (hb ω)
  have ha : ξ.admissible (upTo t H) := ae_of_all _ fun ω => ne_top_of_le_ne_top (by simp) (hu ω)
  have he := approx_split (hp.upTo t) ha (n+1) j
  have hl : ∀ᵐ ω ∂P, ω ∈ ξ.levelEvent (upTo t H) (n+1) :=
    ae_of_all _ fun ω => (hu ω).trans_lt (Nat.cast_lt.mpr n.lt_succ_self)
  have hs : ξ.stop (upTo t H) (n+1) = upTo t H := by
    funext z
    exact (stopped_eq_of_mass_lt (ξ := ξ) (H := upTo t H) (ω := z.2) (n := n+1)
      ((hu z.2).trans_lt (Nat.cast_lt.mpr n.lt_succ_self)) z.1).symm
  have hq : ξ.small (upTo t H) (n+1) = markUpTo t (smallMark H) :=
    (congrArg smallMark hs).trans (smallMark_upTo H t)
  rw [Measure.restrict_eq_self_of_ae_mem hl] at he
  simpa only [cutoffPath,markCutoff,markUpTo_retain,hq,EventuallyEq,Pi.add_apply] using he

private theorem cutoff_residual (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) (hT : 0 < T) (Z : ℝ≥0 → Ω → ℝ) (k : ℕ → ℕ) :
    TendstoInMeasure P (fun j ω => qsum T
      (realPath (Z+X) ω - realPath (Z+ξ.cutoffPath H j) ω) (k j) (k j+1))
      atTop (fun _ => 0) := by
  have he := hp.smallMark.qsum_cutoff_error (smallMark_second hp hb)
    (hx.compensated_small hp hb) (hx.small_martingale hp hb) hT k
  apply he.congr_left
  intro j
  filter_upwards [ae_all_iff.mpr fun i => cutoff_small_eq hp hb j
    (itoNode T (k j) i).toNNReal] with ω hω
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [delta,realPath,Pi.add_apply,Pi.sub_apply,hω,smallPart]
  ring

private theorem cutoff_gridVariation (hp : ξ.Predictable H) (ha : ξ.admissible H)
    (hT : 0 < T) (hz : GridVariation P T (realPath Z) A)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hA : ∀ t, AEMeasurable (fun ω => A ω t) P)
    (j : ℕ) :
    GridVariation P T (realPath (Z+ξ.cutoffPath H j)) (A + ξ.cutoffSquare H j) := by
  let _ := ξ.isProbability
  refine gridVariation_of_subseq
    (fun t => (hm _).add (approx_meas (hp.upTo t.toNNReal) (ha.locally _) j))
    (fun t => (hA t).add (cutoffSquare_measurable hp ha j t)) ?_
  intro k hk
  obtain ⟨l,hl,he⟩ := hz.extract hk
  refine ⟨l,hl,?_⟩
  filter_upwards [cutoff_prefix hp ha j hT,hc,he] with ω hω hcont ht
  exact hω (realPath Z ω) (A ω) _ (hk.comp hl)
    (hcont.comp continuous_real_toNNReal).continuousOn ht

private theorem bounded_gridVariation (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) (hT : 0 < T)
    (hz : GridVariation P T (realPath Z) A)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hA : ∀ t, AEMeasurable (fun ω => A ω t) P) :
    GridVariation P T (realPath (Z+X)) (A + realPath (ξ.jumpSquare H)) := by
  let _ := ξ.isProbability
  have ha : ξ.admissible H := ae_of_all _ fun ω => ne_top_of_le_ne_top (by simp) (hb ω)
  refine gridVariation_of_approximation hT
    (fun _ => (hm _).add (hx.adapted hp).measurable.aemeasurable)
    (fun _ => (hA _).add (hx.locally.jumpSquare_aemeasurable hp _))
    (cutoff_gridVariation hp ha hT hz hc hm hA) ?_ (fun k _ => cutoff_residual hx hp hb hT Z k)
  filter_upwards [cutoffSquare_uniform hp ha T] with ω hω
  rw [Metric.tendstoUniformlyOn_iff] at hω ⊢
  intro ε hε
  filter_upwards [hω ε hε] with j hj
  intro t ht
  simpa only [Pi.add_apply,dist_add_left] using hj t ht

/-- Adding the jump integral to a continuous process with known quadratic
variation adds exactly the raw sum of squared transformed marks. This
requires no coupling hypothesis between the processes. -/
theorem IsIntegralProcess.gridVariation_add (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hT : 0 < T) (hz : GridVariation P T (realPath Z) A)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hA : ∀ t, AEMeasurable (fun ω => A ω t) P) :
    GridVariation P T (realPath (Z+X)) (A + realPath (ξ.jumpSquare H)) := by
  let _ := ξ.isProbability
  apply gridVariation_of_cover (levelEvent_meas (hp.upTo T.toNNReal))
    (levelEvent_cover (hx.locally _)) hT
  intro n
  have ht := hp.characteristicTime n
  have hu := hx.stopped hp ht hr
  refine ⟨_,_,bounded_gridVariation hu (hp.stopAt ht)
    (fun ω => ξ.mass_stopAt_le H ω n) hT hz hc hm hA,?_⟩
  filter_upwards [ae_restrict_mem (levelEvent_meas (hp.upTo T.toNNReal) n)] with ω hω
  have hl := (ξ.le_characteristicTime H n ω T.toNNReal).mpr
    (le_of_lt (show ξ.mass _ ω < n from hω))
  rw [jumpSquare_stopped]
  constructor
  · exact fun _ h => congrArg (realPath Z ω _ + ·) (stopped_realPath_eq hl X h)
  · exact fun _ h => congrArg (A ω _ + ·) (stopped_realPath_eq hl (ξ.jumpSquare H) h)

theorem IsIntegralProcess.gridVariation (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (realPath (ξ.jumpSquare H)) := by
  have hz : GridVariation P T (realPath (0 : ℝ≥0 → Ω → ℝ)) 0 := by
    have hb (s : Finset ℕ) : (s.sup fun _ => (0:ℝ≥0)) = 0 :=
      le_antisymm (Finset.sup_le fun _ _ => le_rfl) bot_le
    simp [GridVariation,realPath,prefixError,qsum,delta,tendstoInMeasure_iff_norm,hb]
    intro ε he
    simp [not_le.mpr he]
  simpa only [zero_add] using hx.gridVariation_add hp hr hT hz
    (ae_of_all _ fun _ => continuous_const) (fun _ => aemeasurable_const) (fun _ => aemeasurable_const)

end LevyIntegration.Noise
