module

public import LevyIntegration.Pair.Bracket
public import LevyIntegration.Gaussian.CellSign
import all LevyIntegration.Gaussian.CellSign
import all LevyIntegration.SignMean

@[expose] public section

/-! # Quadratic bounds from the Daniell mean of the original tests -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace SimpleRule

open GaussianWhite

variable (D : ξ.SimpleRule) {n : ℕ} {U : Set (ST d)}

theorem value_zero (h : D.value H I) (hs : ξ.SimpleField H) : D.value 0 0 := by
  simpa using D.sub hs hs h h

theorem value_add (hs : ξ.SimpleField H) (ht : ξ.SimpleField G)
    (hi : D.value H I) (hj : D.value G J) : D.value (H+G) (I+J) := by
  have hz := D.value_zero hi hs
  simpa only [zero_sub,sub_neg_eq_add] using
    D.sub hs (ξ.simpleField_zero.sub ht) hi (D.sub ξ.simpleField_zero ht hz hj)

theorem value_sum {ι : Type*} {F : ι → Field d Ω} {Z : ι → Ω → ℝ}
    (hz : D.value 0 0) (hs : ∀ i, ξ.SimpleField (F i)) (hi : ∀ i, D.value (F i) (Z i))
    (s : Finset ι) : D.value (∑ i ∈ s, F i) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact D.value_add (hs i) (ξ.simpleField_finsetSum s (fun j _ => hs j)) (hi i) ih

theorem sign_estimate (hz : D.value 0 0) (C : CellPartition U n) (hs : ξ.SimpleField H)
    (V : Fin n → Ω → ℝ) (hv : ∀ i, D.value ((Prod.fst ⁻¹' C.cell i).indicator H) (V i)) :
    (∫⁻ ω, min 1 (∑ i, ‖V i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ 100 * D.mean H := by
  apply sign_cap_bound
  intro s
  let c := fun i => if s i then (1:ℝ) else -1
  let F := fun i => c i • (Prod.fst ⁻¹' C.cell i).indicator H
  have hf (i) : ξ.SimpleField (F i) := (hs.cell (C.meas i)).smul _
  have hi (i) : D.value (F i) (c i • V i) := by
    unfold F c
    split
    · simpa using hv i
    simpa using D.sub ξ.simpleField_zero (hs.cell (C.meas i)) hz (hv i)
  have hu := D.value_sum hz hf hi Finset.univ
  have he : (fun ω => ∑ i, if s i then V i ω else -V i ω) = ∑ i, c i • V i := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [← he] at hu
  have hm := ξ.simpleField_finsetSum Finset.univ (fun i _ => hf i)
  refine ⟨aemeasurable_const.min (D.measurable hm hu).eNorm,?_⟩
  exact le_iSup_of_le _ (le_iSup_of_le hm (le_iSup_of_le (signed_field_dom C s)
    (le_iSup_of_le _ (le_iSup_of_le hu le_rfl))))

end SimpleRule

open GaussianWhite

theorem SimpleField.restrict_time (hs : ξ.SimpleField H) (t : ℝ≥0) :
    ξ.SimpleField (upTo t H) :=
  hs.cell (D := {y : ST d | 0 < y.1 ∧ y.1 ≤ (t:ℝ)})
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))

namespace SimpleRule

variable (D : ξ.SimpleRule)

theorem qsum_bound (hs : ξ.SimpleField H)
    (hx : ∀ t, D.value (upTo t H) (X t)) (hT : 0 < T) (n : ℕ) :
    (∫⁻ ω, min 1 (ENNReal.ofReal (qsum T (realPath X ω) n (n+1))) ∂P) ≤ 100 * D.mean H := by
  let C := strips (d := d) hT MeasurableSet.univ n
  let V := fun (i : Fin (n+1)) (ω : Ω) => delta T (realPath X ω) n i
  have hv (i : Fin (n+1)) : D.value ((Prod.fst ⁻¹' C.cell i).indicator H) (V i) := by
    let a := itoNode T n i
    let b := itoNode T n (i.val+1)
    have ha : 0 ≤ a := (itoNode_mem hT i.isLt.le).1
    have hab : a ≤ b := ((itoNode_mono hT n) i.val.lt_succ_self).le
    have he : (Prod.fst ⁻¹' C.cell i).indicator H = upTo b.toNNReal H - upTo a.toNNReal H := by
      funext z
      change (Prod.fst ⁻¹' (Ioc a b ×ˢ univ)).indicator H z = _
      simp only [upTo,indicator,mem_preimage,mem_prod,mem_Ioc,mem_univ,and_true,mem_ofPred_eq,
        Pi.sub_apply,Real.coe_toNNReal _ ha,Real.coe_toNNReal _ (ha.trans hab)]
      split_ifs <;> grind
    rw [he]
    exact D.sub (hs.restrict_time _) (hs.restrict_time _) (hx _) (hx _)
  refine le_trans (lintegral_mono ?_)
    (D.sign_estimate (D.value_zero (hx 0) (hs.restrict_time _)) C hs V hv)
  intro ω
  simp only [qsum,← Fin.sum_univ_eq_sum_range]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine min_le_min le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem variation_bound (hs : ξ.SimpleField H) (hx : ∀ t, D.value (upTo t H) (X t))
    (ha : Adapted ξ.F X) (hT : 0 < T) {A : Ω → ℝ → ℝ}
    (hq : GridVariation P T (realPath X) A) :
    (∫⁻ ω, min 1 (ENNReal.ofReal (A ω T)) ∂P) ≤ 100 * D.mean H := by
  have := ξ.isProbability
  obtain ⟨k,_,hk⟩ := hq.exists_seq_tendsto_ae
  let L := fun j ω => min 1 (ENNReal.ofReal (qsum T (realPath X ω) (k j) (k j+1)))
  have hm (j) : Measurable (L j) := by
    have h (t) : Measurable (fun ω => realPath X ω t) := ha.measurable
    exact measurable_const.min ((Finset.measurable_fun_sum _ fun i _ =>
      ((h _).sub (h _)).pow_const (2:ℕ)).ennreal_ofReal)
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (μ := P) (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun j => D.qsum_bound hs hx hT (k j)).frequently))
  filter_upwards [hk] with ω hω
  have ht := (prefixError_iff (T := T) (k := k) (X := fun _ => realPath X ω) (A := fun _ => A ω)).mp
    hω (fun j => k j + 1) (fun _ => le_rfl)
  simp only [itoNode_last] at ht
  have hl := ht.add_const (A ω T)
  simp only [sub_add_cancel,zero_add] at hl
  exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min (ENNReal.tendsto_ofReal hl)).liminf_eq.ge

end SimpleRule

end LevyIntegration.Noise
