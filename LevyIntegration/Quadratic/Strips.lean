module

public import LevyIntegration.Quadratic.Continuous
public import LevyIntegration.Gaussian.CellLocal
public import LevyIntegration.Gaussian.Version
import all LevyIntegration.Gaussian.CellLocal
import all LevyIntegration.Ito.Grid
import all LevyIntegration.Process.Uniform

@[expose] public section

/-! # Time strips through a finite spatial window -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

/-- Extend a process to the real line by its initial value on negative times. -/
def realPath (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := X t.toNNReal ω

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {D : Set (Space d)}

def strips (hT : 0 < T) (hd : MeasurableSet D) (n : ℕ) :
    CellPartition (Ioc 0 T ×ˢ D) (n+1) where
  cell i := Ioc (itoNode T n i) (itoNode T n (i.val+1)) ×ˢ D
  meas _ := measurableSet_Ioc.prod hd
  disj := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj => h (Fin.ext (grid_cell_unique hT hi.1 hj.1))
  cover y hy := by
    obtain ⟨i,hi,h⟩ := grid_cell hy.1 n
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,h,hy.2⟩
  sub i := by
    rintro y ⟨⟨hl,hu⟩,hy⟩
    exact ⟨⟨(itoNode_mem hT i.isLt.le).1.trans_lt hl,
      hu.trans (itoNode_mem hT (show i.val+1 ≤ n+1 from i.isLt)).2⟩,hy⟩

private theorem small_strips (hT : 0 < T) (hd : MeasurableSet D) (hf : volume D ≠ ∞)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ j i,
      base d ((strips hT hd (k (l j))).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹ := by
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp ((itoMesh_tendsto T).comp hk.tendsto_atTop)
  have hl := ENNReal.Tendsto.mul_const ht (.inr hf)
  rw [ENNReal.ofReal_zero,zero_mul] at hl
  have hb (j : ℕ) : ∃ N, ∀ m ≥ N,
      ENNReal.ofReal (itoMesh T (k m)) * volume D ≤ ((j:ℝ≥0∞) + 1)⁻¹ :=
    eventually_atTop.mp (hl.eventually_le_const (ENNReal.inv_pos.mpr (by simp)))
  choose N hN using hb
  obtain ⟨l,hl,h⟩ := strict_dominating N
  refine ⟨l,hl,fun j i => ?_⟩
  simp only [strips,base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc]
  rw [inter_eq_left.mpr (show Ioc (itoNode T (k (l j)) i)
      (itoNode T (k (l j)) (i.val+1)) ⊆ Ioi 0 from
    fun _ hy => (itoNode_mem hT i.isLt.le).1.trans_lt hy.1),
    Real.volume_Ioc,itoNode_succ,add_sub_cancel_left]
  exact hN j _ (h j)

private theorem strip_increment (hx : W.IsProcess H X)
    (hT : 0 < T) (hd : MeasurableSet D) (hs : ∀ z, z.1.2 ∉ D → H z = 0)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (i : Fin (n+1)) :
    W.LocalIntegral ((Prod.fst ⁻¹' (strips hT hd n).cell i).indicator (upTo t.toNNReal H))
      (fun ω => delta T (fun s => realPath X ω (min s t)) n i) := by
  let a := itoNode T n i
  let b := itoNode T n (i.val+1)
  have ha : 0 ≤ a := (itoNode_mem hT i.isLt.le).1
  have hab : a ≤ b := ((itoNode_mono hT n) i.val.lt_succ_self).le
  have he : (Prod.fst ⁻¹' (strips hT hd n).cell i).indicator (upTo t.toNNReal H) =
      upTo (min b t).toNNReal H - upTo (min a t).toNNReal H := by
    funext z
    change (Prod.fst ⁻¹' (Ioc a b ×ˢ D)).indicator _ z = _
    simp only [upTo,indicator,mem_preimage,mem_prod,mem_Ioc,mem_ofPred_eq,Pi.sub_apply,
      Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (le_min ha ht),
      Real.coe_toNNReal _ (le_min (ha.trans hab) ht),le_min_iff]
    by_cases hz : z.1.2 ∈ D
    · split_ifs <;> grind
    · simp [hs z hz]
  rw [he]
  exact (hx.value _).sub (hx.value _)

theorem IsProcess.clampSum (hx : W.IsProcess H X)
    (hT : 0 < T) (hd : MeasurableSet D) (hf : volume D ≠ ∞)
    (hs : ∀ z, z.1.2 ∉ D → H z = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TendstoInMeasure P (fun n ω => Ito.clampSum T (realPath X ω) t n)
      atTop (fun ω => realPath (bracket H H) ω t) := by
  let _ := ξ.isProbability
  have hm (n) : AEStronglyMeasurable (fun ω => Ito.clampSum T (realPath X ω) t n) P := by
    apply Measurable.aestronglyMeasurable
    have hm (t : ℝ≥0) : Measurable (X t) := hx.adapted.measurable
    unfold Ito.clampSum qsum delta realPath
    fun_prop
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro k hk
  obtain ⟨l,hl,hc⟩ := small_strips (d := d) hT hd hf hk
  have hvol : base d (Ioc 0 T ×ˢ D) ≠ ∞ := by
    rw [base,Measure.prod_prod]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top
      (by rw [Real.volume_Ioc]; simp) (Measure.restrict_le_self _)) hf
  have hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ Ioc 0 T ×ˢ D → upTo t.toNNReal H z = 0 := by
    filter_upwards with z
    intro hz
    by_cases h : z.1.2 ∈ D
    · apply indicator_of_notMem
      intro hu
      apply hz
      have hu' : 0 < z.1.1 ∧ z.1.1 ≤ (t.toNNReal : ℝ) := hu
      rw [Real.coe_toNNReal t ht.1] at hu'
      exact ⟨⟨hu'.1,hu'.2.trans ht.2⟩,h⟩
    · simp [upTo,indicator,hs z h]
  have hu := cell_local_quadratic_variation_inMeasure
    (fun j => strips hT hd (k (l j))) hvol (measurableSet_Ioc.prod hd) hc
    (hx.predictable.upTo t.toNNReal) (hx.finite t.toNNReal) hD
    (fun j i => strip_increment hx hT hd hs ht.1 (k (l j)) i)
  obtain ⟨u,hu',hv⟩ := hu.exists_seq_tendsto_ae
  refine ⟨l ∘ u,hl.comp hu',?_⟩
  filter_upwards [hv] with ω hω
  simpa only [realPath,bracket,diagonal_covariation (hx.predictable.upTo _),Ito.clampSum,
    qsum,comp_apply,← Fin.sum_univ_eq_sum_range] using hω

end GaussianWhite
end LevyIntegration.Noise
