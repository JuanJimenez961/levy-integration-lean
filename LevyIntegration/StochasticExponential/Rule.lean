module

public import LevyIntegration.StochasticExponential.Correction
public import LevyIntegration.StochasticExponential.Uniqueness

@[expose] public section

/-! # Product rule with a signed jump factor and an exponential correction

The only stochastic limit required below is the left-endpoint sum against
R. All remaining terms are determined by absolutely convergent jump series
and an integral against an atomless clock. The two continuous correction terms cancel.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

variable {c U P R j p : ℝ → ℝ}

def Decomposition (U R c j : ℝ → ℝ) (μ : Measure ℝ := volume) : Prop :=
  Atomic (fun t => U t - R t + primitive μ (fun s => leftLim U s * c s) t) j

theorem left_mul (hx : IsCadlag X) (hy : IsCadlag Y) (s : ℝ) :
    leftLim (X * Y) s = leftLim X s * leftLim Y s :=
  leftLim_eq_of_tendsto ((hx.tendsto_nhdsLT_leftLim s).mul (hy.tendsto_nhdsLT_leftLim s))

theorem left_one (s : ℝ) : leftLim (fun _ : ℝ => (1:ℝ)) s = 1 :=
  leftLim_eq_of_tendsto tendsto_const_nhds

variable {μ : Measure ℝ} [NullSingletonClass μ]

theorem Decomposition.rule (hu : IsCadlag U) (hp : IsCadlag P)
    (hc : LocalDensity c μ) (hj : Decomposition U R c j μ) (h : Atomic P p) (hT : 0 < T) :
    Tendsto (cells T (fun l r => P l * correction μ c l * (R r - R l))) atTop
      (𝓝 (P T * correction μ c T * U T - P 0 * U 0 -
        (∑' s : Ioc 0 T, leftLim P s * correction μ c s * j s) -
        (∑' s : Ioc 0 T, U s * correction μ c s * p s))) := by
  let A := correction μ c
  let D := primitive μ (fun s => leftLim U s * c s)
  have ha : IsCadlag A := hc.continuous.isCadlag
  have h₁ := Atomic.tagged hj hT (hp.mul ha) (continuous_const (y := (1:ℝ))).isCadlag
  have h₂ := h.tagged hT (continuous_const (y := (1:ℝ))).isCadlag (hu.mul ha)
  have hd := (hc.drift_limit hu hp hT).sub (hc.correction_limit hu hp hT)
  simp only [left_mul hp ha,show ∀ s, leftLim A s = A s from hc.left,
    left_one,Pi.mul_apply,mul_one,one_mul] at h₁ h₂
  have ht := ((tendsto_const_nhds (x := P T * A T * U T - P 0 * U 0)
    (f := atTop (α := ℕ))).sub h₁).sub h₂
  have he := ht.add hd
  rw [sub_self,add_zero] at he
  apply he.congr
  intro n
  have het := cells_telescope T (fun s => P s * A s * U s) n
  rw [show A 0 = 1 from correction_zero _ _,mul_one] at het
  rw [← het]
  unfold cells
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [A,D]
  ring

theorem reverse_rule (hu : IsCadlag U) (h₀ : U 0 = 1) (hc : LocalDensity c μ)
    (hg : LocalSum g) (hj : Decomposition U (fun _ => 0) c (fun s => leftLim U s * g s) μ) :
    ∀ t, 0 ≤ t → U t * correction μ c t = product g t := by
  have ha := hc.continuous.isCadlag
  have h₁ : Atomic (fun _ => 1) (fun _ => 0) := by
    intro t _
    simp
  refine hg.unique (hu.mul ha) ?_
  intro t ht
  rcases ht.eq_or_lt with h|ht
  · simp [← h,h₀]
  have h := Decomposition.rule hu continuous_const.isCadlag hc hj h₁ ht
  simp only [sub_zero,sub_self,mul_zero,tsum_zero,left_one,one_mul,h₀] at h
  unfold cells at h
  simp only [Finset.sum_const_zero] at h
  have he := tendsto_nhds_unique h tendsto_const_nhds
  have hs := summable_subtype_iff_indicator.mpr (hg.mul_left (hu.mul ha) t)
  have hz : (∑' s : Ioc 0 t, leftLim (U * correction μ c) s * g s) =
      U t * correction μ c t - 1 := by
    rw [mul_comm (U t),sub_eq_zero.mp he]
    apply tsum_congr
    intro s
    rw [left_mul hu ha,hc.left]
    ring
  rw [← hz]
  exact hs.hasSum

def growth (X : ℝ → ℝ) (s : ℝ) := Real.exp (X s)

def residual (X : ℝ → ℝ) (s : ℝ) :=
  growth X s - Real.exp (leftLim X s) - Real.exp (leftLim X s) * pathDelta X s

theorem residual_eq (X : ℝ → ℝ) (s : ℝ) :
    residual X s = -(growth X s * factors X s) := by
  have he : Real.exp (X s) * Real.exp (-(X s - leftLim X s)) = Real.exp (leftLim X s) := by
    rw [← Real.exp_add,show X s + -(X s - leftLim X s) = leftLim X s by ring]
  unfold residual growth factors ddFactor pathDelta
  linear_combination (1 + (X s - leftLim X s)) * he

theorem forward_rule (hx : IsCadlag X) (h₀ : X 0 = 0) (hc : LocalDensity c μ)
    (hs : SquareJumps X) (hj : Decomposition (growth X) R c (residual X) μ) (hT : 0 < T) :
    let P := product (factors X)
    Tendsto (cells T (fun l r => P l * correction μ c l * (R r - R l))) atTop
      (𝓝 (P T * correction μ c T * growth X T - 1)) := by
  have hg : IsCadlag (growth X) := hx.continuous_comp Real.continuous_exp
  let P := product (factors X)
  have he : (∑' s : Ioc 0 T, leftLim P s * correction μ c s * residual X s) =
      -(∑' s : Ioc 0 T, growth X s * correction μ c s * (leftLim P s * factors X s)) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro s
    rw [residual_eq]
    ring
  have h := Decomposition.rule hg hs.factors.cadlag hc hj hs.factors.atomic hT
  have h' : growth X 0 = 1 := by simp [growth,h₀]
  rw [he,product_zero,h',one_mul,sub_neg_eq_add,add_sub_cancel_right] at h
  exact h

end LevyIntegration.Exponential
