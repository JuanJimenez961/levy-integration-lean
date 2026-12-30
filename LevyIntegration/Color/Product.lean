module

public import LevyIntegration.Color.Domination
import all LevyIntegration.DominatedMean

@[expose] public section

/-! # Time-dependent predictable multipliers commute with completed coloring -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {F : ℕ → Field d Ω} {L : Field d Ω}

/-- Independence of the spatial coordinate, pointwise. -/
def TimeField (L : Field d Ω) : Prop :=
  ∀ t ω x y, L ((t,x),ω) = L ((t,y),ω)

omit m in
theorem TimeField.color_mul (hl : TimeField L) (κ : Space d → ℝ) (H : Field d Ω) :
    color κ (L*H) = L * color κ H := by
  funext z
  simp only [color,spatial,Pi.mul_apply,mul_assoc,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hl _ _ x z.1.2])

private theorem simple_time_mul (hl : ξ.Predictable L) (n : ℕ) (hs : ξ.SimpleField H) :
    ξ.SimpleField ((inward n ∘ L) * H) := by
  have hm : Measurable (inward n) :=
    (lower n).measurable.sub ((lower n).measurable.comp measurable_neg)
  obtain ⟨D,hd,hf,hz⟩ := hs.2.2
  have h := (lower n).finite_range
  refine ⟨(hl.comp hm).mul hs.1,
    (Set.Finite.image2 (· * ·) (Set.Finite.image2 (· - ·) h h) hs.2.1).subset ?_,
    D,hd,hf,fun z h => by simp only [Pi.mul_apply,hz z h,mul_zero]⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨_,⟨_,mem_range_self (L z),_,mem_range_self (-L z),rfl⟩,_,mem_range_self z,rfl⟩

theorem cap_of_approx (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hc : ColorLimit ξ κ H G) (hf : ∀ n, ξ.SimpleField (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|) (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    Tendsto (fun n => capEnergy (color κ (F n)-G) P) atTop (𝓝 0) := by
  have hi := (W.pure_integrable_iff_tested hk hκ hc.source).mpr hc.tested
  have hs := hi.smul (W.colored_order_continuous 0 hk hκ) hc.source 2
  have hu := (W.pure_integrable_iff_tested hk hκ (hc.source.smul 2)).mp hs
  refine hc.limit hf (W.tested_dominated hk hκ (hc.source.smul 2) hu
    (fun n => hc.source.sub (hf n).1) (fun n z => ?_) (fun z => ?_))
  · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)]
    exact (abs_sub _ _).trans (by linarith [hb n z])
  · simpa using (tendsto_const_nhds (x := H z)).sub (ht z)

theorem ColorLimit.pointwise (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hc : ColorLimit ξ κ H G) :
    ∃ F : ℕ → Field d Ω, (∀ n, ξ.SimpleField (F n)) ∧ (∀ n z, |F n z| ≤ |H z|) ∧
      (∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) ∧
      ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Tendsto (fun n => color κ (F n) (y,ω)) atTop (𝓝 (G (y,ω))) := by
  obtain ⟨S,hs,hb,he,ht⟩ := ξ.simple_dominated hc.source
  have hl := W.tested_dominated hk hκ hc.source hc.tested (fun n => hc.source.sub (hs n).1)
    he (fun z => by simpa using (tendsto_const_nhds (x := H z)).sub (ht z))
  obtain ⟨φ,U,hφ,hu,h⟩ := pointwise_subsequence (fun n => (hs n).1.color hk)
    (W.cap_color_cauchy hk hκ hc.source hs hl)
  refine ⟨fun n => S (φ n),fun n => hs _,fun n => hb _,fun z => (ht z).comp hφ.tendsto_atTop,?_⟩
  have hz : capEnergy (U-G) P = 0 := by
    refine nonpos_iff_eq_zero.mp ((cap_fatou (fun n => ((hs (φ n)).1.color hk).sub hc.target)
      ?_).trans_eq ((hc.limit hs hl).comp hφ.tendsto_atTop).liminf_eq)
    filter_upwards [h] with ω hω
    filter_upwards [hω] with y hy
    exact hy.sub tendsto_const_nhds
  let _ := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have heq : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, U (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae (cap_zero_ae hu hc.target hz))
  filter_upwards [h,heq] with ω hω heω
  filter_upwards [hω,heω] with y hy hey
  exact hey ▸ hy

theorem ColorLimit.mul_of_tested (hc : ColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (hl : ξ.Predictable L) (hL : TimeField L)
    (hi : TestedIntegrable ξ κ (L*H)) : ColorLimit ξ κ (L*H) (L*G) := by
  obtain ⟨U,hu⟩ := W.exists_colorLimit hk hκ (hl.mul hc.source) hi
  obtain ⟨S,hs,hb,ht,hp⟩ := hc.pointwise W hk hκ
  let V := fun n => (inward n ∘ L) * S n
  have hv n : ξ.SimpleField (V n) := simple_time_mul hl n (hs n)
  have hd n z : |V n z| ≤ |(L*H) z| := by
    simp only [V,Pi.mul_apply,comp_apply,abs_mul]
    exact mul_le_mul (inward_bounds _ _).1 (hb n z) (abs_nonneg _) (abs_nonneg _)
  have ht' z : Tendsto (fun n => V n z) atTop (𝓝 ((L*H) z)) :=
    (inward_tendsto _).mul (ht z)
  have hh := W.cap_of_approx hk hκ hu hv hd ht'
  have he (n) : color κ (V n) = (inward n ∘ L) * color κ (S n) :=
    TimeField.color_mul (L := inward n ∘ L) (fun t ω x y =>
      congrArg (inward n) (hL t ω x y)) _ _
  have hz : capEnergy (L*G-U) P = 0 := by
    refine nonpos_iff_eq_zero.mp ((cap_fatou (fun n => ((hv n).1.color hk).sub hu.target)
      ?_).trans_eq hh.liminf_eq)
    filter_upwards [hp] with ω hω
    filter_upwards [hω] with y hy
    simp only [he,Pi.sub_apply,Pi.mul_apply,comp_apply]
    exact ((inward_tendsto _).mul hy).sub tendsto_const_nhds
  exact hu.congr (hl.mul hc.target) (cap_zero_ae (hl.mul hc.target) hu.target hz).symm

theorem ColorLimit.mul (hc : ColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (hl : ξ.Predictable L) (hL : TimeField L)
    (hb : PathDominated P (L*H) H) : ColorLimit ξ κ (L*H) (L*G) :=
  hc.mul_of_tested W hk hκ hl hL
    (W.tested_of_pathDominated hk hκ hc.source (hl.mul hc.source) hc.tested hb)

end GaussianWhite
end LevyIntegration.Noise
