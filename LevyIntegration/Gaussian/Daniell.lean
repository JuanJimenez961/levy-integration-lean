module

public import LevyIntegration.Extension
public import LevyIntegration.Daniell
public import LevyIntegration.Algebra.Linear
import all LevyIntegration.SimpleFields

@[expose] public section

/-! # Daniell extension for alternative simple integral rules

The filtration determines the class of tests. Their random values can come
from different integrators on that filtration. Only the simple values enter
the mean and its extension.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {F G H : Field d Ω} {I J : Ω → ℝ}

structure SimpleRule (ξ : Noise d P) where
  value : Field d Ω → (Ω → ℝ) → Prop
  exists_value : ∀ F, ξ.SimpleField F → ∃ I, value F I
  measurable : ∀ {F I}, ξ.SimpleField F → value F I → AEMeasurable I P
  unique : ∀ {F I J}, ξ.SimpleField F → value F I → value F J → I =ᵐ[P] J
  sub : ∀ {F G I J}, ξ.SimpleField F → ξ.SimpleField G → value F I → value G J →
    value (F - G) (I - J)

namespace SimpleRule

variable (D : ξ.SimpleRule)

def mean (H : Field d Ω) : ℝ≥0∞ :=
  ⨆ (F : Field d Ω) (_ : ξ.SimpleField F) (_ : ∀ z, |F z| ≤ |H z|)
    (I : Ω → ℝ) (_ : D.value F I), ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P

def outerMean (H : Field d Ω) : ℝ≥0∞ :=
  ⨅ (K : Field d Ω) (_ : ξ.FromBelow K) (_ : ∀ z, |H z| ≤ K z), D.mean K

theorem mean_mono (h : ∀ z, |G z| ≤ |H z|) : D.mean G ≤ D.mean H := by
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hf =>
    iSup_le fun I => iSup_le fun hI => ?_
  exact le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le (fun z => (hf z).trans (h z))
    (le_iSup_of_le I (le_iSup_of_le hI le_rfl))))

theorem outerMean_eq (hp : ξ.Predictable H) : D.outerMean H = D.mean H := by
  apply le_antisymm
  · refine iInf_le_of_le (fun z => |H z|) (iInf_le_of_le (abs_fromBelow hp)
      (iInf_le_of_le (fun _ => le_rfl) (D.mean_mono fun z => ?_)))
    exact (abs_abs _).le
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun hk =>
      D.mean_mono fun z => (hk z).trans (le_abs_self _)

/-- Approximation in the Daniell mean alone, before choosing any random values. -/
def DaniellIntegrable (H : Field d Ω) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ n, ξ.SimpleField (S n)) ∧
    Tendsto (fun n => D.outerMean (H - S n)) atTop (𝓝 0)

def Extension (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ (S : ℕ → Field d Ω) (K : ℕ → Ω → ℝ), (∀ n, ξ.SimpleField (S n)) ∧
    (∀ n, D.value (S n) (K n)) ∧ Tendsto (fun n => D.outerMean (H - S n)) atTop (𝓝 0) ∧
    TendstoInMeasure P K atTop I

theorem Extension.integrable {D : ξ.SimpleRule} (hi : D.Extension H I) :
    D.DaniellIntegrable H := by
  obtain ⟨F,_,hF,_,ht,_⟩ := hi
  exact ⟨F,hF,ht⟩

theorem test_limit {S U : ℕ → Field d Ω} {K : ℕ → Ω → ℝ} (hp : ξ.Predictable H)
    (hs : ∀ n, ξ.SimpleField (S n))
    (hm : Tendsto (fun n => D.outerMean (H - S n)) atTop (𝓝 0))
    (hu : ∀ n, ξ.SimpleField (U n)) (hb : ∀ n z, |U n z| ≤ |H z - S n z|)
    (hk : ∀ n, D.value (U n) (K n)) : TendstoInMeasure P K atTop (fun _ => 0) := by
  apply in_measure_of_mean (fun n => D.measurable (hu n) (hk n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => bot_le) (fun n => ?_)
  rw [D.outerMean_eq (hp.sub (hs n).1)]
  exact le_iSup_of_le (U n) (le_iSup_of_le (hu n) (le_iSup_of_le (hb n)
    (le_iSup_of_le (K n) (le_iSup_of_le (hk n) le_rfl))))

theorem test_difference {S T : ℕ → Field d Ω} {K L : ℕ → Ω → ℝ}
    (hp : ξ.Predictable H)
    (hs : ∀ n, ξ.SimpleField (S n)) (hk : ∀ n, D.value (S n) (K n))
    (hm : Tendsto (fun n => D.outerMean (H-S n)) atTop (𝓝 0))
    (ht : ∀ n, ξ.SimpleField (T n)) (hl : ∀ n, D.value (T n) (L n))
    (hn : Tendsto (fun n => D.outerMean (H-T n)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => K n ω - L n ω) atTop (fun _ => 0) := by
  choose F G hF hG hf hg heq using fun j => split_half hp (hs j) (ht j)
  choose X hX using fun j => D.exists_value (F j) (hF j)
  choose Y hY using fun j => D.exists_value (G j) (hG j)
  have hx := D.test_limit hp hs hm hF hf hX
  have hy := D.test_limit hp ht hn hG hg hY
  have hz := tendstoInMeasure_sub_real (tendstoInMeasure_sub_real hx hy)
    (tendstoInMeasure_sub_real hy hx)
  have he (j : ℕ) : (fun ω => X j ω - Y j ω - (Y j ω - X j ω)) =ᵐ[P]
      (fun ω => K j ω - L j ω) := by
    have h := D.sub ((hF j).sub (hG j)) ((hG j).sub (hF j))
      (D.sub (hF j) (hG j) (hX j) (hY j)) (D.sub (hG j) (hF j) (hY j) (hX j))
    rw [heq j] at h
    exact D.unique ((hs j).sub (ht j)) h (D.sub (hs j) (ht j) (hk j) (hl j))
  rw [sub_self] at hz
  exact hz.congr he (Filter.EventuallyEq.refl _ _)

/-- Independence of the approximating sequence in the Daniell extension. -/
theorem Extension.tendsto {D : ξ.SimpleRule} (hi : D.Extension H I) (hp : ξ.Predictable H)
    {T : ℕ → Field d Ω} {L : ℕ → Ω → ℝ}
    (ht : ∀ n, ξ.SimpleField (T n)) (hl : ∀ n, D.value (T n) (L n))
    (hn : Tendsto (fun n => D.outerMean (H-T n)) atTop (𝓝 0)) :
    TendstoInMeasure P L atTop I := by
  obtain ⟨S,K,hs,hk,hm,hki⟩ := hi
  have hz := D.test_difference hp hs hk hm ht hl hn
  have h := tendstoInMeasure_sub_real hki hz
  simpa only [sub_sub_cancel,show (fun _ : Ω => (0:ℝ)) = 0 from rfl,sub_zero] using h

theorem Extension.unique {D : ξ.SimpleRule} (hi : D.Extension H I) (hj : D.Extension H J)
    (hp : ξ.Predictable H) : I =ᵐ[P] J := by
  obtain ⟨T,L,ht,hl,hn,hlj⟩ := hj
  exact tendstoInMeasure_ae_unique (hi.tendsto hp ht hl hn) hlj

end SimpleRule

def levyRule (ξ : Noise d P) : ξ.SimpleRule where
  value := ξ.IsIntegral
  exists_value := ξ.simple_exists
  measurable hF hi := hi.aemeasurable hF.1
  unique _ hi hj := tendstoInMeasure_ae_unique hi.2 hj.2
  sub hF hG hi hj := ξ.linear hF.1 hG.1 hi hj

theorem levyRule_mean (ξ : Noise d P) (H : Field d Ω) :
    ξ.levyRule.mean H = ξ.daniellMean H := rfl

theorem levyRule_extension (hp : ξ.Predictable H) :
    ξ.levyRule.Extension H I ↔ ξ.Extension H I := by
  have he {G : Field d Ω} (hg : ξ.Predictable G) :
      ξ.levyRule.outerMean G = ξ.outerMean G := by
    rw [SimpleRule.outerMean_eq _ hg,outerMean_eq hg,levyRule_mean]
  constructor
  · rintro ⟨S,K,hs,hk,hm,ht⟩
    refine ⟨S,K,fun n => simple_value_iff.mpr ⟨hs n,hk n⟩,?_,ht⟩
    simpa only [fun n => he (hp.sub (hs n).1)] using hm
  · rintro ⟨S,K,hk,hm,ht⟩
    have hs n := (simple_value_iff.mp (hk n)).1
    refine ⟨S,K,hs,fun n => (simple_value_iff.mp (hk n)).2,?_,ht⟩
    simpa only [fun n => he (hp.sub (hs n).1)] using hm

end LevyIntegration.Noise
