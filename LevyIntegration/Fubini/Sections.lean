module

public import LevyIntegration.Fubini.Integral
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Strong measurability of L² sections without separability assumptions -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {μ : Measure β} {h : α → Lp ℝ 2 μ} {H : α → β → ℝ}

private def Sections (μ : Measure β) (H : α → β → ℝ) : Prop :=
  ∃ h : α → Lp ℝ 2 μ, StronglyMeasurable h ∧ ∀ a, h a =ᵐ[μ] H a

private theorem Sections.const {g : β → ℝ} (hg : MemLp g 2 μ) :
    Sections μ (fun _ : α => g) :=
  ⟨fun _ => hg.toLp g,stronglyMeasurable_const,fun _ => hg.coeFn_toLp⟩

private theorem Sections.indicator (hH : Sections μ H) {s : Set α} (hs : MeasurableSet s) :
    Sections μ (s.indicator H) := by
  obtain ⟨f,hf,he⟩ := hH
  refine ⟨s.indicator f,hf.indicator hs,fun a => ?_⟩
  by_cases ha : a ∈ s
  · simpa only [indicator_of_mem ha] using he a
  · simp only [indicator_of_notMem ha]
    exact Lp.coeFn_zero _ _ _

private theorem Sections.add {G : α → β → ℝ} (hH : Sections μ H) (hG : Sections μ G) :
    Sections μ (H+G) := by
  obtain ⟨f,hf,he⟩ := hH
  obtain ⟨g,hg,hd⟩ := hG
  exact ⟨f+g,hf.add hg,fun a => (Lp.coeFn_add _ _).trans ((he a).add (hd a))⟩

private theorem Sections.sub {G : α → β → ℝ} (hH : Sections μ H) (hG : Sections μ G) :
    Sections μ (H-G) := by
  obtain ⟨f,hf,he⟩ := hH
  obtain ⟨g,hg,hd⟩ := hG
  exact ⟨f-g,hf.sub hg,fun a => (Lp.coeFn_sub _ _).trans ((he a).sub (hd a))⟩

theorem norm_sq (f : Lp ℝ 2 μ) {g : β → ℝ} (he : f =ᵐ[μ] g) :
    ‖f‖ ^ 2 = ∫ b, ‖g b‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (he.mono fun b hb => by simp only [real_inner_self_eq_norm_sq,hb])

private theorem Sections.limit {G : ℕ → α → β → ℝ} {D : α → β → ℝ}
    (hs : ∀ n, Sections μ (G n)) (hm : ∀ a, MemLp (H a) 2 μ)
    (hd : ∀ a, MemLp (D a) 2 μ) (hb : ∀ n a b, ‖G n a b‖ ≤ D a b)
    (ht : ∀ a b, Tendsto (fun n => G n a b) atTop (𝓝 (H a b))) :
    Sections μ H := by
  unfold Sections at hs
  choose g hg he using hs
  let f := fun a => (hm a).toLp (H a)
  refine ⟨f,stronglyMeasurable_of_tendsto atTop hg (tendsto_pi_nhds.mpr fun a => ?_),
    fun a => (hm a).coeFn_toLp⟩
  let R (n : ℕ) := G n a - H a
  have hr (n : ℕ) : (g n a - f a : Lp ℝ 2 μ) =ᵐ[μ] R n :=
    (Lp.coeFn_sub _ _).trans ((he n a).sub (hm a).coeFn_toLp)
  have hlim : Tendsto (fun n => ∫ b, ‖R n b‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ _ : β, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (((Lp.memLp (g n a - f a)).ae_eq (hr n)).norm.integrable_sq).aestronglyMeasurable)
      ((hd a).add (hm a).norm).integrable_sq ?_ ?_
    · intro n
      refine ae_of_all _ fun b => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add_left (hb n a b) _)) 2
    · refine ae_of_all _ fun b => ?_
      simpa only [R,Pi.sub_apply,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
        using ((ht a b).sub (tendsto_const_nhds (x := H a b))).norm.pow 2
  rw [integral_zero] at hlim
  have hl : Tendsto (fun n => ‖g n a - f a‖ ^ 2) atTop (𝓝 0) :=
    hlim.congr (fun n => (norm_sq _ (hr n)).symm)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt)

private def mask (g : β → ℝ) (s : Set (α × β)) : α → β → ℝ :=
  fun a => (Prod.mk a ⁻¹' s).indicator g

private theorem mask_union {g : β → ℝ} {s t : Set (α × β)} (hd : Disjoint s t)
    (hs : Sections μ (mask g s)) (ht : Sections μ (mask g t)) :
    Sections μ (mask g (s ∪ t)) := by
  have he : mask g (s ∪ t) = mask g s + mask g t := by
    funext a
    exact indicator_union_of_disjoint (hd.preimage _) _
  rw [he]
  exact hs.add ht

private theorem mask_sections {g : β → ℝ} (hg : MemLp g 2 μ)
    {s : Set (α × β)} (hs : MeasurableSet s) : Sections μ (mask g s) := by
  classical
  have zero : Sections μ (mask g (∅ : Set (α × β))) := by
    rw [show mask g (∅ : Set (α × β)) = (fun _ => 0) by
      funext a b
      simp [mask]]
    exact
      (Sections.const (α := α) (MemLp.zero : MemLp (0 : β → ℝ) 2 μ))
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => exact zero
  | basic s hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    have he : mask g (s ×ˢ t) = s.indicator (fun _ => t.indicator g) := by
      funext a
      by_cases ha : a ∈ s <;> simp [mask,ha]; rfl
    rw [he]
    exact (Sections.const (hg.indicator ht.nullMeasurableSet)).indicator hs
  | compl s _ ih =>
    have he : mask g sᶜ = (fun _ => g) - mask g s := by
      funext a b
      by_cases hb : (a,b) ∈ s <;> simp [mask,hb]
    rw [he]
    exact (Sections.const hg).sub ih
  | iUnion t hd hm ih =>
    let S (n : ℕ) := ⋃ i < n, t i
    have hf (n : ℕ) : Sections μ (mask g (S n)) := by
      induction n with
      | zero => simpa [S] using zero
      | succ n hi =>
        rw [show S (n+1) = S n ∪ t n from Set.biUnion_lt_succ _ _]
        exact mask_union (disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr
          fun hi => hd (ne_of_lt hi)) hi (ih n)
    refine Sections.limit hf (fun a => hg.indicator
      (measurable_prodMk_left (MeasurableSet.iUnion hm)).nullMeasurableSet)
      (fun _ => hg.norm) ?_ ?_
    · intro n a b
      exact norm_indicator_le_norm_self _ _
    · intro a b
      apply tendsto_const_nhds.congr'
      by_cases h : (a,b) ∈ ⋃ i, t i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        filter_upwards [eventually_gt_atTop i] with n hn
        have h' : (a,b) ∈ S n := mem_iUnion₂.mpr ⟨i,hn,hi⟩
        simp only [mask,indicator_apply,mem_preimage,h,h',↓reduceIte]
      · refine Eventually.of_forall fun n => ?_
        have h' : (a,b) ∉ S n := by
          intro hn
          obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hn
          exact h (mem_iUnion.mpr ⟨i,hi⟩)
        simp only [mask,indicator_apply,mem_preimage,h,h',↓reduceIte]

private theorem cut_simple {s : Set β} (hs : MeasurableSet s) (ht : μ s ≠ ∞)
    (g : SimpleFunc (α × β) ℝ) :
    Sections μ (fun a => s.indicator fun b => g (a,b)) := by
  induction g using SimpleFunc.induction with
  | @const c E hE =>
    have hm := mask_sections (memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr ht)) hE
    convert hm using 1
    funext a b
    by_cases he : (a,b) ∈ E <;> by_cases hb : b ∈ s <;>
      simp [mask,SimpleFunc.piecewise_apply,he,hb]
  | @add f g _ hf hg =>
    convert hf.add hg using 1
    funext a b
    by_cases hb : b ∈ s <;> simp [hb]

/-- The Bochner measurability of the L² classes follows from joint
measurability. The probability space can have a non-countably generated
sigma field. -/
theorem sections [SigmaFinite μ] (hH : Measurable (uncurry H))
    (hm : ∀ a, MemLp (H a) 2 μ) :
    StronglyMeasurable (fun a => (hm a).toLp (H a)) := by
  have h₀ : (0:ℝ) ∈ (univ : Set ℝ) := mem_univ _
  let g := SimpleFunc.approxOn (uncurry H) hH univ 0 h₀
  have ht : Sections μ H := by
    refine Sections.limit (fun n => cut_simple (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n).ne (g n)) hm
      (fun a => (hm a).norm.add (hm a).norm) ?_ ?_
    · intro n a b
      exact (norm_indicator_le_norm_self _ _).trans
        (SimpleFunc.norm_approxOn_zero_le hH h₀ (a,b) n)
    · intro a b
      have h := SimpleFunc.tendsto_approxOn hH h₀
        (x := (a,b)) (subset_closure (mem_univ _))
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (spanningSetsIndex μ b)] with n hn
      exact (indicator_of_mem (spanningSets_mono hn (mem_spanningSetsIndex μ b)) (fun x => g n (a,x))).symm
  obtain ⟨f,hf,he⟩ := ht
  convert hf using 1
  exact funext fun a => Lp.ext ((hm a).coeFn_toLp.trans (he a).symm)

theorem integrable_sections [SigmaFinite μ] (hH : Measurable (uncurry H))
    (hm : ∀ a, MemLp (H a) 2 μ)
    (hi : Integrable (fun a => (eLpNorm (H a) 2 μ).toReal) ρ) :
    Integrable (fun a => (hm a).toLp (H a)) ρ :=
  hi.mono' (sections hH hm).aestronglyMeasurable
    (ae_of_all _ fun a => (Lp.norm_toLp _ (hm a)).le)

end LevyIntegration.Fubini
