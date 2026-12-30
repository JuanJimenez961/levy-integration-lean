module

public import LevyIntegration.Fubini.Mixed
public import LevyIntegration.Calculus.Laws

@[expose] public section

/-! # Localization of stochastic Fubini

Use one sequence of agreement events for all parameters. Locality first
identifies each fixed section, then ordinary Fubini transfers that identity
to almost every parameter on almost every sample.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {Q : Field d Ω → (Ω → ℝ) → Prop} {A : ℕ → Set Ω}
    {V : ℕ → α → Field d Ω}

/-- The stochastic Fubini conclusion for an integral relation `Q`. -/
def HasFubini (ρ : Measure α) (P : Measure Ω)
    (Q : Field d Ω → (Ω → ℝ) → Prop) (H : α → Field d Ω) : Prop :=
  ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧ (∀ a, Q (H a) (I a)) ∧
    (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
    Q (fun p => ∫ a, H a p ∂ρ) (fun ω => ∫ a, I a ω ∂ρ)

private theorem recover {K : Field d Ω} {G : ℕ → Field d Ω} {I : ℕ → Ω → ℝ}
    (laws : ξ.IntegralLaws Q) {cost : ST d × Ω → ℝ → ℝ≥0∞}
    (hc : ∀ {F J}, Q F J → ∀ᵐ ω ∂P, (∫⁻ y, cost (y,ω) (F (y,ω)) ∂base d) ≠ ∞)
    (hx : ∀ {F}, ξ.Predictable F → (∀ᵐ ω ∂P, (∫⁻ y, cost (y,ω) (F (y,ω)) ∂base d) ≠ ∞) →
      ∃ J, Q F J)
    (hp : ξ.Predictable K) (hm : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ y, G n (y,ω) = K (y,ω))
    (hi : ∀ n, Q (G n) (I n)) :
    Q K (fun ω => liminf (fun n => I n ω) atTop) := by
  have hf : ∀ᵐ ω ∂P, (∫⁻ y, cost (y,ω) (K (y,ω)) ∂base d) ≠ ∞ := by
    filter_upwards [ha,ae_all_iff.mpr fun n => hc (hi n)] with ω hω h
    obtain ⟨n,hn⟩ := hω.exists
    simpa only [he n ω hn] using h n
  obtain ⟨J,hj⟩ := hx hp hf
  apply laws.congr hj
  have hg n := (ae_restrict_iff' (hm n)).mp (laws.locality (hi n) hj (hm n) (he n))
  filter_upwards [ha,ae_all_iff.mpr hg] with ω hω h
  exact (tendsto_const_nhds.congr' (hω.mono fun n hn => (h n hn).symm)).liminf_eq.symm

theorem IntegralLaws.local_fubini_field [SFinite ρ] (laws : ξ.IntegralLaws Q)
    {cost : ST d × Ω → ℝ → ℝ≥0∞}
    (hc : ∀ {F J}, Q F J → ∀ᵐ ω ∂P, (∫⁻ y, cost (y,ω) (F (y,ω)) ∂base d) ≠ ∞)
    (hx : ∀ {F}, ξ.Predictable F → (∀ᵐ ω ∂P, (∫⁻ y, cost (y,ω) (F (y,ω)) ∂base d) ≠ ∞) →
      ∃ J, Q F J)
    (hp : ξ.JointPredictable H) (hm : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω))
    (hi : ∀ n, HasFubini ρ P Q (V n)) : HasFubini ρ P Q H := by
  have := ξ.isProbability
  unfold HasFubini at hi
  choose I hI hv hu hs using hi
  let J a ω := liminf (fun n => I n a ω) atTop
  have hJ : Measurable (uncurry J) := Measurable.liminf hI
  have hj (a : α) : Q (H a) (J a) :=
    recover (G := fun n => V n a) (I := fun n => I n a) laws hc hx
      (hp.section_predictable a) hm ha (fun n ω h => he n ω h a) (fun n => hv n a)
  have hb n : ∀ᵐ ω ∂P, ω ∈ A n → (fun a => I n a ω) =ᵐ[ρ] fun a => J a ω := by
    apply (ae_restrict_iff' (hm n)).mp
    apply (Measure.ae_ae_comm (p := fun a ω => I n a ω = J a ω)
      (measurableSet_eq_fun (hI n) hJ)).mp
    exact ae_of_all _ fun a => laws.locality (hv n a) (hj a) (hm n)
      (fun ω h => he n ω h a)
  refine ⟨J,hJ,hj,?_,?_⟩
  · filter_upwards [ha,ae_all_iff.mpr hb,ae_all_iff.mpr hu] with ω hω h h'
    obtain ⟨n,hn⟩ := hω.exists
    exact (h' n).congr (h n hn)
  · have hv' (n : ℕ) (ω : Ω) (hω : ω ∈ A n) (y : ST d) :
        (∫ a, V n a (y,ω) ∂ρ) = ∫ a, H a (y,ω) ∂ρ := by simp_rw [he n ω hω]
    have hr := recover (G := fun n p => ∫ a, V n a p ∂ρ)
      (I := fun n ω => ∫ a, I n a ω ∂ρ) laws hc hx hp.integral hm ha hv' hs
    apply laws.congr hr
    filter_upwards [ha,ae_all_iff.mpr hb] with ω hω h
    apply Tendsto.liminf_eq
    exact tendsto_const_nhds.congr' (hω.mono fun n hn => (integral_congr_ae (h n hn)).symm)

theorem IntegralLaws.local_fubini [SFinite ρ] (laws : ξ.IntegralLaws Q)
    {cost : ℝ → ℝ≥0∞}
    (hc : ∀ {F J}, Q F J → ∀ᵐ ω ∂P, (∫⁻ y, cost (F (y,ω)) ∂base d) ≠ ∞)
    (hx : ∀ {F}, ξ.Predictable F → (∀ᵐ ω ∂P, (∫⁻ y, cost (F (y,ω)) ∂base d) ≠ ∞) →
      ∃ J, Q F J)
    (hp : ξ.JointPredictable H) (hm : ∀ n, MeasurableSet (A n))
    (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω))
    (hi : ∀ n, HasFubini ρ P Q (V n)) : HasFubini ρ P Q H :=
  laws.local_fubini_field (cost := fun _ => cost) hc hx hp hm ha he hi

variable [SFinite ρ] {r : ℝ → ℝ} {W : ξ.GaussianWhite} {B : ξ.MixedBasis}

theorem GaussianWhite.local_fubini (W : ξ.GaussianWhite) (hp : ξ.JointPredictable H)
    (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω))
    (hv : ∀ n, ξ.JointPredictable (V n))
    (hi : ∀ n a, MemLp (V n a) 2 ((base d).prod P))
    (hn : ∀ n, Integrable (fun a => (eLpNorm (V n a) 2 ((base d).prod P)).toReal) ρ) :
    HasFubini ρ P W.LocalIntegral H := by
  refine W.laws.local_fubini (cost := fun x => ‖x‖ₑ ^ (2:ℝ))
    (fun h => h.finite) (fun hp hf => W.exists_local hp hf) hp hm ha he ?_
  intro n
  obtain ⟨I,hI,hv',hu,_,hs⟩ := W.fubini (hv n) (hi n) (hn n)
  exact ⟨I,hI,fun a => (hv' a).localIntegral,hu,hs.localIntegral⟩

theorem local_jump_fubini (hp : ξ.JointPredictable H)
    (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω))
    (hv : ∀ n, ξ.JointPredictable (V n)) (hi : ∀ n, ξ.JumpFubini ρ (V n) r) :
    HasFubini ρ P ξ.jumpIntegral H := by
  refine ξ.jump_laws.local_fubini (cost := ξ.characteristic) (fun h => h.2.1)
    ?_ hp hm ha he ?_
  · intro K hk ha'
    obtain ⟨I,hI⟩ := integral_exists hk ha'
    exact ⟨I,hk,hI⟩
  · intro n
    obtain ⟨I,hI,hv',hu,hs⟩ := jump_fubini (hv n) (hi n)
    exact ⟨I,hI,fun a => ⟨(hv n).section_predictable a,hv' a⟩,hu,(hv n).integral,hs⟩

theorem MixedBasis.local_fubini (hp : ξ.JointPredictable H)
    (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, V n a (y,ω) = H a (y,ω))
    (hv : ∀ n, ξ.JointPredictable (V n))
    (hi : ∀ n, B.FubiniConditions ρ (V n) r) :
    HasFubini ρ P B.IsIntegral H :=
  B.laws.local_fubini (cost := fun x => ξ.characteristic x + ‖B.σ * x‖ₑ ^ (2:ℝ))
    (fun h => h.admissible) (fun hp ha => B.exists_integral hp ha)
    hp hm ha he (fun n => fubini (hv n) (hi n))

theorem JointPredictable.restrict (hp : ξ.JointPredictable H) {S : Set (ST d × Ω)}
    (hs : ξ.PredictableRegion S) : ξ.JointPredictable (fun a => S.indicator (H a)) := by
  constructor
  · convert hp.measurable.indicator (hs.measurable.preimage (measurable_snd (α := α))) using 1
    funext p
    by_cases h : p.2 ∈ S <;> simp [h,uncurry]
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have hu := hs.predictable
    have hh := hp.predictable
    rw [← BorelSpace.measurable_eq (α := Space d)] at hu hh ⊢
    convert hh.indicator (hu.preimage (measurable_snd (α := α))) using 1
    funext p
    by_cases h : (((p.2.1.1 : ℝ),p.2.2),p.2.1.2) ∈ S <;> simp [h]

end LevyIntegration.Noise
