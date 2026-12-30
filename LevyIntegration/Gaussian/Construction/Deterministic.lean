module

public import LevyIntegration.Gaussian.Construction.Density

@[expose] public section

/-! # Deterministic white noise and the elementary Itô isometry

The random inputs are indexed only by deterministic test functions.
For a future test, its conditional first moment vanishes and its mixed
second moment with another deterministic test equals the deterministic
inner product. The latter allows the other test to overlap the past.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise
open GaussianConstruction

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P}

/-- A filtration-compatible deterministic Gaussian noise. No integral of
a random predictable field is included in these data. -/
structure GaussianData (ξ : Noise d P) where
  W : (ST d → ℝ) → Lp ℝ 2 P
  law : ∀ f, Measurable f → MemLp f 2 (base d) →
    P.map (W f) = gaussianReal 0 (Real.toNNReal (∫ z, f z ^ 2 ∂base d))
  past : ∀ (s : ℝ≥0) f, Measurable f → MemLp f 2 (base d) →
    (∀ y, (s:ℝ) < y.1 → f y = 0) → AEStronglyMeasurable[ξ.F s] (W f) P
  future : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ξ.F s] A →
    ∀ f, Measurable f → MemLp f 2 (base d) → (∀ y, y.1 ≤ (s:ℝ) → f y = 0) →
    ∀ B : Set ℝ, MeasurableSet B → P (A ∩ (W f) ⁻¹' B) = P A * P ((W f) ⁻¹' B)
  centered : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ξ.F s] A →
    ∀ f, Measurable f → MemLp f 2 (base d) → (∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) →
      (∫ ω in A, W f ω ∂P) = 0
  mixed : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ξ.F s] A →
    ∀ f g, Measurable f → MemLp f 2 (base d) → Measurable g → MemLp g 2 (base d) →
    (∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → g y = 0) →
      (∫ ω in A, W f ω * W g ω ∂P) = (∫ z, f z * g z ∂base d) * P.real A

namespace GaussianData
variable (D : ξ.GaussianData)

/-- Elementary graph pairs on a deterministic region. -/
def elementary (U : Set (ST d)) : Set (SpaceL2 d P × Lp ℝ 2 P) :=
  {p | ∃ (s : ℝ≥0) (A : Set Ω) (f : ST d → ℝ),
    MeasurableSet[ξ.F s] A ∧ Measurable f ∧ MemLp f 2 (base d) ∧
    (∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) ∧ (∀ y, y ∉ U → f y = 0) ∧
    ⇑p.1 =ᵐ[(base d).prod P] (Prod.snd ⁻¹' A).indicator (deterministic f) ∧
    ⇑p.2 =ᵐ[P] A.indicator (⇑(D.W f))}

private theorem intersect_inner {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (f g : ST d → ℝ) (x y : SpaceL2 d P)
    (hx : ⇑x =ᵐ[(base d).prod P] (Prod.snd ⁻¹' A).indicator (deterministic f))
    (hy : ⇑y =ᵐ[(base d).prod P] (Prod.snd ⁻¹' B).indicator (deterministic g)) [IsProbabilityMeasure P] :
    inner ℝ x y = (∫ z, f z * g z ∂base d) * P.real (A ∩ B) := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  refine Eq.trans ?_ ((integral_prod_mul (μ := base d) (ν := P) (fun z => f z * g z)
    ((A ∩ B).indicator (fun _ => (1:ℝ)))).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hx,hy] with z hz hw
    by_cases hA : z.2 ∈ A <;> by_cases hB : z.2 ∈ B <;>
      simp [hz,hw,deterministic,indicator,hA,hB]
  · rw [integral_indicator_const _ (ha.inter hb),smul_eq_mul,mul_one]

theorem gram (U : Set (ST d)) : Matches (D.elementary U) := by
  let _ := ξ.isProbability
  rintro p ⟨s,A,f,hA,hf,mf,hs,_,hp,hp'⟩ q ⟨t,B,g,hB,hg,mg,ht,_,hq,hq'⟩
  have ha := ξ.F.le s A hA
  have hb := ξ.F.le t B hB
  rw [intersect_inner ha hb f g p.1 q.1 hp hq,L2.inner_def]
  simp only [Real.inner_apply]
  have he : (∫ ω, p.2 ω * q.2 ω ∂P) = ∫ ω in A ∩ B, D.W f ω * D.W g ω ∂P := by
    rw [← integral_indicator (ha.inter hb)]
    apply integral_congr_ae
    filter_upwards [hp',hq'] with ω h k
    by_cases h₁ : ω ∈ A <;> by_cases h₂ : ω ∈ B <;> simp [h,k,indicator,h₁,h₂]
  rw [he]
  rcases le_total s t with h|h
  · exact D.mixed t _ ((ξ.F.mono h _ hA).inter hB) f g hf mf hg mg ht
  · have h' := D.mixed s _ (hA.inter (ξ.F.mono h _ hB)) g f hg mg hf mf hs
    simp_rw [mul_comm (D.W g _) (D.W f _), mul_comm (g _) (f _)] at h'
    exact h'

theorem on_window {U : Set (ST d)} (hu : MeasurableSet U) (x : ξ.predictableL2)
    (hx : ∀ᵐ z ∂(base d).prod P, z.1 ∉ U → x.val z = 0) :
    ∃ y, (x.val,y) ∈ graph (D.elementary U) := by
  let _ := ξ.isProbability
  have he : x.val ∈ domain (D.elementary U) := by
    refine predictable_density hu _ (D.gram U).closed ?_ x hx
    intro s A B hA hB hfin hsub hs
    let f := B.indicator (fun _ => (1:ℝ))
    have hm : Measurable f := measurable_const.indicator hB
    have hf : MemLp f 2 (base d) :=
      memLp_indicator_const _ hB.nullMeasurableSet _ (.inr hfin)
    have ha := ξ.F.le _ _ hA
    have hfin' : (base d).prod P (B ×ˢ A) ≠ ∞ :=
      by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hfin (measure_ne_top _ _)
    let z := indicatorConstLp 2 (hB.prod ha) hfin' (1:ℝ)
    have hi := (Lp.memLp (D.W f)).indicator ha.nullMeasurableSet
    refine ⟨z,⟨(z,hi.toLp _),graph_mem ?_,rfl⟩,indicatorConstLp_coeFn⟩
    refine ⟨s,A,f,hA,hm,hf,fun y _ h => indicator_of_notMem (fun h' =>
      (not_lt.mpr h) (hs y h')) _,fun y h => indicator_of_notMem (fun h' => h (hsub h')) _,
      ?_,hi.coeFn_toLp⟩
    have hz : ⇑z =ᵐ[(base d).prod P] (B ×ˢ A).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    refine hz.trans (ae_of_all _ fun p => ?_)
    by_cases ha : p.2 ∈ A <;> by_cases hb : p.1 ∈ B <;>
      simp [f,indicator,deterministic,ha,hb]
  obtain ⟨p,hp,h⟩ := he
  rw [← h]
  exact ⟨p.2,hp⟩

theorem graph_le {U : Set (ST d)} :
    graph (D.elementary U) ≤ graph (D.elementary univ) := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro p ⟨s,A,f,hA,hf,mf,hs,_,hp,hp'⟩
  exact ⟨s,A,f,hA,hf,mf,hs,fun _ h => (h trivial).elim,hp,hp'⟩

/-- The predictable Itô isometry generated by the deterministic tests. -/
theorem exists_isometry :
    ∃ L : ξ.predictableL2 →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ x : ξ.predictableL2, (x.val,L x) ∈ graph (D.elementary univ) := by
  apply (D.gram univ).extend
  intro x hx
  obtain ⟨y,hy⟩ := D.on_window MeasurableSet.univ ⟨x,hx⟩
    (ae_of_all _ fun _ h => (h trivial).elim)
  exact ⟨(x,y),hy,rfl⟩

end GaussianData
end LevyIntegration.Noise
