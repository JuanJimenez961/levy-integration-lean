import LevyIntegration

/-! # A single spatial site with Brownian noise and jumps of size −2

The source is constructed from the triplet. These checks do not assume
the existence of a Poisson measure, an isometry or a candidate integral.
-/

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open LevyIntegration LevyIntegration.Noise LevyIntegration.Randomization
open LevyIntegration.LocalTriplet LevyIntegration.Spatial LevyIntegration.Spatial.Transport

noncomputable section
namespace SpatialChecks

def C : LocalTriplet (ℝ × Unit) where
  b _ := 0
  σ _ := 1
  jumps := {
    measure := Kernel.const _ (Measure.dirac (-2 : ℝ))
    noZero := by intro x; simp
    levy := by
      intro x
      simp [cutSquare,Real.eNorm_eq_ofReal_abs]
  }
  drift_meas := measurable_const
  diffusion_meas := measurable_const

abbrev site : Measure Unit := Measure.dirac ()
abbrev μ := (volume.restrict (Ioi (0:ℝ))).prod site
abbrev T : Transport 1 μ := ofMeasure site
abbrev Ω := driver.Samples 1
abbrev P := driver.probabilityMeasure 1

theorem unit_rate (x : ℝ × Unit) : C.rate x 1 = 2 := by
  rw [LocalTriplet.rate_one]
  norm_num [C,cutSquare,markSquare,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs]

/-- Scaling by one half puts the negative jump exactly on the cutoff.
The drift must change. The zero multiplier must remove the atom. -/
theorem at_cutoff (x : ℝ × Unit) :
    C.corrected x (1/2) = -1 ∧ C.weighted.jumps.measure (x,0) = 0 := by
  refine ⟨?_,C.jumps.scaled_zero x⟩
  norm_num [C,LocalTriplet.corrected,χ]

def box (t : ℝ≥0) := Ioc 0 (t:ℝ) ×ˢ (univ : Set Unit)

theorem box_meas (t : ℝ≥0) : MeasurableSet (box t) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem box_mass (t : ℝ≥0) : μ (box t) = (t:ℝ≥0∞) := by
  rw [box,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_Ioc]
  simp [site]

def window (t : ℝ≥0) : Spatial.Window μ C :=
  ⟨box t,box_meas t,by
    rw [Spatial.control,withDensity_apply _ (box_meas t)]
    simp only [unit_rate,setLIntegral_const,box_mass]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩

theorem infinite_domain : ¬ ∃ I, T.IsIntegral C 1 I := by
  have he : (1 : Integrand Unit Ω) = (fun _ : ℝ × Unit => (1:ℝ)) ∘ Prod.fst := rfl
  rw [he,T.deterministic_criterion C measurable_const]
  have hinf : μ univ = ∞ := by
    unfold μ
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioi]
    simp [site]
  simp [unit_rate,lintegral_const,hinf]

theorem local_unit (t : ℝ≥0) : Transport.Admissible μ C (beforeTime t (1 : Integrand Unit Ω)) := by
  have he : beforeTime t (1 : Integrand Unit Ω) = (window t).val.indicator 1 ∘ Prod.fst := by
    funext ⟨⟨s,x⟩,ω⟩
    simp [beforeTime,window,box,indicator]
  rw [he]
  have hi := T.value_integral C (window t)
  exact (T.integral_criterion C hi.1).mp ⟨_,hi⟩

theorem site_law (u : ℝ) : charFun (P.map (T.value C (window 1))) u =
    Complex.exp (phase u (-2) - 1 - (u:ℂ)^2/2) := by
  rw [T.levy_khintchine]
  have he (y) : C.exponent y u = phase u (-2) - 1 - (u:ℂ)^2/2 := by
    norm_num [C,LocalTriplet.exponent,jumpTerm,χ]
    ring
  simp only [he,setIntegral_const]
  rw [Measure.real,show μ (window 1).val = 1 from by simpa [window] using box_mass 1]
  simp

theorem constant_predictable :
    Measurable[Spatial.predictableSpace (noise 1) Unit] (1 : Integrand Unit Ω) := measurable_const

theorem local_exponential :
    ∃ Y, T.SolvesExponential C 1 Y ∧
      ∀ Z, T.SolvesExponential C 1 Z → ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  obtain ⟨_,Y,_,_,hy,_,hu,_⟩ := T.exists_unique_doleansDade
    (H := 1) (C := C) constant_predictable local_unit
  exact ⟨Y,hy,hu⟩

open LevyIntegration.Ito

theorem local_ito {f : (Unit → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ (V : Unit → ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → ℝ),
      (∀ i, T.IsProcess C 1 (V i)) ∧ T.IsProcess C (gradient V f (fun _ => 1)) Z ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        ChangeOfVariables (vectorPath V ω) f (fun _ _ _ => 1) (realPath Z ω) t := by
  obtain ⟨V,Z,hv,hz,_,he⟩ := Transport.ito_of_fields (F := fun _ : Unit => 1) (C := C)
    (ofMeasure_fiberwise site) (fun _ => constant_predictable) (fun _ => local_unit) hf
  refine ⟨V,Z,fun i => (hv i).1,hz,?_⟩
  filter_upwards [he] with ω hω
  intro t ht
  have hq : covariationDensity (Kernel.const ℝ site) C Prod.fst
      (fun _ : Unit => 1) ω = (fun _ _ _ => 1) := by
    funext i j s
    simp [covariationDensity,C,site]
  rw [← hq]
  exact (hω t ht).2

/-- The intrinsic extension uses simple tests on the site itself. -/
theorem intrinsic_window (t : ℝ≥0) :
    T.Extension (T.model C) ((window t).val.indicator 1 ∘ Prod.fst)
      (T.value C (window t)) := by
  have hi := T.value_integral C (window t)
  exact (T.intrinsic_extension_iff C hi.1).mpr hi

/-- Parameter exchange on the one-site model. A measurable family of
multiples of the indicator has the expected scalar integral. -/
theorem averaging {β : Type*} [mb : MeasurableSpace β] {ρ : Measure β} [SFinite ρ]
    {w : β → ℝ} (hm : Measurable w) (hw : Integrable w ρ) (t : ℝ≥0) :
    ∃ I : β → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, I a =ᵐ[P] w a • T.value C (window t)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      (fun ω => ∫ a, I a ω ∂ρ) =ᵐ[P] (∫ a, w a ∂ρ) • T.value C (window t) := by
  let F : Integrand Unit Ω := (window t).val.indicator (1 : ℝ × Unit → ℝ) ∘ (Prod.fst : (ℝ × Unit) × Ω → ℝ × Unit)
  have hi : T.IsIntegral C F (T.value C (window t)) := T.value_integral C _
  have ha := (T.integral_criterion C hi.1).mp ⟨_,hi⟩
  obtain ⟨h₁,h₂⟩ := Spatial.predictableSpace_iff.mp hi.1
  have hp : Spatial.JointPredictable (noise 1) (fun a => w a • F) :=
    ⟨(hm.comp measurable_fst).mul (h₁.comp measurable_snd),
      (hm.comp measurable_fst).mul (h₂.comp measurable_snd)⟩
  obtain ⟨I,hI,hv,hf,he⟩ := T.fubini_of_envelope hp hw hi.1 ha
    (fun _ _ => (abs_mul _ _).le)
  have e : (fun q => ∫ a, (w a • F) q ∂ρ) = (∫ a, w a ∂ρ) • F := by
    funext q
    simp only [Pi.smul_apply,smul_eq_mul,integral_mul_const]
  rw [e] at he
  exact ⟨I,hI,fun a => (hv a).unique (hi.smul _),hf,he.unique (hi.smul _)⟩

/-- Even though the whole half-line has infinite mass, a single
sequence of globally admissible simple fields works on every horizon. -/
theorem site_approximation :
    ∃ (X : ℝ≥0 → Ω → ℝ) (S : ℕ → Integrand Unit Ω) (V : ℕ → ℝ≥0 → Ω → ℝ),
      T.IsProcess C 1 X ∧
      (∀ n, Spatial.Simple μ (noise 1) (S n) ∧ Transport.Admissible μ C (S n) ∧
        T.IsProcess C (S n) (V n)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        TendstoUniformlyOn (fun n s => V n s ω) (fun s => X s ω) Filter.atTop (Iic t) := by
  obtain ⟨X,hx,_,_,hc,_⟩ := (T.process_criterion C constant_predictable).mpr local_unit
  obtain ⟨S,V,hv,_,_,_,hu⟩ := hx.uniform_approximation
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)
  exact ⟨X,S,V,hx,fun n => ⟨(hv n).1,(hv n).2.1,(hv n).2.2.1⟩,hu⟩

#print axioms site_approximation
#print axioms averaging
#print axioms at_cutoff
#print axioms infinite_domain
#print axioms site_law
#print axioms local_exponential
#print axioms local_ito
#print axioms intrinsic_window

end SpatialChecks
