import LevyIntegration

/-! # Cancellation after convolution can conceal failure of the original Daniell test

The signed L¹ kernel is the difference of two translates. Its convolution
with the constant one field is zero. A spatial restriction of that field
has nonzero energy on every unit interval of time.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open LevyIntegration LevyIntegration.Noise LevyIntegration.Noise.GaussianWhite
noncomputable section
namespace ColorCancellation

abbrev E := Space 1
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise 1 P}

def v : E := (exists_norm_eq E (show (0:ℝ) ≤ 5 by norm_num)).choose

theorem norm_v : ‖v‖ = 5 := (exists_norm_eq E (show (0:ℝ) ≤ 5 by norm_num)).choose_spec

def κ : E → ℝ := (ball 0 2).indicator 1 - (ball v 2).indicator 1

theorem measurable_κ : Measurable κ :=
  (measurable_one.indicator measurableSet_ball).sub (measurable_one.indicator measurableSet_ball)

theorem bump (x : E) (r : ℝ) : Integrable ((ball x r).indicator (1 : E → ℝ)) :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)

theorem integrable_κ : Integrable κ := (bump 0 2).sub (bump v 2)

theorem centered : (∫ x, κ x) = 0 := by
  rw [κ,integral_sub' (bump 0 2) (bump v 2),integral_indicator measurableSet_ball,
    integral_indicator measurableSet_ball]
  simp only [Pi.one_apply,setIntegral_const,Measure.real,Measure.addHaar_ball_center volume v,
    sub_self]

omit [MeasurableSpace Ω] in
theorem cancellation : color κ (1 : LevyIntegration.Field 1 Ω) = 0 := by
  funext q
  simp only [color,spatial,Pi.one_apply,one_mul,integral_sub_left_eq_self,centered,Pi.zero_apply]

def restricted : LevyIntegration.Field 1 Ω :=
  fun q => (ball (0:E) 1).indicator 1 q.1.2

omit [MeasurableSpace Ω] in
theorem dominates (q : ST 1 × Ω) : |restricted q| ≤ |(1 : LevyIntegration.Field 1 Ω) q| := by
  simp only [restricted,Pi.one_apply,indicator]
  split <;> simp

theorem pred (ξ : Noise 1 P) : ξ.Predictable restricted := by
  have hm : Measurable ((ball (0:E) 1).indicator (1 : E → ℝ)) :=
    measurable_one.indicator measurableSet_ball
  refine ⟨hm.comp measurable_fst.snd,?_⟩
  rw [← BorelSpace.measurable_eq (α := Space 1)]
  exact hm.comp measurable_snd

theorem near_origin {x y : E} (hx : x ∈ ball (0:E) 1) (hy : y ∈ ball (0:E) 1) :
    κ (y-x) = 1 := by
  have hb : y-x ∈ ball (0:E) 2 := by
    rw [mem_ball_zero_iff]
    exact (norm_sub_le _ _).trans_lt (by
      rw [mem_ball_zero_iff] at hx hy
      linarith)
  have hd : y-x ∉ ball v 2 := by
    intro h
    rw [mem_ball] at h hb
    have he := dist_triangle (0:E) (y-x) v
    rw [dist_zero_left,norm_v,dist_comm (0:E)] at he
    linarith
  rw [κ,Pi.sub_apply,indicator_of_mem hb,indicator_of_notMem hd,Pi.one_apply,sub_zero]

theorem well_defined (P : Measure Ω) : Convolvable κ restricted P := by
  refine ae_of_all _ fun q => ?_
  have hi := (integrable_comp_sub_left κ (μ := volume) q.1.2).mpr integrable_κ
  have he : (fun x => restricted ((q.1.1,x),q.2) * κ (q.1.2-x)) =
      (ball (0:E) 1).indicator (fun x => κ (q.1.2-x)) := by
    funext x
    simp only [restricted,indicator,Pi.one_apply]
    split <;> simp
  rw [he]
  exact hi.indicator measurableSet_ball

omit [MeasurableSpace Ω] in
theorem restricted_value (ω : Ω) (y : ST 1) (hy : y.2 ∈ ball (0:E) 1) :
    color κ restricted (y,ω) = volume.real (ball (0:E) 1) := by
  have e : (fun x => restricted ((y.1,x),ω) * κ (y.2-x)) =
      (ball (0:E) 1).indicator 1 := by
    funext x
    by_cases hx : x ∈ ball (0:E) 1
    · simp [restricted,hx,near_origin hx hy]
    simp [restricted,hx]
  rw [color,spatial]
  simp only [e,integral_indicator measurableSet_ball,Pi.one_apply,setIntegral_const,smul_eq_mul,
    mul_one]

omit [MeasurableSpace Ω] in
theorem infinite_energy (ω : Ω) : pathEnergy (color κ restricted) ω = ∞ := by
  let D := (univ : Set ℝ) ×ˢ ball (0:E) 1
  have hm : MeasurableSet D := MeasurableSet.univ.prod measurableSet_ball
  have hv : 0 < volume (ball (0:E) 1) := Metric.measure_ball_pos _ _ one_pos
  have hh : base 1 D = ∞ := by
    unfold base D
    rw [Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioi,ENNReal.top_mul hv.ne']
  let c := volume.real (ball (0:E) 1)
  have hc : c ≠ 0 := (ENNReal.toReal_pos hv.ne' measure_ball_lt_top.ne).ne'
  have hf : ‖c‖ₑ ^ (2:ℝ) ≠ 0 := by
    rw [ENNReal.rpow_two]
    exact pow_ne_zero _ (by simpa using hc)
  refine top_unique ?_
  calc
    ∞ = ∫⁻ _ in D, ‖c‖ₑ ^ (2:ℝ) ∂base 1 := by
      rw [setLIntegral_const,hh,ENNReal.mul_top hf]
    _ ≤ pathEnergy (color κ restricted) ω := by
      rw [← lintegral_indicator hm]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy]
        change ‖c‖ₑ ^ (2:ℝ) ≤ ‖color κ restricted (y,ω)‖ₑ ^ (2:ℝ)
        rw [restricted_value ω y hy.2]
      rw [indicator_of_notMem hy]
      exact bot_le

theorem separates_domains (W : ξ.GaussianWhite) :
    W.LocalColoredIntegral κ 1 0 ∧
      ¬ ∃ I, (W.coloredRule 0 measurable_κ integrable_κ).Extension 1 I := by
  have hp : ξ.Predictable 1 := ⟨measurable_const,measurable_const⟩
  constructor
  · refine ⟨measurable_κ,hp,ae_of_all _ fun q => ?_,?_⟩
    · simp only [Pi.one_apply,one_mul]
      exact (integrable_comp_sub_left κ _).mpr integrable_κ
    rw [cancellation]
    exact W.integral_zero.localIntegral
  rintro ⟨I,hI⟩
  have hf := hI.integrable.mono (W.colored_order_continuous _ _ _) hp (pred ξ) dominates
  obtain ⟨J,hJ⟩ := hf.exists_extension (pred ξ)
  have hj := ((W.signed_original_iff _ _ _ (pred ξ) (well_defined P)).mp hJ).2
  have := ξ.isProbability
  obtain ⟨ω,hω⟩ := hj.finite.2.exists
  exact hω (infinite_energy ω)

theorem canonical_example :
    (Source.Gaussian.white 1).LocalColoredIntegral κ 1 0 ∧
      ¬ ∃ I, ((Source.Gaussian.white 1).coloredRule 0 measurable_κ integrable_κ).Extension 1 I :=
  separates_domains _

theorem unbounded_test_energy (W : ξ.GaussianWhite) : ¬ BoundedTestEnergy ξ κ 1 := by
  have hp : ξ.Predictable 1 := ⟨measurable_const,measurable_const⟩
  intro ht
  apply (separates_domains W).2
  apply (W.signed_energy_criterion 0 measurable_κ integrable_κ hp).mpr
  rw [zero_smul]
  exact ⟨ξ.simpleField_zero.admissible,ht⟩

#print axioms unbounded_test_energy
#print axioms separates_domains
#print axioms canonical_example

end ColorCancellation
