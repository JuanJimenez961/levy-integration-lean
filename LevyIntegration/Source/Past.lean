module

public import LevyIntegration.Source.Isometry
public import LevyIntegration.Noise

@[expose] public section

/-! # Independence and the filtration of deterministic Gaussian tests -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace LevyIntegration.Source.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem independent {ι : Type*} (g : ι → E) (x : E) (h : ∀ i, ⟪g i,x⟫ = 0) :
    IndepFun (fun ω i => coord (g i) ω) (coord x) (law E) := by
  let U := coord ∘ g
  let V : Unit → (E → ℝ) → ℝ := fun _ => coord x
  have hg : IsGaussianProcess (Sum.elim U V) (law E) := by
    have he : Sum.elim U V = coord ∘ (Sum.elim g (fun _ : Unit => x)) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (process E).comp_right _
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun i => (measurable_coord (g i)).aemeasurable)
    (fun _ => (measurable_coord x).aemeasurable)
    (fun i _ => (covariance_coord _ _).trans (h i))
  exact hi.comp measurable_id (measurable_pi_apply ())

abbrev Test (d : ℕ) := Lp ℝ 2 (base d)

variable {d : ℕ} {s t : ℝ≥0}

def Past (d : ℕ) (s : ℝ≥0) := {x : Test d // ∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0}

def observe (d : ℕ) (s : ℝ≥0) (ω : Test d → ℝ) (i : Past d s) : ℝ := ω i.val

theorem observe_measurable (d : ℕ) (s : ℝ≥0) : Measurable (observe d s) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def filtration (d : ℕ) : Filtration ℝ≥0 (MeasurableSpace.pi (X := fun _ : Test d => ℝ)) where
  seq s := MeasurableSpace.comap (observe d s) inferInstance
  mono' := by
    intro s t hst
    let φ (i : Past d s) : Past d t := ⟨i.val,i.property.mono fun _ h ht =>
      h (lt_of_le_of_lt (show (s:ℝ) ≤ t from hst) ht)⟩
    have hm : Measurable (fun ω : Past d t → ℝ => fun i => ω (φ i)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨_,hm hA,rfl⟩
  le' t := measurable_iff_comap_le.mp (observe_measurable d t)

theorem past_measurable (x : Test d) (hx : ∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0) :
    Measurable[filtration d s] (coord x) := by
  intro A hA
  exact ⟨_,measurable_pi_apply (X := fun _ : Past d s => ℝ) ⟨x,hx⟩ hA,rfl⟩

theorem future (x : Test d) (hx : ∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0)
    {A : Set (Test d → ℝ)} (hA : MeasurableSet[filtration d s] A)
    {B : Set ℝ} (hB : MeasurableSet B) :
    law (Test d) (A ∩ coord x ⁻¹' B) = law (Test d) A * law (Test d) (coord x ⁻¹' B) := by
  have ho (i : Past d s) : ⟪i.val,x⟫ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [i.property,hx] with y hi hy
    rcases le_or_gt y.1 (s:ℝ) with h|h
    · simp [hy h]
    simp [hi h]
  obtain ⟨S,hS,rfl⟩ := hA
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp
    (independent (fun i : Past d s => i.val) x ho)) _ _ hS hB

end LevyIntegration.Source.Gaussian
