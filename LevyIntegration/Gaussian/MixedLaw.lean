module

public import LevyIntegration.Gaussian.MixedAdditive
public import LevyIntegration.Gaussian.Isonormal
public import LevyIntegration.Gaussian.Scattering

@[expose] public section

/-! # A Lévy basis with both Gaussian and jump components

A coupling on a common filtered space supplies independence between the
two families on deterministic sets. Within each family, independent
scattering is a theorem. The joint Daniell extension itself needs no
extra independence assumption.
-/

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P}

structure MixedBasis (ξ : Noise d P) where
  white : ξ.GaussianWhite
  σ : ℝ
  independent : ∀ (ι : Type) [Fintype ι] (D : ι → Set (ST d)) (J G : ι → Ω → ℝ),
    (∀ i, MeasurableSet (D i)) → (∀ i, base d (D i) ≠ ∞) →
    (∀ i, ξ.IsIntegral (deterministic ((D i).indicator 1)) (J i)) →
    (∀ i, white.Integral (deterministic ((D i).indicator 1)) (G i)) →
      IndepFun (fun ω i => J i ω) (fun ω i => G i ω) P

/-- Build the coupled basis directly from deterministic isonormal tests.
Only the independence of the source families is required. -/
def Isonormal.toMixedBasis (D : ξ.Isonormal) (σ : ℝ)
    (hi : ∀ (ι : Type) [Fintype ι] (A : ι → Set (ST d)) (J : ι → Ω → ℝ),
      (∀ i, MeasurableSet (A i)) → (∀ i, base d (A i) ≠ ∞) →
      (∀ i, ξ.IsIntegral (deterministic ((A i).indicator 1)) (J i)) →
        IndepFun (fun ω i => J i ω) (fun ω i => D.eval ((A i).indicator 1) ω) P) :
    ξ.MixedBasis where
  white := D.toGaussianWhite
  σ := σ
  independent := by
    intro ι _ A J G hm hf hj hg
    apply (hi ι A J hm hf hj).congr (EventuallyEq.refl _ _)
    have he (i : ι) : ⇑(D.eval ((A i).indicator 1)) =ᵐ[P] G i := by
      have h2 : MemLp ((A i).indicator (1 : ST d → ℝ)) 2 (base d) :=
        memLp_indicator_const 2 (hm i).nullMeasurableSet 1 (.inr (hf i))
      rw [D.eval_eq h2]
      exact (D.integral_deterministic (measurable_const.indicator (hm i)) h2).unique (hg i)
    filter_upwards [ae_all_iff.mpr he] with ω hω using funext hω

namespace MixedBasis
variable {B : ξ.MixedBasis} {D : Set (ST d)} {X Y : Ω → ℝ}

def rule (B : ξ.MixedBasis) := B.white.mixedRule B.σ

def Value (B : ξ.MixedBasis) (D : Set (ST d)) (X : Ω → ℝ) : Prop :=
  MeasurableSet D ∧ base d D ≠ ∞ ∧ B.rule.value (deterministic (D.indicator 1)) X

def exponent (B : ξ.MixedBasis) (u : ℝ) : ℂ :=
  ξ.exponent u - (↑B.σ * (u:ℂ)) ^ 2 / 2

private theorem indicator_simple (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    ξ.SimpleField (deterministic (D.indicator 1)) := by
  have he : deterministic (Ω := Ω) (D.indicator 1) =
      (Prod.fst ⁻¹' D).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases h : z.1 ∈ D <;> simp [deterministic,h]
  rw [he]
  exact ξ.simpleField_set hm hf

theorem exists_value (B : ξ.MixedBasis) (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    ∃ X, B.Value D X := by
  obtain ⟨X,hx⟩ := B.rule.exists_value _ (indicator_simple hm hf)
  exact ⟨X,hm,hf,hx⟩

theorem Value.unique (hx : B.Value D X) (hy : B.Value D Y) : X =ᵐ[P] Y :=
  B.rule.unique (indicator_simple hx.1 hx.2.1) hx.2.2 hy.2.2

theorem Value.charFun (hx : B.Value D X) (u : ℝ) :
    MeasureTheory.charFun (P.map X) u = Complex.exp ((base d).real D • B.exponent u) := by
  let _ := ξ.isProbability
  obtain ⟨hm,hf,J,G,hj,hg,he⟩ := hx
  have mj := hj.aemeasurable (indicator_simple hm hf).1
  have mg := hg.memLp.aestronglyMeasurable.aemeasurable
  have hi : IndepFun J (fun ω => B.σ * G ω) P :=
    (B.independent Unit (fun _ => D) (fun _ => J) (fun _ => G)
      (fun _ => hm) (fun _ => hf) (fun _ => hj) (fun _ => hg)).comp
      (measurable_pi_apply ()) (measurable_const.mul (measurable_pi_apply ()))
  have hJ : ξ.BasisValue (Prod.fst ⁻¹' D) J := (basis_deterministic_iff hm hf).mpr hj
  have ml : AEMeasurable (fun ω => B.σ * G ω) P := aemeasurable_const.mul mg
  rw [Measure.map_congr he,hi.charFun_map_fun_add_eq_mul mj ml,
    Pi.mul_apply,hJ.charFun hm hf,charFun_map_mul_comp mg,hg.set_law hm,
    charFun_gaussianReal,← Complex.exp_add,exponent]
  simp only [Complex.real_smul,measureReal_def,ENNReal.coe_toNNReal_eq_toReal]
  congr 1
  push_cast
  ring

private theorem independent_finite {ι : Type} [Fintype ι]
    {A : ι → Set (ST d)} {Z : ι → Ω → ℝ}
    (h : ∀ i, B.Value (A i) (Z i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun Z P := by
  let _ := ξ.isProbability
  have hm i := (h i).1
  have hf i := (h i).2.1
  have hh i : ∃ J G, ξ.IsIntegral (deterministic ((A i).indicator 1)) J ∧
      B.white.Integral (deterministic ((A i).indicator 1)) G ∧
      Z i =ᵐ[P] (fun ω => J ω + B.σ * G ω) := (h i).2.2
  choose J G hj hg he using hh
  let L := fun i ω => B.σ * G i ω
  have mj i := (hj i).aemeasurable (indicator_simple (hm i) (hf i)).1
  have ml (i) : AEMeasurable (L i) P :=
    aemeasurable_const.mul (hg i).memLp.aestronglyMeasurable.aemeasurable
  have ij := BasisValue.iIndepFun (ξ := ξ) (Y := J)
    (fun i => (basis_deterministic_iff (hm i) (hf i)).mpr (hj i)) hm hf hd
  have il : iIndepFun L P :=
    (GaussianWhite.Integral.set_iIndepFun hg hm hd).comp (fun _ x => B.σ * x)
      (fun _ => measurable_const.mul measurable_id)
  have hi := B.independent ι A J G hm hf hj hg
  have hp (i) : IndepFun (J i) (L i) P :=
    hi.comp (measurable_pi_apply i) (measurable_const.mul (measurable_pi_apply i))
  let U := fun ω => toLp 2 (fun i => J i ω)
  let V := fun ω => toLp 2 (fun i => L i ω)
  have hu : AEMeasurable U P := by unfold U; fun_prop
  have hv : AEMeasurable V P := by unfold V; fun_prop
  have hw : IndepFun U V P := hi.comp
    (show Measurable (fun x : ι → ℝ => toLp 2 x) by fun_prop)
    (show Measurable (fun x : ι → ℝ => toLp 2 (fun i => B.σ * x i)) by fun_prop)
  apply iIndepFun.congr (f := fun i ω => J i ω + L i ω) (fun i => (he i).symm)
  apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) (fun i => (mj i).add (ml i))).mpr
  intro t
  change MeasureTheory.charFun (P.map (fun ω => U ω + V ω)) t =
    ∏ i, MeasureTheory.charFun (P.map (fun ω => J i ω + L i ω)) (t i)
  rw [hw.charFun_map_fun_add_eq_mul hu hv,Pi.mul_apply]
  have eqJ := (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) mj).mp ij t
  have eqL := (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) ml).mp il t
  exact (congrArg₂ (· * ·) eqJ eqL).trans (by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [(hp i).charFun_map_fun_add_eq_mul (mj i) (ml i),Pi.mul_apply])

theorem Value.iIndepFun {ι : Type} {A : ι → Set (ST d)} {Z : ι → Ω → ℝ}
    (h : ∀ i, B.Value (A i) (Z i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun Z P := by
  rw [iIndepFun_iff_finset]
  exact fun s => independent_finite (A := fun i : s => A i) (fun i => h i)
    (fun i j hij => hd (fun e => hij (Subtype.ext e)))

theorem Value.countably_additive {A : ℕ → Set (ST d)} {Z : ℕ → Ω → ℝ}
    (hx : B.Value (⋃ i, A i) X) (hz : ∀ i, B.Value (A i) (Z i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    TendstoInMeasure P (fun n => ∑ i ∈ Finset.range n, Z i) atTop X :=
  B.white.mixed_countably_additive B.σ (fun i => (hz i).1) hd hx.2.2
    (fun i => (hz i).2.2)

theorem exists_extension (B : ξ.MixedBasis) {H : Field d Ω} (hp : ξ.Predictable H)
    (h : ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
      ‖B.σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞) : ∃ I, B.rule.Extension H I :=
  B.white.exists_mixed_scaled B.σ hp h

end MixedBasis
end LevyIntegration.Noise
