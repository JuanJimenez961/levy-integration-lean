module

public import LevyIntegration.Pair.Integral
public import LevyIntegration.Fubini.Comparison
public import LevyIntegration.Fubini.LocalColor

@[expose] public section

/-! # Stochastic Fubini with different jump and Gaussian integrands -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {K L : Field d Ω} {w v : α → ℝ} {r : ℝ → ℝ}

def PairFubini (W : ξ.GaussianWhite) (ρ : Measure α) (H G : α → Field d Ω) : Prop :=
  ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧ (∀ a, W.PairIntegral (H a) (G a) (I a)) ∧
    (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
    W.PairIntegral (fun p => ∫ a, H a p ∂ρ) (fun p => ∫ a, G a p ∂ρ)
      (fun ω => ∫ a, I a ω ∂ρ)

theorem pair_fubini_of_components (hj : HasFubini ρ P ξ.jumpIntegral H)
    (hg : HasFubini ρ P W.LocalIntegral G) : W.PairFubini ρ H G := by
  obtain ⟨J,hJ,hj,ij,ej⟩ := hj
  obtain ⟨Z,hZ,hz,iz,ez⟩ := hg
  refine ⟨fun a => J a + Z a,hJ.add hZ,fun a => ⟨_,_,hj a,hz a,rfl⟩,?_,?_⟩
  · filter_upwards [ij,iz] with ω hu hv using hu.add hv
  have hi : W.PairIntegral _ _ _ := ⟨_,_,ej,ez,rfl⟩
  apply hi.congr
  filter_upwards [ij,iz] with ω hu hv using (integral_add hu hv).symm

theorem pair_fubini [SFinite ρ] (W : ξ.GaussianWhite) (hp : ξ.JointPredictable H)
    (hg : ξ.JointPredictable G) (hj : ξ.JumpFubini ρ H r)
    (he : ∀ a, MemLp (G a) 2 ((base d).prod P))
    (hn : Integrable (fun a => (eLpNorm (G a) 2 ((base d).prod P)).toReal) ρ) :
    W.PairFubini ρ H G := by
  obtain ⟨J,hJ,hj,ij,ej⟩ := jump_fubini hp hj
  obtain ⟨Z,hZ,hz,iz,_,ez⟩ := W.fubini hg he hn
  exact pair_fubini_of_components
    ⟨J,hJ,fun a => ⟨hp.section_predictable a,hj a⟩,ij,hp.integral,ej⟩
    ⟨Z,hZ,fun a => (hz a).localIntegral,iz,ez.localIntegral⟩

theorem pair_fubini_of_envelopes [SFinite ρ] (W : ξ.GaussianWhite)
    (hp : ξ.JointPredictable H) (hg : ξ.JointPredictable G)
    (hw : Integrable w ρ) (hv : Integrable v ρ)
    (hk : ξ.Predictable K) (hl : ξ.Predictable L)
    (hb : ∀ a p, |H a p| ≤ |w a| * |K p|) (hu : ∀ a p, |G a p| ≤ |v a| * |L p|)
    (hr : Measurable r) (hc : Integrable (fun z => r z - χ z) ξ.ν)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * K (y,ω)) (base d))
    (hf : ∀ᵐ ω ∂P, (∫⁻ y, ξ.fubiniDensity 0 r (K (y,ω)) ∂base d) ≠ ∞)
    (he : ∀ᵐ ω ∂P, pathEnergy L ω ≠ ∞) : W.PairFubini ρ H G :=
  pair_fubini_of_components (jump_fubini_of_envelope hp hw hk hb hr hc hd hf)
    (W.fubini_of_envelope hg hv hl he hu)

end GaussianWhite
end LevyIntegration.Noise
