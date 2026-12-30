module

public import LevyIntegration.Pair.Process
public import LevyIntegration.Estimates.Isometry

@[expose] public section

/-! # Covariance for different Gaussian and jump integrands -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {H' G' : Field d Ω}
variable {W : ξ.GaussianWhite} {B : ξ.MixedBasis}

namespace GaussianWhite

theorem PairIntegral.split_L2 (hi : W.PairIntegral H G I) (hg : fieldEnergy G P ≠ ∞) :
    ∃ U V, ξ.jumpIntegral H U ∧ W.Integral G V ∧ I = U+V := by
  obtain ⟨U,V,hu,hv,he⟩ := hi
  exact ⟨_,_,hu,(W.extension_iff hv.predictable hg).mp hv.extension,he⟩

theorem PairIntegral.memLp (hi : W.PairIntegral H G I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) (hg : fieldEnergy G P ≠ ∞) : MemLp I 2 P := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.split_L2 hg
  exact (hw.memLp hu.1 he hu.2).add hv.memLp

theorem PairIntegral.mean_zero (hi : W.PairIntegral H G I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) (hg : fieldEnergy G P ≠ ∞) : (∫ ω, I ω ∂P) = 0 := by
  have := ξ.isProbability
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.split_L2 hg
  rw [integral_add' ((hw.memLp hu.1 he hu.2).integrable (by norm_num))
    (hv.memLp.integrable (by norm_num)),hw.mean_zero hu.1 he hu.2,hv.mean_zero,zero_add]

theorem PairIntegral.covariance (hi : W.PairIntegral H G I) (hj : W.PairIntegral H' G' J)
    (hw : ξ.White) (he : fieldEnergy H P ≠ ∞) (hg : fieldEnergy G P ≠ ∞)
    (he' : fieldEnergy H' P ≠ ∞) (hg' : fieldEnergy G' P ≠ ∞) :
    (∫ ω, I ω * J ω ∂P) =
      ξ.variance.toReal * (∫ z, H z * H' z ∂(base d).prod P) +
        ∫ z, G z * G' z ∂(base d).prod P := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.split_L2 hg
  obtain ⟨A,D,ha,hd,rfl⟩ := hj.split_L2 hg'
  have hU := hw.memLp hu.1 he hu.2
  have hA := hw.memLp ha.1 he' ha.2
  have h₁ := hv.orthogonal ((hw.integral_iff ha.1 he').mp ha.2) ha.1.jump
    (hw.finite_energy ha.1 he')
  have h₂ := hd.orthogonal ((hw.integral_iff hu.1 he).mp hu.2) hu.1.jump
    (hw.finite_energy hu.1 he)
  have hid (ω) : (U+V) ω * (A+D) ω = U ω * A ω + V ω * A ω + D ω * U ω + V ω * D ω := by
    simp only [Pi.add_apply]
    ring
  have h₃ : Integrable (fun ω => U ω * A ω) P := hU.integrable_mul hA
  have h₄ : Integrable (fun ω => V ω * A ω) P := hv.memLp.integrable_mul hA
  have h₅ : Integrable (fun ω => D ω * U ω) P := hd.memLp.integrable_mul hU
  have h₆ : Integrable (fun ω => V ω * D ω) P := hv.memLp.integrable_mul hd.memLp
  simp_rw [hid]
  erw [integral_add ((h₃.add h₄).add h₅) h₆,integral_add (h₃.add h₄) h₅,
    integral_add h₃ h₄,h₁,h₂,hv.covariance hd,hw.covariance hu.1 ha.1 he he' hu.2 ha.2,
    add_zero,add_zero]

theorem PairProcess.martingale (hx : W.PairProcess H G X) (hw : ξ.White)
    (he : LocallySquareIntegrable H P) (hg : LocallySquareIntegrable G P) :
    Martingale X ξ.F P := by
  obtain ⟨U,V,hu,hv,_,rfl⟩ := hx.components
  exact (hw.martingale hx.jumpField he hu).add (hv.martingale hg)

end GaussianWhite
end LevyIntegration.Noise
