module

public import LevyIntegration.Color.Kernel
public import LevyIntegration.Pair.Version
public import LevyIntegration.Variance.Colored.Test

@[expose] public section

/-!
# The original-field Daniell rule for spatially colored Gaussian noise

A scalar multiplies the jump basis including its drift. Setting it to zero
gives the pure Gaussian rule. The same test drives both components.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem simple_color_energy (hk : Measurable κ) (hκ : Integrable κ) (hs : ξ.SimpleField H)
    (ω : Ω) : pathEnergy (color κ H) ω ≠ ∞ := by
  obtain ⟨C,hc,hb⟩ := simple_absolute_bound hk hκ hs
  exact ne_top_of_le_ne_top hc ((energy_le_absolute κ H ω).trans (hb ω))

theorem PairIntegral.colored_sub (hk : Measurable κ) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) (hc : Convolvable κ H P) (hc' : Convolvable κ G P)
    (hi : W.PairIntegral (a • H) (color κ H) I)
    (hj : W.PairIntegral (a • G) (color κ G) J) :
    W.PairIntegral (a • (H-G)) (color κ (H-G)) (I-J) :=
  (hi.sub hj).replace ((hp.sub hg).smul a) ((hp.sub hg).color hk)
    (by rw [smul_sub]) (hc.color_sub hc').symm

/-- Simple tests are dominated before the convolution.
The scalar `a` is the coefficient of the jump basis. -/
def coloredRule (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    ξ.SimpleRule where
  value H I := W.PairIntegral (a • H) (color κ H) I
  exists_value _ hs := (W.pair_criterion (hs.1.smul a) (hs.1.color hk)).mpr
    ⟨(hs.smul a).admissible,ae_of_all _ (simple_color_energy hk hκ hs)⟩
  measurable _ hi := hi.aemeasurable
  unique _ hi hj := hi.unique hj
  sub hs hg hi hj := hi.colored_sub hk hs.1 hg.1 (simple_convolvable hk hκ hs)
    (simple_convolvable hk hκ hg) hj

theorem PairProcess.colored_value (hx : W.PairProcess (a • H) (color κ H) X)
    (hk : Measurable κ) (hκ : Integrable κ) (t : ℝ≥0) :
    (W.coloredRule a hk hκ).value (upTo t H) (X t) := by
  change W.PairIntegral (a • upTo t H) (color κ (upTo t H)) (X t)
  rw [← MixedBasis.upTo_smul,color_upTo]
  exact hx.value t

theorem simple_cap_color_le_mean (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hs : ξ.SimpleField H) :
    capEnergy (color κ H) P ≤ 100 * (W.coloredRule a hk hκ).mean H := by
  have he : LocallyFiniteEnergy (color κ H) P := by
    intro t
    refine ae_of_all _ fun ω => ne_top_of_le_ne_top (simple_color_energy hk hκ hs ω)
      (pathEnergy_mono (fun z => ?_) ω)
    unfold upTo indicator
    split <;> simp
  obtain ⟨X,hx,_,hr⟩ := (W.pair_process_criterion (hs.1.smul a) (hs.1.color hk)).mpr
    ⟨(hs.smul a).admissible.locally,he⟩
  exact hx.cap_le_mean (ae_of_all _ fun ω => (hr ω).isRightContinuous) hs (hx.colored_value hk hκ)

theorem simple_cap_absolute_le_mean (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hs : ξ.SimpleField H) :
    capAbsolute κ H P ≤ 100 * (W.coloredRule a hk hκ).mean H := by
  unfold capAbsolute
  rw [absoluteEnergy_eq_of_nonneg hk hκ hn hs]
  exact (W.simple_cap_color_le_mean a hk hκ hs.abs).trans
    (mul_le_mul' le_rfl ((W.coloredRule a hk hκ).mean_mono (fun z => by simp)))

end GaussianWhite
end LevyIntegration.Noise
