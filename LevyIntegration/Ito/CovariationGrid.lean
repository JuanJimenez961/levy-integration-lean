module

public import LevyIntegration.Ito.CovariationTaylor
public import LevyIntegration.Ito.Grid
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Isolating the jump cells in a càdlàg path

A finite subcover isolates all cells on which a step of the path can be
large. Fixed observation times lie in distinct cells eventually. This
gives convergence of the sum of second-order Taylor errors to the sum
over jumps, with no restriction on the number or signs of the jumps.
-/

open MeasureTheory Set Filter Function Metric
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → E} {T : ℝ} {f : E → ℝ}

def cellValue (T : ℝ) (X : ℝ → E) (g : E → E → ℝ) (n i : ℕ) : ℝ :=
  g (X (itoNode T n i)) (X (itoNode T n (i+1)))

def gridSum (T : ℝ) (X : ℝ → E) (g : E → E → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), cellValue T X g n i

def jumpValue (T : ℝ) (X : ℝ → E) (g : E → E → ℝ) (s : Ioc 0 T) :=
  g (leftLim X s) (X s)

/-- Uniform upper bound on the quadratic sums along the deterministic grids. -/
def BoundedGridEnergy (T : ℝ) (X : ℝ → E) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n, gridSum T X (fun x y => ‖y - x‖ ^ 2) n ≤ K

private def jumpIndex (T : ℝ) (n : ℕ) (s : Ioc 0 T) := (grid_cell s.property n).choose

private theorem jumpIndex_spec (n : ℕ) (s : Ioc 0 T) :
    jumpIndex T n s ∈ Finset.range (n+1) ∧
    (s:ℝ) ∈ Ioc (itoNode T n (jumpIndex T n s)) (itoNode T n (jumpIndex T n s + 1)) :=
  (grid_cell s.property n).choose_spec

private theorem jumpIndex_subset (T : ℝ) (n : ℕ) (S : Finset (Ioc 0 T)) :
    S.image (jumpIndex T n) ⊆ Finset.range (n+1) := by
  intro i hi
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hi
  exact (jumpIndex_spec n s).1

private theorem jumpIndex_injective (S : Finset (Ioc 0 T)) :
    ∀ᶠ n in atTop, InjOn (jumpIndex T n) (S : Set (Ioc 0 T)) := by
  have h (s : Ioc 0 T) := (grid_enclosing_tendsto
    (fun n => (jumpIndex_spec n s).2)).1.mono_right nhdsWithin_le_nhds
  have ne (s t : Ioc 0 T) (hst : s ≠ t) : ∀ᶠ n in atTop,
      jumpIndex T n s ≠ jumpIndex T n t := by
    have hd : (s : ℝ) ≠ (t : ℝ) := fun e => hst (Subtype.ext e)
    by_contra hn
    apply hd
    apply tendsto_nhds_unique_of_frequently_eq (h s) (h t)
    have he : ∃ᶠ n in atTop, jumpIndex T n s = jumpIndex T n t := hn
    exact he.mono fun n e => congrArg (itoNode T n) e
  have hp : ∀ᶠ n in atTop, ∀ s ∈ S, ∀ t ∈ S,
      jumpIndex T n s = jumpIndex T n t → s = t := by
    refine S.eventually_all.mpr fun s _ => S.eventually_all.mpr fun t _ => ?_
    by_cases he : s = t
    · exact Eventually.of_forall fun _ _ => he
    · exact (ne s t he).mono fun _ hn hst => (hn hst).elim
  exact hp.mono fun n hn _ hs _ ht => hn _ hs _ ht

omit [NormedSpace ℝ E] in
private theorem jumpIndex_sum (hc : IsCadlag X) {g : E → E → ℝ}
    (hg : Continuous (uncurry g)) (S : Finset (Ioc 0 T)) :
    Tendsto (fun n => ∑ i ∈ S.image (jumpIndex T n), cellValue T X g n i)
      atTop (𝓝 (∑ s ∈ S, jumpValue T X g s)) := by
  have h (s : Ioc 0 T) : Tendsto (fun n => cellValue T X g n (jumpIndex T n s))
      atTop (𝓝 (jumpValue T X g s)) := by
    obtain ⟨hl,hr⟩ := grid_enclosing_tendsto (fun n => (jumpIndex_spec n s).2)
    exact (hg.tendsto _).comp (((hc.tendsto_nhdsLT_leftLim s).comp hl).prodMk_nhds
      ((continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous s)).tendsto.comp hr))
  apply (tendsto_finsetSum S (fun s _ => h s)).congr'
  filter_upwards [jumpIndex_injective S] with n hn
  exact (Finset.sum_image hn).symm

omit [NormedSpace ℝ E] in
private theorem controlled_cells (hc : IsCadlag X) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Ioc 0 T), ∃ ρ > 0, ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ T → r-l < ρ →
      (∀ s ∈ S, (s:ℝ) ∉ Ioc l r) → ‖X r - X l‖ < δ := by
  have local_control (s : ℝ) : ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      ∀ l ∈ U, ∀ r ∈ U, l ≤ r → s ∉ Ioc l r → ‖X r - X l‖ < δ := by
    obtain ⟨a,ha,hl⟩ := tendsto_nhdsWithin_nhds.mp (hc.tendsto_nhdsLT_leftLim s)
      (δ/2) (half_pos hδ)
    obtain ⟨b,hb,hr⟩ := tendsto_nhdsWithin_nhds.mp
      (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous s)).tendsto
      (δ/2) (half_pos hδ)
    refine ⟨ball s (min a b),isOpen_ball,mem_ball_self (lt_min ha hb),
      fun l hL r hR hle hs => ?_⟩
    rw [← dist_eq_norm]
    by_cases he : r < s
    · have h₁ := hl he (lt_min_iff.mp (mem_ball.mp hR)).1
      have h₂ := hl (hle.trans_lt he) (lt_min_iff.mp (mem_ball.mp hL)).1
      exact (dist_triangle_right _ _ _).trans_lt (by linarith [add_lt_add h₁ h₂])
    · have hs' : s ≤ l := le_of_not_gt fun h => hs ⟨h,le_of_not_gt he⟩
      have h₁ := hr (le_of_not_gt he) (lt_min_iff.mp (mem_ball.mp hR)).2
      have h₂ := hr hs' (lt_min_iff.mp (mem_ball.mp hL)).2
      exact (dist_triangle_right _ _ _).trans_lt (by linarith [add_lt_add h₁ h₂])
  choose U ho hu h using local_control
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).elim_finite_subcover U ho
    (fun s _ => mem_iUnion.mpr ⟨s,hu s⟩)
  obtain ⟨ρ,hρ,hb⟩ := lebesgue_number_lemma_of_metric
    (c := fun s : (K:Set ℝ) => U s) isCompact_Icc (fun s => ho s) (by
      simpa only [iUnion_subtype, Finset.mem_coe] using hK)
  refine ⟨K.subtype (· ∈ Ioc 0 T),ρ,hρ,fun l r hl hle hr hd hs => ?_⟩
  obtain ⟨s,hsub⟩ := hb l ⟨hl,hle.trans hr⟩
  have he : r ∈ ball l ρ := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd
  refine h s l (hsub (mem_ball_self hρ)) r (hsub he) hle (fun hmem => ?_)
  exact hs ⟨s,hl.trans_lt hmem.1,hmem.2.trans hr⟩ (by simp) hmem

omit [NormedSpace ℝ E] in
private theorem cell_bound (hT : 0 < T) {R ε : ℝ}
    (hb : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R)
    {g : E → E → ℝ} {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.range (n+1))
    (he : 0 ≤ ε) (hg : ∀ i ∈ S, ∀ x y : E, x = X (itoNode T n i) →
      y = X (itoNode T n (i+1)) → ‖x‖ ≤ R → ‖y‖ ≤ R → ‖g x y‖ ≤ ε * ‖y-x‖^2) :
    ∑ i ∈ S, ‖cellValue T X g n i‖ ≤ ε * gridSum T X (fun x y => ‖y-x‖^2) n := by
  have hs' : ∀ i ∈ S, i < n+1 := fun i hi => Finset.mem_range.mp (hs hi)
  unfold gridSum
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    exact hg i hi _ _ rfl rfl (hb _ (itoNode_mem hT (hs' i hi).le))
      (hb _ (itoNode_mem hT (hs' i hi)))
  · exact fun _ _ _ => mul_nonneg he (sq_nonneg _)

/-- It suffices to control energy on a subsequence for the probabilistic formula. -/
def EnergyAlong (T : ℝ) (X : ℝ → E) (k : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n, gridSum T X (fun x y => ‖y-x‖ ^ 2) (k n) ≤ K

variable {k : ℕ → ℕ}

omit [NormedSpace ℝ E] in
theorem EnergyAlong.summable_jumps (hq : EnergyAlong T X k) (hmono : StrictMono k) (hT : 0 < T)
    (hc : IsCadlag X) {g : E → E → ℝ} (hg : Continuous (uncurry g))
    (hbound : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖g x y‖ ≤ C * ‖y-x‖ ^ 2) : Summable (jumpValue T X g) := by
  obtain ⟨K,_,hk⟩ := hq
  obtain ⟨R,hR⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  have hb t ht : ‖X t‖ ≤ R := hR _ ⟨t,ht,rfl⟩
  obtain ⟨C,hC,h⟩ := hbound R
  apply Summable.of_norm
  apply summable_of_sum_le (c := C*K) (fun _ => norm_nonneg _)
  intro S
  refine le_of_tendsto ((jumpIndex_sum hc (g := fun x y => ‖g x y‖) hg.norm S).comp hmono.tendsto_atTop)
    (Eventually.of_forall fun n => ?_)
  exact (cell_bound hT hb (g := g) (jumpIndex_subset T (k n) S) hC
    (fun _ _ x y _ _ => h x y)).trans (mul_le_mul_of_nonneg_left (hk n) hC)

omit [NormedSpace ℝ E] in
theorem BoundedGridEnergy.summable_jumps (hq : BoundedGridEnergy T X) (hT : 0 < T)
    (hc : IsCadlag X) {g : E → E → ℝ} (hg : Continuous (uncurry g))
    (hbound : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖g x y‖ ≤ C * ‖y-x‖ ^ 2) : Summable (jumpValue T X g) :=
  EnergyAlong.summable_jumps (k := id) hq strictMono_id hT hc hg hbound

omit [NormedSpace ℝ E] in
/-- Quadratic summability of the actual jumps follows from the grid estimate. -/
theorem EnergyAlong.summable_sq (hq : EnergyAlong T X k) (hk : StrictMono k) (hT : 0 < T)
    (hc : IsCadlag X) : Summable (fun s : Ioc 0 T => ‖X s - leftLim X s‖^2) := by
  refine hq.summable_jumps hk hT hc (g := fun x y => ‖y-x‖^2) ?_
    (fun _ => ⟨1,zero_le_one,fun _ _ _ _ => ?_⟩)
  · unfold uncurry
    fun_prop
  · simp

omit [NormedSpace ℝ E] in
/-- Quadratic summability of the actual jumps follows from the grid estimate. -/
theorem BoundedGridEnergy.summable_sq (hq : BoundedGridEnergy T X) (hT : 0 < T)
    (hc : IsCadlag X) : Summable (fun s : Ioc 0 T => ‖X s - leftLim X s‖^2) :=
  EnergyAlong.summable_sq (k := id) hq strictMono_id hT hc

/-- In the quadratic Taylor expansion only the jumps contribute to the limit
of the sum of errors. The continuous part has vanishing error. -/
theorem EnergyAlong.secondError_limit [ProperSpace E]
    (hq : EnergyAlong T X k) (hmono : StrictMono k) (hT : 0 < T) (hc : IsCadlag X) (hf : ContDiff ℝ 2 f) :
    Tendsto (gridSum T X (secondError f) ∘ k) atTop
      (𝓝 (∑' s, jumpValue T X (secondError f) s)) := by
  have hsum := hq.summable_jumps hmono hT hc (continuous_secondError hf) (secondError_growth hf)
  obtain ⟨K,hK,hk⟩ := hq
  obtain ⟨R,hR⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  have hb (t) (ht : t ∈ Icc 0 T) : ‖X t‖ ≤ R := hR _ ⟨t,ht,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hd⟩ := secondError_uniform hf R (div_pos hη hK)
  obtain ⟨U,ρ,hρ,hu⟩ := controlled_cells hc T hδ
  obtain ⟨S,hS,hUs⟩ := (((Metric.tendsto_nhds.mp hsum.hasSum) η hη).and
    (eventually_ge_atTop U)).exists
  let a := ∑ s ∈ S, jumpValue T X (secondError f) s
  filter_upwards [((itoMesh_tendsto T).comp hmono.tendsto_atTop).eventually (gt_mem_nhds hρ),
    Metric.tendsto_nhds.mp ((jumpIndex_sum hc (continuous_secondError hf) S).comp
      hmono.tendsto_atTop) η hη] with m hm hn
  let n := k m
  change itoMesh T n < ρ at hm
  let V := S.image (jumpIndex T n)
  let b := ∑ i ∈ V, cellValue T X (secondError f) n i
  have hb' : dist (gridSum T X (secondError f) n) b ≤ η := by
    have hs := jumpIndex_subset T n S
    rw [dist_eq_norm]
    dsimp only [gridSum,b,V]
    rw [← Finset.sum_sdiff_eq_sub hs]
    apply le_trans (norm_sum_le _ _)
    have hsmall (i) (hi : i ∈ Finset.range (n+1) \ V) :
        ‖X (itoNode T n (i+1)) - X (itoNode T n i)‖ < δ := by
      have hle := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
      refine hu _ _ (itoNode_mem hT hle.le).1 ((itoNode_mono hT n) (Nat.lt_succ_self i)).le
        (itoNode_mem hT hle).2 ?_ ?_
      · rwa [itoNode_succ,add_sub_cancel_left]
      · intro s hs' hmem
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr
          ⟨s,hUs hs',grid_cell_unique hT (jumpIndex_spec n s).2 hmem⟩)
    refine (cell_bound hT hb (g := secondError f) (S := Finset.range (n+1) \ V)
      Finset.sdiff_subset (div_pos hη hK).le ?_).trans ?_
    · intro i hi x y hx hy h₁ h₂
      exact hd x y h₁ h₂ (by rw [hx,hy]; exact hsmall i hi)
    · exact (mul_le_mul_of_nonneg_left (hk m) (div_pos hη hK).le).trans_eq
        (div_mul_cancel₀ _ hK.ne')
  exact (dist_triangle _ b _).trans_lt ((add_le_add hb'
    ((dist_triangle _ a _).trans (add_le_add hn.le hS.le))).trans_lt (by unfold η; linarith))

theorem BoundedGridEnergy.secondError_limit [ProperSpace E]
    (hq : BoundedGridEnergy T X) (hT : 0 < T) (hc : IsCadlag X) (hf : ContDiff ℝ 2 f) :
    Tendsto (gridSum T X (secondError f)) atTop
      (𝓝 (∑' s, jumpValue T X (secondError f) s)) :=
  EnergyAlong.secondError_limit (k := id) hq strictMono_id hT hc hf

end LevyIntegration.Ito
