import QG.ScalarModel.Oscillators

/-! Countable dense sets for the actual Schwartz topology and separability
of the untruncated oscillator carrier. The compactification records every
weighted derivative with value zero at infinity. -/

noncomputable section
open Filter Topology MeasureTheory Module
open scoped OnePoint
namespace QG.Approximation
open ScalarModel

section Schwartz

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem weightedDerivative_vanishes (f : SchwartzMap E F) (k n : ℕ) :
    Tendsto (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ n f x) (cocompact E) (𝓝 0) := by
  have h : Tendsto (fun x : E => ‖x‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
  apply squeeze_zero_norm' _ (h.const_div_atTop (SchwartzMap.seminorm ℝ (k+1) n f))
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ hx]
  convert SchwartzMap.le_seminorm ℝ (k+1) n f x using 1
  ring

def weightedDerivative (f : SchwartzMap E F) (i : ℕ × ℕ) :
    C(OnePoint E, E [×i.2]→L[ℝ] F) where
  toFun x := x.elim 0 (fun y => ‖y‖ ^ i.1 • iteratedFDeriv ℝ i.2 f y)
  continuous_toFun := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    exact ⟨weightedDerivative_vanishes f _ _,
      (continuous_norm.pow _).smul ((f.smooth i.2).continuous_iteratedFDeriv le_rfl)⟩

theorem weightedDerivative_dist (f g : SchwartzMap E F) (i : ℕ × ℕ) :
    dist (weightedDerivative f i) (weightedDerivative g i) =
      schwartzSeminormFamily ℝ E F i (f - g) := by
  refine (dist_eq_norm (weightedDerivative f i) (weightedDerivative g i)).trans ?_
  have he (x : E) :
      ‖(weightedDerivative f i - weightedDerivative g i) x‖ =
      ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (⇑(f - g)) x‖ := by
    change ‖‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 f x -
      ‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 g x‖ =
        ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (⇑f - ⇑g) x‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      iteratedFDeriv_sub (f.smooth i.2) (g.smooth i.2), Pi.sub_apply]
  apply le_antisymm
  · refine (ContinuousMap.norm_le (weightedDerivative f i - weightedDerivative g i)
      (apply_nonneg (schwartzSeminormFamily ℝ E F i) (f-g))).mpr ?_
    rw [OnePoint.forall]
    refine ⟨?_, fun x => (he x).trans_le (SchwartzMap.le_seminorm ℝ _ _ _ x)⟩
    change ‖(0 : E [×i.2]→L[ℝ] F) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    exact apply_nonneg _ _
  · refine SchwartzMap.seminorm_le_bound ℝ i.1 i.2 (f-g)
      (norm_nonneg (weightedDerivative f i - weightedDerivative g i)) ?_
    intro x
    rw [← he]
    exact ContinuousMap.norm_coe_le_norm _ _

theorem weightedDerivative_inducing :
    IsInducing (weightedDerivative (E := E) (F := F)) := by
  have hi (l : Filter (SchwartzMap E F)) (f : SchwartzMap E F) :
      l ≤ 𝓝 f ↔ l ≤ comap weightedDerivative (𝓝 (weightedDerivative f)) := by
    change Tendsto id l (𝓝 f) ↔ _
    rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds, ← tendsto_iff_comap,
      tendsto_pi_nhds]
    apply forall_congr'
    intro i
    have hm := Metric.tendsto_nhds (f := l) (a := weightedDerivative f i)
      (u := fun x => weightedDerivative x i)
    simp only [weightedDerivative_dist] at hm
    exact hm.symm
  exact isInducing_iff_nhds.mpr fun f =>
    le_antisymm ((hi _ f).mp le_rfl) ((hi _ f).mpr le_rfl)

variable [FiniteDimensional ℝ F]

theorem finite_derivative_space (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] F) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ n ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.toLinearEquiv.finiteDimensional

theorem schwartz_secondCountable : SecondCountableTopology (SchwartzMap E F) := by
  let : SecondCountableTopology (OnePoint E) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (finrank ℝ E + 1)) (by simp)).secondCountableTopology
  let dim (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] F) := finite_derivative_space n
  exact weightedDerivative_inducing.secondCountableTopology

end Schwartz

theorem osc_separable (n : ℕ) : TopologicalSpace.SeparableSpace (Osc n) := by
  let : SecondCountableTopology (SchwartzMap (Coord n) ℂ) := schwartz_secondCountable
  exact (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure (Coord n)))
    (p := 2) (by norm_num)).separableSpace (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous

def oscillatorSpace (n : ℕ) : Hilbert where
  E := Osc n
  separable := osc_separable n

end QG.Approximation
