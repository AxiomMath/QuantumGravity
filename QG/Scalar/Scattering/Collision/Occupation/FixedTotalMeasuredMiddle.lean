import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution
import QG.Scalar.Scattering.Collision.Mixed.MixedRestDuhamelBounds

/-! The strong middle limit suffices with measured convergence of both dressed exits. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace QG.Scalar.Scattering
open ScalarModel Recognition

local notation "UnitRest" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

/-- The middle operator in the two-crossing integral is the full physical
group, transported to unit rest, at the elapsed time between the crossings. -/
def fixedTotalCrossingMiddle (P : Four) (hP : P ∈ futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) (s : ℝ × ℝ) :
    Op UnitRest :=
  unitaryOp ((fixedTotalRestGroup P hP G).U (s.2-s.1))

private theorem fixedTotalCrossingMiddle_norm_le (P : Four) (hP : P ∈ futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P hP)) (s : ℝ × ℝ) :
    ‖fixedTotalCrossingMiddle P hP G s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖(fixedTotalRestGroup P hP G).U (s.2-s.1) v‖ ≤ 1 * ‖v‖
  rw [LinearIsometryEquiv.norm_map, one_mul]

/-- The measured two-crossing expression converges when the transported
middle evolutions converge strongly and the two dressed endpoints converge
in their respective L² spaces, with uniform endpoint bounds on the time triangle. -/
theorem tendsto_fixedTotalMeasuredMiddle {ι X Y : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P : ι → Four} (hP : ∀ i, P i ∈ futureCone) {Q : Four} (hQ : Q ∈ futureCone)
    (G : ∀ i, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (P i) (hP i)))
    (W : BoundedInteraction.Group (fixedTotalOccupationSumHilbert Q hQ))
    (hstrong : ∀ t u, Tendsto (fun i => (fixedTotalRestGroup (P i) (hP i) (G i)).U t u) l
      (𝓝 ((fixedTotalRestGroup Q hQ W).U t u)))
    {f : ι → ℝ × ℝ → Lp (UnitRest).E 2 μ} {f₀ : ℝ × ℝ → Lp (UnitRest).E 2 μ}
    {g : ι → ℝ × ℝ → Lp (UnitRest).E 2 ν} {g₀ : ℝ × ℝ → Lp (UnitRest).E 2 ν}
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν)) {M B D : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M)
    (hcont : ∀ᶠ i in l, Continuous (f i) ∧ Continuous (g i))
    (hbound : ∀ᶠ i in l, ∀ s ∈ mixedDuhamelTimes, ‖f i s‖ ≤ B ∧ ‖g i s‖ ≤ D)
    (hf : ∀ᵐ s ∂mixedDuhamelMeasure, Tendsto (fun i => f i s) l (𝓝 (f₀ s)))
    (hg : ∀ᵐ s ∂mixedDuhamelMeasure, Tendsto (fun i => g i s) l (𝓝 (g₀ s))) :
    Tendsto (fun i => mixedRestDuhamelKernel (fixedTotalCrossingMiddle (P i) (hP i) (G i))
      (f i) (g i) hω hM hωB) l
      (𝓝 (mixedRestDuhamelKernel (fixedTotalCrossingMiddle Q hQ W) f₀ g₀ hω hM hωB)) := by
  apply tendsto_mixedRestDuhamelKernel (C := 1) (B := B) (D := D)
    hω hM zero_le_one hB hωB _ _ _ _ hf hg
  · filter_upwards [hcont] with i hi
    apply Continuous.aestronglyMeasurable
    refine continuous_crossingKernelLp_of_strong (fun v => ?_)
      (fixedTotalCrossingMiddle_norm_le (P i) (hP i) (G i)) hi.1 hi.2 hω hM hωB
    exact ((fixedTotalRestGroup (P i) (hP i) (G i)).continuous v).comp
      (continuous_snd.sub continuous_fst)
  · exact hbound.mono fun i h s hs =>
      ⟨fixedTotalCrossingMiddle_norm_le (P i) (hP i) (G i) s, h s hs⟩
  · exact ae_of_all _ (fixedTotalCrossingMiddle_norm_le Q hQ W)
  · exact ae_of_all _ fun s v => hstrong (s.2-s.1) v

end QG.Scalar.Scattering
