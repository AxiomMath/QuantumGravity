import QG.Scalar.Scattering.SoftLimits.Packets.SoftTraceDecay
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTracePrice

/-! Weak angular decay is stable under dominated convergence of the
angular kernel. No growth rate relative to the jitter width is required. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

attribute [local instance] pairSpectralMeasureFiniteMeasure

theorem softTrace_angle_measurable (c : Constants) (a : ℝ) (s : Option ℝ) (P : Four)
    (l : Space3) (i : Component) :
    Measurable (fun n => softTrace c a s (boostedRestPair P n) l i) := by
  have hp : Measurable (boostedRestPair P) := measurable_boostedRestPair.of_uncurry_left
  have hpair : Measurable (fun n => (boostedRestPair P n, l)) := hp.prodMk measurable_const
  have h := (measurable_softTrace c a s i).comp hpair
  simpa only [Function.comp_def] using h

set_option maxHeartbeats 600000 in
/-- The incident projection may carry a moving kernel, including the
smooth incident packet, with one common angular majorant. -/
theorem softTrace_decay_moving (c : Constants) (P : Four) (hP : ‖P.2‖ < P.1)
    (l : Space3) (hl : l ≠ 0) (i : Component)
    {a t : ℕ → ℝ} (ht : Tendsto (fun j => a j ^ 6 * t j) atTop (cocompact ℝ))
    {f : ℕ → Angle → ℂ} {g : Angle → ℂ}
    (hf : ∀ j, Measurable (f j)) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ j n, ‖f j n‖ ≤ C)
    (hlim : ∀ n, Tendsto (fun j => f j n) atTop (𝓝 (g n))) :
    Tendsto (fun j => ∫ n, f j n *
      (softTrace c (a j) none (boostedRestPair P n) l i -
        softTrace c (a j) (some (t j)) (boostedRestPair P n) l i) ∂phaseTwo) atTop (𝓝 0) := by
  let D := 4 * P.1 + 4 * P.1
  let Z (j : ℕ) (n : Angle) := softTrace c (a j) none (boostedRestPair P n) l i -
    softTrace c (a j) (some (t j)) (boostedRestPair P n) l i
  have hm (j : ℕ) : Measurable (Z j) :=
    (softTrace_angle_measurable c (a j) none P l i).sub
      (softTrace_angle_measurable c (a j) (some (t j)) P l i)
  have hZ (j n) : ‖Z j n‖ ≤ D := by
    have h (s) := norm_softTrace_le c (a j) s (boostedRestPair P n) hl i
    simp only [total_boostedRestPair P hP n] at h
    exact (norm_sub_le _ _).trans (add_le_add (h none) (h (some (t j))))
  have hg : Integrable g phaseTwo := by
    apply (integrable_const C).mono'
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun j => (hf j).aestronglyMeasurable) (Eventually.of_forall hlim)
    exact Eventually.of_forall fun n =>
      le_of_tendsto (hlim n).norm (Eventually.of_forall fun j => hB j n)
  have hg' (n) : ‖g n‖ ≤ C :=
    le_of_tendsto (hlim n).norm (Eventually.of_forall fun j => hB j n)
  have hI (j) : Integrable (fun n => g n * Z j n) phaseTwo :=
    (integrable_const (C * D)).mono' (hg.aestronglyMeasurable.mul
      (hm j).aestronglyMeasurable) <| Eventually.of_forall fun n => by
        rw [norm_mul]
        exact mul_le_mul (hg' n) (hZ j n) (norm_nonneg _) hC
  let E (j : ℕ) (n : Angle) := (f j n - g n) * Z j n
  have he (j) : AEStronglyMeasurable (E j) phaseTwo :=
    ((hf j).aestronglyMeasurable.sub hg.aestronglyMeasurable).mul
      (hm j).aestronglyMeasurable
  have hbound (j) : ∀ᵐ n ∂phaseTwo, ‖E j n‖ ≤ (C+C)*D :=
    Eventually.of_forall fun n => by
      rw [show ‖E j n‖ = _ from norm_mul _ _]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hB j n) (hg' n)))
        (hZ j n) (norm_nonneg _) (add_nonneg hC hC)
  have hE : Tendsto (fun j => ∫ n, E j n ∂phaseTwo) atTop (𝓝 0) := by
    rw [← integral_zero Angle ℂ (μ := phaseTwo)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C+C)*D) he
      (integrable_const _) hbound (Eventually.of_forall fun n => ?_)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hdist := tendsto_iff_dist_tendsto_zero.mp (hlim n)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (show Tendsto (fun j => dist (f j n) (g n) * D) atTop (𝓝 0) from
        by simpa only [zero_mul] using hdist.mul_const D)
    rw [dist_eq_norm,show ‖E j n‖ = _ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_left (hZ j n) (norm_nonneg _)
  have hfixed := softTrace_decay c P hP l hl i g hg ht
  rw [← zero_add (0:ℂ)]
  refine (hE.add hfixed).congr fun j => ?_
  change (∫ n, E j n ∂phaseTwo) + (∫ n, g n * Z j n ∂phaseTwo) = _
  rw [← integral_add ((integrable_const _).mono' (he j) (hbound j)) (hI j)]
  apply integral_congr_ae
  exact Eventually.of_forall fun n => by simp only [E, Z, sub_mul, sub_add_cancel]

end QG.Scalar.Scattering
