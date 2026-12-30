import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPlaneCubic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The deterministic annular estimate on the original measured cubic. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering
open private shearShell_measurable
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinCubicCoefficient_measurable
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-- An assignment of the three ordered slots to the original dyadic annuli. -/
def responseCalibrationAnnulusAssignment (s : Fin 3 → ℝ) : Set (Shell 3) :=
  {k | ∀ i, ‖k i‖ ∈ Ico (s i) (2 * s i)}

private theorem responseCalibrationAnnulusAssignment_measurable (s : Fin 3 → ℝ) :
    MeasurableSet (responseCalibrationAnnulusAssignment s) := by
  rw [show responseCalibrationAnnulusAssignment s =
    ⋂ i, (fun k : Shell 3 => ‖k i‖) ⁻¹' Ico (s i) (2 * s i) by
      ext k
      simp [responseCalibrationAnnulusAssignment]]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (measurable_norm.comp (measurable_pi_apply i))

/-- The cubic density with its ordered annular assignment. -/
def responseCalibrationAnnularCubic (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (k : Shell 3) (a : Spins 3) : ℂ :=
  (responseCalibrationAnnulusAssignment s).indicator
    (fun q => responseCalibrationPlaneCubic c j ρ μ q a) k

private theorem responseCalibrationAnnularCubic_measurable (c : Constants) (j : ℕ)
    {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (s : Fin 3 → ℝ) (a : Spins 3) :
    Measurable (fun k => responseCalibrationAnnularCubic c j ρ μ s k a) := by
  have hnorm (i : Fin 3) : Measurable (fun k : Shell 3 => ‖k i‖) :=
    measurable_norm.comp (measurable_pi_apply i)
  have hscale : Measurable (fun k : Shell 3 => Real.sqrt (∑ ν, ‖k ν‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (hnorm i).pow_const 2)
  have hprod : Measurable (fun k : Shell 3 => ∏ ν, μ ((j : ℝ)^100 * ‖k ν‖)) :=
    Finset.measurable_prod _ fun i _ => hμ.comp ((hnorm i).const_mul _)
  exact ((Complex.continuous_ofReal.measurable.comp ((hρ.comp hscale).mul hprod)).mul
    ((trialEinsteinCubicCoefficient_measurable c a).indicator shearShell_measurable)).indicator
      (responseCalibrationAnnulusAssignment_measurable s)

private def smallLegMajorant (B u : ℝ) : Space3 → ℝ :=
  (Metric.closedBall (0 : Space3) (2*u)).indicator (fun _ => B/u)

private theorem smallLegMajorant_mem (B u : ℝ) : MemLp (smallLegMajorant B u) 2 volume :=
  memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (Or.inr measure_closedBall_lt_top.ne)

private theorem smallLegMajorant_integral_sq (B : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ k, smallLegMajorant B u k ^ 2) = (32 * Real.pi / 3) * B^2 * u := by
  have hm : (fun k => smallLegMajorant B u k ^ 2) =
      (Metric.closedBall (0 : Space3) (2*u)).indicator (fun _ => (B/u)^2) := by
    funext k
    by_cases hk : k ∈ Metric.closedBall (0 : Space3) (2*u) <;> simp [smallLegMajorant, hk]
  rw [hm, integral_indicator_const _ measurableSet_closedBall,
    Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*u),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3), smul_eq_mul]
  field_simp; ring

private theorem smallLegMajorant_sqrt {B u : ℝ} (hB : 0 ≤ B) (hu : 0 < u) :
    Real.sqrt (∫ k, smallLegMajorant B u k ^ 2) =
      (Real.sqrt (32 * Real.pi / 3) * B) * Real.sqrt u := by
  rw [smallLegMajorant_integral_sq B hu,
    Real.sqrt_mul (by positivity : 0 ≤ 32 * Real.pi / 3 * B^2),
    Real.sqrt_mul (by positivity : 0 ≤ 32 * Real.pi / 3), Real.sqrt_sq hB]

private theorem spinTriple_smallThird (a b d : Component)
    {K : Shell 3 → ℂ} {M : Space3 → ℝ} {f g h : Amp}
    (hK : Measurable K) (hM : MemLp M 2 volume)
    (hKM : ∀ k, ‖K k‖ ≤ M (k 2)) (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    Integrable (spinTriple a b d K f g h) volume ∧
      ‖∫ p, spinTriple a b d K f g h p‖ ≤
        Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h := by
  let σ := Equiv.swap (1 : Fin 3) 2
  let T (p : Space3 × Space3) := (p.1, -p.1 - p.2)
  let K' (k : Shell 3) := K (k ∘ σ)
  have hT : MeasurePreserving T volume volume := plane_pair 0 2 (by decide)
  have hK' : Measurable K' := hK.comp <| measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have hKM' (k : Shell 3) : ‖K' k‖ ≤ M (k 1) := by
    simpa [K', σ] using hKM (k ∘ σ)
  have hreparam : spinTriple a b d K f g h = (spinTriple a d b K' f h g) ∘ T := by
    funext p
    have hp : planeTriple (T p) ∘ σ = planeTriple p := by
      funext i
      fin_cases i <;> simp [σ, T, planeTriple, Equiv.swap_apply_def]
    have ht : -(T p).1 - (T p).2 = p.2 := by dsimp [T]; abel
    simp only [spinTriple, Function.comp_apply, K', hp, ht, T]
    ring
  have hi := spinTriple_integrable a d b hK' hM hKM' hf hh hg
  rw [hreparam]
  refine ⟨hT.integrable_comp_of_integrable hi, ?_⟩
  have hIntegral := plane_integral_comp (G := spinTriple a d b K' f h g) hT
    hi.aestronglyMeasurable
  change ‖∫ p, spinTriple a d b K' f h g (T p)‖ ≤ _
  rw [hIntegral]
  exact (spinTriple_bound a d b hK' hM hKM' hf hh hg).trans_eq (by ring)

/-- The summed plane integral for an ordered annular assignment. -/
def responseCalibrationCubicValue (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (f g h : Amp) : ℂ :=
  ∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => responseCalibrationAnnularCubic c j ρ μ s k a) f g h p

/-- On the original Lebesgue conserving plane, the two large annular slots give
a leading constant depending only on the physical constants and their fixed
radial window. The remaining slot gains the square root of its annulus radius. -/
theorem responseCalibration_cubicValue_bound
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ρ μ : ℝ → ℝ), Measurable ρ → Measurable μ →
      (∀ x, |ρ x| ≤ 1) → (∀ x, |μ x| ≤ 1) →
      ∀ (s : Fin 3 → ℝ),
      L ≤ s 0 → 2 * s 0 ≤ H → L ≤ s 1 → 2 * s 1 ≤ H → 0 < s 2 → s 2 ≤ H →
      ∀ (f g h : Amp), Amplitude f → Amplitude g → Amplitude h →
        (∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2)
          (fun k => responseCalibrationAnnularCubic c j ρ μ s k a) f g h) volume) ∧
        ‖responseCalibrationCubicValue c j ρ μ s f g h‖ ≤
          C * Real.sqrt (s 2) * normAmp f * normAmp g * normAmp h := by
  obtain ⟨B, hB, hPoint⟩ := responseCalibration_plane_cubic_small_leg c hL hH
  let D := Real.sqrt (32 * Real.pi / 3) * B
  refine ⟨(Fintype.card (Spins 3) : ℝ) * D, by dsimp [D]; positivity, ?_⟩
  intro j ρ μ hρm hμm hρ hμ s h₀ h₀H h₁ h₁H h₂ h₂H f g h hf hg hh
  have hmaj (a : Spins 3) (k : Shell 3) :
      ‖responseCalibrationAnnularCubic c j ρ μ s k a‖ ≤ smallLegMajorant B (s 2) (k 2) := by
    by_cases hk : k ∈ responseCalibrationAnnulusAssignment s
    · have hs : k 2 ∈ Metric.closedBall (0 : Space3) (2 * s 2) :=
        mem_closedBall_zero_iff.mpr (hk 2).2.le
      rw [responseCalibrationAnnularCubic, indicator_of_mem hk, smallLegMajorant, indicator_of_mem hs]
      exact hPoint j ρ μ hρ hμ h₂ h₂H k a
        ⟨h₀.trans (hk 0).1, (hk 0).2.le.trans h₀H⟩
        ⟨h₁.trans (hk 1).1, (hk 1).2.le.trans h₁H⟩ ⟨(hk 2).1, (hk 2).2.le⟩
    · rw [responseCalibrationAnnularCubic, indicator_of_notMem hk, norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg hB h₂.le) _
  have hspin (a : Spins 3) := spinTriple_smallThird (a 0) (a 1) (a 2)
    (responseCalibrationAnnularCubic_measurable c j hρm hμm s a)
    (smallLegMajorant_mem B (s 2)) (hmaj a) hf hg hh
  refine ⟨fun a => (hspin a).1, ?_⟩
  unfold responseCalibrationCubicValue
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, D * Real.sqrt (s 2) * normAmp f * normAmp g * normAmp h :=
      Finset.sum_le_sum fun a _ => by simpa only [smallLegMajorant_sqrt hB h₂] using (hspin a).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QG.Scalar.Fields
