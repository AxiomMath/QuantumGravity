import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Uniform smallness of the infrared remainder of a fixed probe on capped inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private closingList_cutStone_weighted from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def probeSoftBall (j : ℕ) : Set Space3 :=
  {k | ‖k‖ ≤ 2*((2 : ℝ)^j)⁻¹}

private theorem probeSoftBall_measurable (j : ℕ) : MeasurableSet (probeSoftBall j) :=
  measurableSet_le measurable_norm measurable_const

private theorem probeSoftBall_norm_tendsto {g : Amp} (hg : Amplitude g) :
    Tendsto (fun j => normAmp ((probeSoftBall j).indicator g)) atTop (𝓝 0) := by
  let piece (j : ℕ) : Amp := (probeSoftBall j).indicator g
  let density (u : Amp) (k : Space3) : ℂ := ∑ i, conj (u k i) * u k i
  have hPiece (j : ℕ) : Amplitude (piece j) :=
    amplitude_indicator hg (probeSoftBall_measurable j)
  have hRadius : Tendsto (fun j : ℕ => 2*((2 : ℝ)^j)⁻¹) atTop (𝓝 0) := by
    have hPow : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hPow).const_mul (2 : ℝ)
  have hBound : ∀ᶠ j : ℕ in atTop, ∀ᵐ k : Space3 ∂volume,
      ‖density (piece j) k‖ ≤ ‖density g k‖ :=
    Eventually.of_forall fun j => ae_of_all _ fun k => by
      by_cases hk : k ∈ probeSoftBall j <;> simp [density, piece, hk]
  have hPointwise : ∀ᵐ k : Space3 ∂volume,
      Tendsto (fun j => density (piece j) k) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hRadius.eventually_lt_const (norm_pos_iff.mpr hk)] with j hj
    have hOut : k ∉ probeSoftBall j := not_le.mpr hj
    simp [density, piece, hOut]
  have hIntegral : Tendsto (fun j => ∫ k, density (piece j) k) atTop (𝓝 (0 : ℂ)) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun j k => density (piece j) k) (f := fun _ => 0) (fun k => ‖density g k‖)
      (Eventually.of_forall fun j => (amplitude_integrable (hPiece j) (hPiece j)).aestronglyMeasurable)
      hBound (amplitude_integrable hg hg).norm hPointwise
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hIntegral
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hRe
  simpa [Function.comp_def, normAmp, pairAmp, density, piece] using hSqrt

/-- A sufficiently soft piece of the probe acts within the requested norm
tolerance on the entire incident energy cap. -/
theorem probeSoft_small {c : Constants} (z : Label) (a : ProbePoint)
    {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ j : ℕ, let f := {k : Space3 | ‖k‖ ≤ 2*((2 : ℝ)^j)⁻¹}.indicator (probeLeg c z a)
      ∀ v, ShiftCap c D v →
        ‖(lateShear c).W completedSectors whiteBasis f v - v‖ ≤ ε*‖v‖ := by
  let f (j : ℕ) : Amp := (probeSoftBall j).indicator (probeLeg c z a)
  have hLabel (m : ℕ) : Amplitude (weightAmp (labelWeight m) (probeLeg c z a)) := by
    simpa only [indicator_univ] using
      (probePiece_weight (c := c) z m a (H := univ) MeasurableSet.univ).1
  have hfWeighted (j m : ℕ) : Amplitude (weightAmp (labelWeight m) (f j)) := by
    dsimp only [f]
    rw [weightAmp_indicator]
    exact amplitude_indicator (hLabel m) (probeSoftBall_measurable j)
  have hNorm (m : ℕ) :
      Tendsto (fun j => normAmp (weightAmp (labelWeight m) (f j))) atTop (𝓝 0) := by
    simpa only [f, weightAmp_indicator] using probeSoftBall_norm_tendsto (hLabel m)
  obtain ⟨C, hC, C₀, hC₀, hWeighted⟩ :=
    closingList_cutStone_weighted (x := base c) (lateShear c) completedSectors whiteBasis
  let price (j : ℕ) :=
    C * normAmp (weightAmp (labelWeight 1) (f j)) +
      C₀ * normAmp (weightAmp (labelWeight 0) (f j))
  have hPrice : Tendsto (fun j => price j * (1+D)) atTop (𝓝 0) := by
    simpa only [price, mul_zero, add_zero, zero_mul] using
      (((hNorm 1).const_mul C).add ((hNorm 0).const_mul C₀)).mul_const (1+D)
  obtain ⟨j, hj⟩ := (hPrice.eventually_lt_const hε).exists
  refine ⟨j, fun v hv => ?_⟩
  change ‖(lateShear c).W completedSectors whiteBasis (f j) v - v‖ ≤ ε*‖v‖
  have hf : Amplitude (f j) :=
    amplitude_indicator (probeLeg_valid (c := c) z a) (probeSoftBall_measurable j)
  obtain ⟨u, hu, huN⟩ := reached_wait_capped_power (base c).F.energy
    (freeOrbit (base c).F c.quantum).positive hD zero_le_one hv
  rw [Real.rpow_one] at huN
  obtain ⟨y, hy, hyN⟩ := hWeighted hf (hfWeighted j 1) (hfWeighted j 0) hu
  have hMove := rareReturn_stone_move
    (generators_spec (lateShear c) completedSectors whiteBasis hf).1 hy 0 1
  simp only [one_smul, zero_smul, Shear.W_zero, sub_zero, abs_one, one_mul] at hMove
  have hPrice₀ : 0 ≤ price j := add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
    (mul_nonneg hC₀ (Real.sqrt_nonneg _))
  calc
    _ ≤ ‖y‖ := hMove
    _ ≤ price j * ‖u‖ := hyN
    _ ≤ price j * ((1+D)*‖v‖) := mul_le_mul_of_nonneg_left huN hPrice₀
    _ = (price j * (1+D))*‖v‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hj.le (norm_nonneg v)

end QG.Scalar.Dynamics.Radiation
