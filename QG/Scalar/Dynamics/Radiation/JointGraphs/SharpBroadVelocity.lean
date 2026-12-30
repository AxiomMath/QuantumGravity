import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocity

/-! Weighted velocity bounds for every radius of the Newton shell. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)

namespace QG.Scalar.Dynamics.Radiation

open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000

variable {c : Constants} {N : ℕ}

private theorem broad_velocity_annular_weight (w : SplittingWindows N c) (i m : ℕ)
    {L : ℝ} (hL : 0 < L) {b : Amp} (hb : Amplitude b)
    (hs : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → b k = 0) :
    let s := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let g := dilate L⁻¹ b
    Amplitude g ∧ Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤
        ((1+6*L/s)^m*(2+24*u*(s/L))) * normAmp b := by
  intro s u g
  let I := (fun k : Space3 => L⁻¹ • k) ⁻¹' idealColourLocalRegion w i
  have hs₀ : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu₀ : 0 < u := zero_lt_one.trans_le (idealColourCut_stage w i).1
  have hI : MeasurableSet I := (idealColourLocalRegion_measurable w i).preimage
    (by fun_prop : Measurable (fun k : Space3 => L⁻¹ • k))
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL) hb
  have hgSupport : ∀ᵐ k ∂volume, k ∉ I → g k = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hL.ne')).ae hs] with k hk hOut
    have hZero : b (L⁻¹ • k) = 0 := hk hOut
    funext l
    change _ * b (L⁻¹ • k) l = (0 : ℂ)
    rw [hZero, Pi.zero_apply, mul_zero]
  have hWeight (k : Space3) (hk : k ∈ I) :
      |labelWeight m k| ≤ (1+6*L/s)^m*(2+24*u*(s/L)) := by
    have hk' : ‖L⁻¹ • k‖ ∈ Icc (1/(24*s*u)) (6/s) := hk
    have hNorm : ‖k‖ = L * ‖L⁻¹ • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← mul_assoc,
        mul_inv_cancel₀ hL.ne', one_mul]
    have hUpper : ‖k‖ ≤ 6*L/s := calc
      _ = L * ‖L⁻¹ • k‖ := hNorm
      _ ≤ L * (6/s) := mul_le_mul_of_nonneg_left hk'.2 hL.le
      _ = _ := by ring
    have hLower : (24*u*(s/L))⁻¹ ≤ ‖k‖ := calc
      _ = L * (1/(24*s*u)) := by field_simp
      _ ≤ L * ‖L⁻¹ • k‖ := mul_le_mul_of_nonneg_left hk'.1 hL.le
      _ = _ := hNorm.symm
    have hSize : 0 < 24*u*(s/L) := by positivity
    have hk₀ : 0 < ‖k‖ := (inv_pos.mpr hSize).trans_le hLower
    have hSing : ‖k‖^(-3/4 : ℝ) ≤ 1 + ‖k‖⁻¹ := calc
      _ = (‖k‖⁻¹)^(3/4 : ℝ) := by
        rw [show (-3/4 : ℝ) = -(3/4 : ℝ) by ring, Real.inv_rpow hk₀.le,
          Real.rpow_neg hk₀.le]
      _ ≤ _ := by
        have hInv₀ := inv_nonneg.mpr hk₀.le
        by_cases hInv₁ : 1 ≤ ‖k‖⁻¹
        · have h : (‖k‖⁻¹)^(3/4 : ℝ) ≤ ‖k‖⁻¹ := by
            conv_rhs => rw [← Real.rpow_one (‖k‖⁻¹)]
            exact Real.rpow_le_rpow_of_exponent_le hInv₁ (by norm_num)
          exact h.trans (le_add_of_nonneg_left zero_le_one)
        · exact (Real.rpow_le_one hInv₀ (le_of_not_ge hInv₁) (by norm_num)).trans
            (le_add_of_nonneg_right hInv₀)
    have hInv : ‖k‖⁻¹ ≤ 24*u*(s/L) := (inv_le_comm₀ hk₀ hSize).mpr hLower
    have hPoly : (1+‖k‖)^m ≤ (1+6*L/s)^m :=
      pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hUpper) _
    have hBound : 1 + ‖k‖^(-3/4 : ℝ) ≤ 2+24*u*(s/L) := by
      linarith only [hSing, hInv]
    rw [abs_of_nonneg (labelWeight_nonneg m k), labelWeight]
    exact mul_le_mul hPoly hBound (by positivity) (by positivity)
  obtain ⟨hgW, hNorm⟩ := pulse_weight_indicator hg hI (LabelBounds.measurable_labelWeight m)
    (by positivity : 0 ≤ (1+6*L/s)^m*(2+24*u*(s/L))) hWeight
  have he : weightAmp (labelWeight m) (I.indicator g) =ᵐ[volume] weightAmp (labelWeight m) g := by
    filter_upwards [hgSupport] with k hk
    by_cases h : k ∈ I
    · rw [weightAmp, weightAmp, indicator_of_mem h]
    · rw [weightAmp, weightAmp, indicator_of_notMem h, hk h]
  refine ⟨hg, amplitude_of_ae_eq hgW he, ?_⟩
  rw [← normAmp_ae_eq he, ← normAmp_dilate (inv_pos.mpr hL) b]
  exact hNorm

/-- The comoving velocity costs only the amplitude of the incident centre on the shell. -/
theorem broad_velocity_weight (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i m : ℕ) {f : Amp} (hf : Amplitude f),
      let s := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      let g := newtonCubicVelocity C w i hL hf
      let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
      Amplitude g ∧ Amplitude (weightAmp (labelWeight m) g) ∧
        normAmp (weightAmp (labelWeight m) g) ≤
          ((1+6*L/s)^m*(2+24*u*(s/L)))*(K*u^122/s*d^2) := by
  obtain ⟨K, hK, price⟩ := idealColourContact_physical_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  let K' := (4/c.hbar)*K
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity [c.quantum]
  refine ⟨K', hK', ?_⟩
  intro L hL i m f hf s u g d
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu₀ : 0 < u := zero_lt_one.trans_le (idealColourCut_stage w i).1
  let hX := dilate_valid hL₀ (line_valid hf L)
  let b := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX
  have hb : Amplitude b := idealColourVelocity_amplitude completedSectors c _ hX
  obtain ⟨hSupport, _, hLocal⟩ := idealColourVelocity_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX
  have hPhysical : normAmp b ≤ K' * u^122/s*d^2 := calc
    _ ≤ (4/c.hbar) * ‖newtonCubicBlock C w i‖ * d^2 := hLocal
    _ ≤ (4/c.hbar) * (K*u^122/s) * d^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (price i (newtonCubicContact C w i) (newton_cubic_contacts C w i))
          (by positivity [c.quantum])) (sq_nonneg d)
    _ = _ := by dsimp only [K']; ring
  obtain ⟨hg, hgW, hWeight⟩ := broad_velocity_annular_weight w i m hL₀ hb hSupport
  exact ⟨hg, hgW, hWeight.trans (mul_le_mul_of_nonneg_left hPhysical (by positivity))⟩

end QG.Scalar.Dynamics.Radiation
