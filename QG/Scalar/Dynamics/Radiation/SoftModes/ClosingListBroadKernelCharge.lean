import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import QG.Scalar.Fields.Newton.Profiles.NewtonColourAnnularCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileFloor
import QG.Scalar.Laboratory.Paths.PathLoads

/-! The affine charge controls the incident center on its quadratic shell. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private newtonChargeWeight_abs_le_cap newtonChargeWeight_dilate
  from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The square root of the affine charge controls both the localized center
and the weighted charge direction. -/
theorem broad_kernel_charge (w : SplittingWindows N c) (i : ℕ) {l B : ℝ} (hl : 0 < l)
    (hu : c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹)
    {f : Amp} (hf : Amplitude f) :
    let s := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let q := newtonProfileCentre c l B (1/s) f
    let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
    0 ≤ q ∧ d / s ≤ (24*u/min c.length 1) * Real.sqrt q ∧
      normAmp (broadChargeDirection c l B (1/s) ⟨f,hf⟩) ≤ l/s * Real.sqrt q := by
  intro s u q d
  let W := newtonChargeWeight c l B (1/s)
  let R (k : Space3) := Real.sqrt (W k)
  let M := l / s
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu₁ : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_lt_one.trans_le hu₁
  have hM : 0 < M := div_pos hl hs
  have hW₀ (k : Space3) : 0 ≤ W k := by
    dsimp only [W, newtonChargeWeight]
    split
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hW := newtonChargeWeight_measurable c l B (1/s)
  have hR : Measurable R := hW.sqrt
  have hRCap (k : Space3) : R k ≤ M := by
    have hCap := newtonChargeWeight_abs_le_cap c l B (1/s) k
    change |W k| ≤ (l * (1/s))^2 at hCap
    rw [abs_of_nonneg (hW₀ k), mul_one_div] at hCap
    exact (Real.sqrt_le_sqrt hCap).trans_eq (Real.sqrt_sq hM.le)
  have hRoot : Amplitude (weightAmp R f) :=
    weightAmp_of_bound hf hR hM.le (fun k => by
      rw [abs_of_nonneg (Real.sqrt_nonneg (W k))]
      exact hRCap k)
  have hQ : q = normAmp (weightAmp R f)^2 := by
    change (pairAmp f (weightAmp W f)).re = _
    rw [window_weight_pair, ← energy_annuli_density_norm _ hRoot]
    apply integral_congr_ae
    filter_upwards with k
    rw [sq_weightAmp, Real.sq_sqrt (hW₀ k)]
  have hRootNorm : normAmp (weightAmp R f) = Real.sqrt q :=
    (congrArg Real.sqrt hQ).trans (Real.sqrt_sq (Real.sqrt_nonneg _)) |>.symm
  refine ⟨hQ.symm ▸ sq_nonneg _, ?_, ?_⟩
  · let A := idealColourLocalRegion w i
    let I := (fun k : Space3 => l⁻¹ • k) ⁻¹' A
    let p := min c.length 1 / (24*s*u)
    have hMin : 0 < min c.length 1 :=
      lt_min (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)) zero_lt_one
    have hp : 0 < p := div_pos hMin (by positivity)
    have hlp := mul_pos hl hp
    have hI : MeasurableSet I := (idealColourLocalRegion_measurable w i).preimage
      (by fun_prop : Measurable (fun k : Space3 => l⁻¹ • k))
    have hFloor (k : Space3) (hk : k ∈ I) : l*p ≤ R k := by
      let k₀ := l⁻¹ • k
      have hBand : k₀ ∈ wickVertexDyadic_annulus s u := hk
      have hLab := newtonColourCharge_annulus c hs hu₁ hu 1 (fun _ => k₀)
      simp only [relativeEntry_countBandNumber, newtonColourCharge, Fin.sum_univ_one,
        ite_eq_left hBand, mul_one] at hLab
      have hkEq : l • k₀ = k := by dsimp only [k₀]; rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
      apply (Real.le_sqrt hlp.le (hW₀ k)).2
      change (l*p)^2 ≤ newtonChargeWeight c l B (1/s) k
      rw [← hkEq, newtonChargeWeight_dilate c hl B (1/s), mul_pow]
      exact mul_le_mul_of_nonneg_left hLab (sq_nonneg l)
    let J := I.indicator (fun _ => l*p)
    have hJ : Measurable J := measurable_const.indicator hI
    have hDom (k : Space3) : |J k| ≤ 1 * |R k| := by
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg (W k))]
      by_cases hk : k ∈ I
      · rw [show J k = l*p from indicator_of_mem hk _, abs_of_pos hlp]
        exact hFloor k hk
      · rw [show J k = 0 from indicator_of_notMem hk _, abs_zero]
        exact Real.sqrt_nonneg _
    have hCut : weightAmp J f = (l*p) • I.indicator f := by
      funext k
      change (J k : ℂ) • f k = ((l*p : ℝ) : ℂ) • I.indicator f k
      by_cases hk : k ∈ I
      · rw [show J k = l*p from indicator_of_mem hk _, indicator_of_mem hk]
      · rw [show J k = 0 from indicator_of_notMem hk _, indicator_of_notMem hk]
        simp
    have hValid : Amplitude (I.indicator f) := amplitude_indicator hf hI
    have hLocal := (weightAmp_budget hf hJ hRoot zero_le_one hDom).2
    rw [hCut, normAmp_real_smul _ hValid, abs_of_pos hlp, one_mul, hRootNorm] at hLocal
    have hMem (k : Space3) : l • k ∈ I ↔ k ∈ A := by
      change l⁻¹ • (l • k) ∈ A ↔ k ∈ A
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    have hEq : idealColourLocalCenter w i (dilate l (l • f)) = dilate l (l • I.indicator f) := by
      funext k j
      change A.indicator (dilate l (l • f)) k j = dilate l (l • I.indicator f) k j
      by_cases hk : k ∈ A
      · rw [indicator_of_mem hk]
        change _ * (l • f (l • k)) j = _ * (l • I.indicator f (l • k)) j
        rw [indicator_of_mem ((hMem k).mpr hk)]
      · rw [indicator_of_notMem hk]
        change (0 : ℂ) = _ * (l • I.indicator f (l • k)) j
        rw [indicator_of_notMem (fun h => hk ((hMem k).mp h))]
        simp
    have hd : d = l * normAmp (I.indicator f) := by
      change normAmp (idealColourLocalCenter w i (dilate l (l • f))) = _
      rw [hEq, normAmp_dilate hl, normAmp_real_smul _ hValid, abs_of_pos hl]
    have hPrice : p*d ≤ Real.sqrt q := by
      rw [hd, ← mul_assoc, mul_comm p l]
      exact hLocal
    calc
      d / s = (24*u/min c.length 1) * (p*d) := by
        dsimp only [p]
        field_simp [hs.ne', hu₀.ne', hMin.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hPrice (by positivity)
  · have hDom (k : Space3) : |W k| ≤ M * |R k| := by
      rw [abs_of_nonneg (hW₀ k), abs_of_nonneg (Real.sqrt_nonneg (W k))]
      calc
        W k = R k * R k := (Real.mul_self_sqrt (hW₀ k)).symm
        _ ≤ M * R k := mul_le_mul_of_nonneg_right (hRCap k) (Real.sqrt_nonneg _)
    obtain ⟨hWeight, hPrice⟩ := weightAmp_budget hf hW hRoot hM.le hDom
    change normAmp (Complex.I • weightAmp W f) ≤ M * Real.sqrt q
    rw [normAmp_smul_eq hWeight, Complex.norm_I, one_mul, ← hRootNorm]
    exact hPrice

end QG.Scalar.Dynamics.Radiation
