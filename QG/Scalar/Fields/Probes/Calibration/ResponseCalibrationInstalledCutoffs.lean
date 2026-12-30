import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationLegHS

/-! Compare the explicit field columns to the selected scattering annular cutoffs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition Fields
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
private theorem installedConjCis (t : ℝ) : conj (cis t) = cis (-t) := by
  simp [cis, ← Complex.exp_conj]

theorem installedOutsideWeight_eq {j : ℕ} (c : Constants) (A : Index j)
    (r : ℝ) (k : Space3) :
    responseCalibrationOutsideWeight c.hbar (radius A) r (unitBand j) k =
      einsteinOutsideWeight c A k / r := by
  unfold responseCalibrationOutsideWeight einsteinOutsideWeight
  change (annulus A ∩ unitBand j).indicator _ k = _
  rw [inter_eq_left.mpr (annulus_subset_unitBand A)]
  by_cases hk : k ∈ annulus A
  · rw [indicator_of_mem hk, ite_eq_left hk]
  · rw [indicator_of_notMem hk, ite_eq_right hk, zero_div]

theorem installedOutsideColumn_eq {j : ℕ} (c : Constants) (A : Index j)
    (r : ℝ) (b k : Space3) :
    responseCalibrationOutsideColumn c r (radius A) (unitBand j) none b k =
      (fourierNormalization : ℂ) * cis ⟪b,k⟫_ℝ * ((einsteinOutsideWeight c A k / r : ℝ) : ℂ) := by
  unfold responseCalibrationOutsideColumn responseCalibrationOutsideMark
  rw [installedOutsideWeight_eq]
  change _ * (((annulus A).indicator (responseCalibrationEnergyMark c none) k : ℝ) : ℂ) = _
  by_cases hk : k ∈ annulus A
  · rw [indicator_of_mem hk, responseCalibrationEnergyMark, Complex.ofReal_one, mul_one, real_inner_comm]
  · rw [show einsteinOutsideWeight c A k = 0 by rw [einsteinOutsideWeight, ite_eq_right hk]]
    simp

theorem installedCutoff_output {j : ℕ} (A : Index j) (p : Space3) :
    responseCalibrationChi (radius A) p * bandMask j p = responseCalibrationChi (radius A) p := by
  change (annulus A).indicator (fun _ => (1 : ℝ)) p * bandMask j p =
    (annulus A).indicator (fun _ => (1 : ℝ)) p
  by_cases hp : p ∈ annulus A
  · simp only [indicator_of_mem hp, bandMask, indicator_of_mem (annulus_subset_unitBand A hp), mul_one]
  · simp only [indicator_of_notMem hp, zero_mul]

private theorem installedIncident_eq {j : ℕ} (c : Constants) (A : Index j)
    (r : ℝ) (k : Space3) (hk : k ∈ annulus A) :
    responseCalibrationIncident c (radius A) r none k = Real.sqrt (c.hbar * ‖k‖) / r := by
  change (annulus A).indicator
    (fun k => Real.sqrt (c.hbar * ‖k‖) / r * responseCalibrationEnergyMark c none k) k =
      Real.sqrt (c.hbar * ‖k‖) / r
  rw [indicator_of_mem hk, responseCalibrationEnergyMark, mul_one]

private theorem installedPairColumn_eq {j : ℕ} (c : Constants) (A : Index j) (L r : ℝ)
    (b k : Space3) (d : Component) (hk : k ∈ annulus A) :
    responseCalibrationLocalColumn c (patch L) r (radius A) true none b d k =
      responseCalibrationTranslate (-b) (fun p a =>
        (cis ⟪b,k⟫_ℝ * ((Real.sqrt (c.hbar * ‖k‖) / r : ℝ) : ℂ)) *
          trialLocalizedColumn (patch L) (fun _ => 1) (pairTaper A) a d p k) := by
  funext p a
  have hχ : responseCalibrationChi (radius A) k = 1 := indicator_of_mem hk _
  have hI := installedIncident_eq c A r k hk
  simp only [responseCalibrationLocalColumn, ite_true, hχ, hI, one_mul, ← pairTaper_eq,
    responseCalibrationTranslate, trialLocalizedColumn, Complex.ofReal_one, mul_one,
    trialWindowKernel_translate (patch L) b p k, inner_neg_left,
    sub_eq_add_neg, inner_add_right, inner_neg_right, cis_add_delay]
  ring

private theorem installedPairAmp_scale (α β : ℂ) (f g : Amp) :
    pairAmp (fun p a => α * f p a) (fun p a => β * g p a) =
      conj α * β * pairAmp f g := by
  unfold pairAmp
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change (∑ a, conj (α * f p a) * (β * g p a)) = conj α * β * ∑ a, conj (f p a) * g p a
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul]
  ring

/-- On the two assigned incident momenta, the explicit inner-pair columns read exactly the
localized Gram with its position character and two divided energy multipliers. -/
theorem installedInnerPair_eq {j : ℕ} (c : Constants) (A : Index j) (L r : ℝ)
    (b k l : Space3) (d h : Component) (hk : k ∈ annulus A) (hl : l ∈ annulus A) :
    pairAmp
      (responseCalibrationLocalColumn c (patch L) r (radius A) true none b d k)
      (responseCalibrationLocalColumn c (patch L) r (radius A) true none b h l) =
      cis ⟪b,l-k⟫_ℝ * trialLocalizedGram (patch L) (fun _ => 1) (pairTaper A) k l d h *
        (((Real.sqrt (c.hbar * ‖k‖) / r) * (Real.sqrt (c.hbar * ‖l‖) / r) : ℝ) : ℂ) := by
  let F (p : Space3) (a : Component) := trialLocalizedColumn (patch L) (fun _ => 1) (pairTaper A) a d p k
  let G (p : Space3) (a : Component) := trialLocalizedColumn (patch L) (fun _ => 1) (pairTaper A) a h p l
  have hGram : pairAmp F G = trialLocalizedGram (patch L) (fun _ => 1) (pairTaper A) k l d h := by
    unfold pairAmp trialLocalizedGram
    exact integral_finsetSum _ fun a _ =>
      (trialLocalizedColumn_memLp (patch_measurable L) measurable_const (pairTaper_measurable A)
        (fun _ => ⟨zero_le_one,le_rfl⟩) (pairTaper_bounds A) (pairTaper_compactSupport A) d a k).star.integrable_mul
      (trialLocalizedColumn_memLp (patch_measurable L) measurable_const (pairTaper_measurable A)
        (fun _ => ⟨zero_le_one,le_rfl⟩) (pairTaper_bounds A) (pairTaper_compactSupport A) h a l)
  rw [installedPairColumn_eq c A L r b k d hk, installedPairColumn_eq c A L r b l h hl,
    responseCalibration_translate_pair]
  change pairAmp (fun p a => _ * F p a) (fun p a => _ * G p a) = _
  rw [installedPairAmp_scale, hGram, map_mul, Complex.conj_ofReal, installedConjCis,
    inner_sub_right, sub_eq_add_neg, cis_add_delay, Complex.ofReal_mul]
  ring

/-- The explicit cubic localizer agrees pointwise on its assigned output
annulus with the installed unit-band column. The remaining position
factor is the common translation of all three output momenta. -/
theorem installedCubicColumn_eq_on_assignment {j : ℕ} (c : Constants) (A : Index j) (L r : ℝ)
    (b k p : Space3) (d a : Component) (hk : k ∈ annulus A) (hp : p ∈ annulus A) :
    responseCalibrationLocalColumn c (patch L) r (radius A) false none b d k p a =
      cis ⟪-b,p⟫_ℝ * (cis ⟪b,k⟫_ℝ * ((Real.sqrt (c.hbar * ‖k‖) / r : ℝ) : ℂ)) *
        trialLocalizedColumn (patch L) (fun _ => 1) (bandMask j) a d p k := by
  have hχk : responseCalibrationChi (radius A) k = 1 := indicator_of_mem hk _
  have hχp : responseCalibrationChi (radius A) p = 1 := indicator_of_mem hp _
  have hI := installedIncident_eq c A r k hk
  have hM : bandMask j p = 1 := indicator_of_mem (annulus_subset_unitBand A hp) _
  simp only [responseCalibrationLocalColumn, Bool.false_eq_true, ite_false, hχk, hχp, hI, hM,
    trialLocalizedColumn, Complex.ofReal_one, one_mul, mul_one,
    trialWindowKernel_translate (patch L) b p k, inner_neg_left,
    sub_eq_add_neg, inner_add_right, inner_neg_right, cis_add_delay]
  ring

end QG.Scalar.Scattering.ParticleCalibration
