import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideRow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandShift
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

/-! The two endpoint counts for applying the measured five-leg form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickPhysicalRemoval_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

variable {H : Hilbert} (S : Sectors H) (n : ℕ)
  {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s) (hr : 0 ≤ r)
  {B : Set Space3} (hB : MeasurableSet B) (v : H.E) (a : Spins 1) (b : Space3)

private theorem outsideProbe_supported (hbar s r : ℝ) (B : Set Space3) (a : Spins 1) :
    ∀ᵐ p ∂volume, p ∉ responseCalibrationOutsideAnnulus s →
      responseCalibrationOutsideProbe hbar s r B (a 0) p = 0 := by
  filter_upwards with p hp
  funext d
  have h : p ∉ responseCalibrationOutsideAnnulus s ∩ B := fun h => hp h.1
  simp [responseCalibrationOutsideProbe, responseCalibrationOutsideWeight, indicator_of_notMem h]

/-- The outside annihilator with index `n` has exactly `n` particles at its
output. The count uses the same physical spectral projection as the
measured five-leg matrix. -/
theorem responseCalibration_outsideRow_total :
    let R := responseCalibrationOutsideRow S n hh hs hr hB v a b
    countNumberSector S n R = R := by
  intro R
  let hf := responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)
  change countNumberSector S n ((fourierNormalization : ℂ) • countOuterRow S n hf v (-b)) = _
  rw [map_smul, countOuterRow, wickPhysicalRemoval_sector]
  rfl

/-- If the outside row removes a particle from the same annulus, the
original sharp count there decreases by one. -/
theorem responseCalibration_outsideRow_active_count (K : ℕ)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {((K+1 : ℕ) : ℝ)} v = v) :
    let R := responseCalibrationOutsideRow S n hh hs hr hB v a b
    ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} R = R := by
  intro R
  let N := (relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
    (responseCalibration_outsideAnnulus_measurable s)).spectral S
  let hf := responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)
  let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf (-b))
  have hsupp := relativeEntry_countProbe_band_support (outsideProbe_supported hbar s r B a) (-b)
  have hcomm := DFunLike.congr_fun (relativeEntry_countAnnihilation_band_event S
    (responseCalibration_outsideAnnulus_measurable s) n (relativeEntry_countProbe_memLp hf (-b))
    hsupp (measurableSet_singleton ((K+1 : ℕ) : ℝ))) v
  change L (N.P {((K+1 : ℕ) : ℝ)} v) =
    N.P ((fun u : ℝ => 1 + u) ⁻¹' {((K+1 : ℕ) : ℝ)}) (L v) at hcomm
  have hSet : (fun u : ℝ => 1 + u) ⁻¹' {((K+1 : ℕ) : ℝ)} = {(K : ℝ)} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, Nat.cast_add, Nat.cast_one]
    rw [add_comm (K : ℝ) 1, add_right_inj]
  change N.P {(K : ℝ)} ((fourierNormalization : ℂ) • L v) = (fourierNormalization : ℂ) • L v
  rw [map_smul]
  rw [hv, hSet] at hcomm
  rw [← hcomm]

/-- A disjoint annular count is unchanged under the outside annihilator. -/
theorem responseCalibration_outsideRow_spectator_count {A : Set Space3} (hA : MeasurableSet A)
    (hd : Disjoint (responseCalibrationOutsideAnnulus s) A) (K : ℕ)
    (hv : ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)} v = v) :
    let R := responseCalibrationOutsideRow S n hh hs hr hB v a b
    ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)} R = R := by
  intro R
  let P := ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)}
  let hf := responseCalibration_outsideProbe_amplitude hh hs hr hB (a 0)
  let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf (-b))
  have hs₀ := relativeEntry_countProbe_band_support (outsideProbe_supported hbar s r B a) (-b)
  have hsupp : ∀ᵐ z ∂dm 1, z.1 0 ∈ A →
      relativeEntry_countProbe (responseCalibrationOutsideProbe hbar s r B (a 0)) (-b) z = 0 :=
    hs₀.mono fun _ hz hza => hz fun hzs => Set.disjoint_left.mp hd hzs hza
  have hcomm := DFunLike.congr_fun (relativeEntry_countAnnihilation_spectator_event S hA n
    (relativeEntry_countProbe_memLp hf (-b)) hsupp (measurableSet_singleton (K : ℝ))) v
  change L (P v) = P (L v) at hcomm
  change P ((fourierNormalization : ℂ) • L v) = (fourierNormalization : ℂ) • L v
  rw [map_smul]
  change P v = v at hv
  rw [hv] at hcomm
  rw [← hcomm]

end QG.Scalar.Fields
