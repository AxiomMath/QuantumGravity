import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMark
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideCount

/-! The original sector indices on the signed outside-row endpoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private countOuterRow countOuterRow_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickPhysicalRemoval_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
open private outsideProbe_supported from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideCount
open private outsideMarkedProbe_amplitude from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMark

variable {H : Hilbert} (S : Sectors H) (n : ℕ) (c : Constants)
  {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B)
  (mark : Option Bool) (v : H.E) (a : Spins 1) (b : Space3)

private theorem outsideMarkedProbe_supported :
    ∀ᵐ p ∂volume, p ∉ responseCalibrationOutsideAnnulus s →
      responseCalibrationOutsideMarkedProbe c s r B mark (a 0) p = 0 := by
  filter_upwards [outsideProbe_supported c.hbar s r B a] with p hp h
  funext d
  simp [responseCalibrationOutsideMarkedProbe, weightedAmp, hp h]

/-- The marked row is strongly continuous as the translated annihilator
of a single fixed, signed and screened mode. -/
theorem responseCalibration_outsideMarkedRow_continuous :
    Continuous (responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a) :=
  continuous_const.smul ((countOuterRow_continuous S c.quantum.ne' n
    (outsideMarkedProbe_amplitude c hs hr hB mark (a 0)) v).comp continuous_neg)

/-- The marked annihilator has output total count `n`. -/
theorem responseCalibration_outsideMarkedRow_total :
    let R := responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a b
    countNumberSector S n R = R := by
  intro R
  let hf := outsideMarkedProbe_amplitude c hs hr hB mark (a 0)
  change countNumberSector S n ((fourierNormalization : ℂ) • countOuterRow S n hf v (-b)) = _
  rw [map_smul, countOuterRow, wickPhysicalRemoval_sector]
  rfl

/-- The signed mark preserves momentum support, so the active annular
count drops by one on the same original sharp count projection. -/
theorem responseCalibration_outsideMarkedRow_active_count (K : ℕ)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {((K+1 : ℕ) : ℝ)} v = v) :
    let R := responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a b
    ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
      (responseCalibration_outsideAnnulus_measurable s)).spectral S).P {(K : ℝ)} R = R := by
  intro R
  let N := (relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus s)
    (responseCalibration_outsideAnnulus_measurable s)).spectral S
  let hf := outsideMarkedProbe_amplitude c hs hr hB mark (a 0)
  let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf (-b))
  have hsupp := relativeEntry_countProbe_band_support (outsideMarkedProbe_supported (s := s) (r := r)
    (B := B) c mark a) (-b)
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

/-- The sharp count of any annular band disjoint from the marked outside
annulus stays fixed. -/
theorem responseCalibration_outsideMarkedRow_spectator_count {A : Set Space3} (hA : MeasurableSet A)
    (hd : Disjoint (responseCalibrationOutsideAnnulus s) A) (K : ℕ)
    (hv : ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)} v = v) :
    let R := responseCalibrationOutsideMarkedRow S n c hs hr hB mark v a b
    ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)} R = R := by
  intro R
  let P := ((relativeEntry_countBandNumber A hA).spectral S).P {(K : ℝ)}
  let hf := outsideMarkedProbe_amplitude c hs hr hB mark (a 0)
  let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf (-b))
  have hs₀ := relativeEntry_countProbe_band_support (outsideMarkedProbe_supported (s := s) (r := r)
    (B := B) c mark a) (-b)
  have hsupp : ∀ᵐ z ∂dm 1, z.1 0 ∈ A →
      relativeEntry_countProbe (responseCalibrationOutsideMarkedProbe c s r B mark (a 0)) (-b) z = 0 :=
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
