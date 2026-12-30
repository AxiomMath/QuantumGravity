import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFixedShiftSupport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFixedShiftSum
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularFixedPrice

/-! Sharp occupation support of the original seven-slot position row. -/

noncomputable section
set_option quotPrecheck false
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry

/-- Sharp original annular occupation. -/
def responseCalibrationSharp {H : Hilbert} (S : Sectors H) {j : ℕ}
    (n : Index j → ℕ) (v : H.E) : Prop :=
  ∀ a, ((relativeEntry_countBandNumber (annulus a) (annulus_measurable a)).spectral S).P
    {(n a : ℝ)} v = v

/-- The common removed exterior slot does not change the shift of the
original endpoints. The ordered middle slots give the two multiplicities. -/
def responseCalibrationInstalledShift {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
    (nx ny : Index j → ℕ) : Prop :=
  responseCalibrationFixedShift
    (responseCalibrationActiveMultiplicity (fun i =>
      responseCalibrationMiddleIndex B (responseCalibrationInstalledSlots ε (.inr i))))
    (responseCalibrationActiveMultiplicity (fun i =>
      responseCalibrationMiddleIndex B (responseCalibrationInstalledSlots ε (.inl i)))) nx ny

private theorem installedPositionRow_zeroExterior {j : ℕ} (c : Constants)
    (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) (nx ny : Index j → ℕ) (x y : H.E)
    (hx : responseCalibrationSharp S nx x) (hy : responseCalibrationSharp S ny y)
    (hZero : nx B.1 = 0 ∨ ny B.1 = 0) :
    responseCalibrationPositionRow (m := m) S c r D (responseCalibrationInstalledSlots ε)
      (installedPolarizedKernel c B L r ε) place x y = 0 := by
  obtain ⟨C, _, hC⟩ := installedPositionRow_fixed_annular_le c B L r ε S m hL hr
  have h := hC D place (nx B.1) (ny B.1) x y (hx B.1) (hy B.1)
  apply norm_le_zero_iff.mp
  rcases hZero with hZero | hZero
  · simpa [installedPositionAnnularMass, hZero] using h
  · simpa [installedPositionAnnularMass, hZero] using h

/-- The original installed row vanishes off its fixed count shift.
The argument works with every signed energy mark and the common full
endpoint energy compression. -/
theorem installedPositionRow_offCountShift {j : ℕ} (c : Constants)
    (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) (nx ny : Index j → ℕ) (x y : H.E)
    (hx : responseCalibrationSharp S nx x) (hy : responseCalibrationSharp S ny y)
    (hShift : ¬ responseCalibrationInstalledShift B ε nx ny) :
    responseCalibrationPositionRow (m := m) S c r D (responseCalibrationInstalledSlots ε)
      (installedPolarizedKernel c B L r ε) place x y = 0 := by
  by_cases hnx : nx B.1 = 0
  · exact installedPositionRow_zeroExterior c B L r D ε S m hL hr place nx ny x y hx hy (Or.inl hnx)
  by_cases hny : ny B.1 = 0
  · exact installedPositionRow_zeroExterior c B L r D ε S m hL hr place nx ny x y hx hy (Or.inr hny)
  let P := responseCalibrationRowCut S c r D
  let ω := responseCalibrationInstalledSlots ε
  let mark := responseCalibrationPositionMark ω place
  let k := Fintype.card (TrialPositiveSlots ε) + 1
  let l := Fintype.card (TrialNegativeSlots ε) + 1
  change ¬ ∀ a, nx a + responseCalibrationActiveMultiplicity
    (fun (i : Fin l) => responseCalibrationMiddleIndex B (ω (.inl i))) a =
    ny a + responseCalibrationActiveMultiplicity
      (fun (i : Fin k) => responseCalibrationMiddleIndex B (ω (.inr i))) a at hShift
  push Not at hShift
  obtain ⟨a, ha⟩ := hShift
  rw [(installedPositionRow_eq_outsideForm c B L r D ε S m hL hr place x y).2]
  apply Finset.sum_eq_zero
  intro d _
  have hAt (b : Space3) :
      installedPositionOutsideForm c B L r D ε S m hr.le place x y d b = 0 := by
    let u := installedPositionOutside c B r S m k hr.le (mark (.inl 1)) (P x) d b
    let v := installedPositionOutside c B r S m l hr.le (mark (.inl 0)) (P y) d b
    have hx' : nx B.1 - 1 + 1 = nx B.1 := by omega
    have hy' : ny B.1 - 1 + 1 = ny B.1 := by omega
    have hx'' : ((relativeEntry_countBandNumber (annulus B.1) (annulus_measurable B.1)).spectral S).P
        {((nx B.1 - 1 + 1 : ℕ) : ℝ)} x = x := hx' ▸ hx B.1
    have hy'' : ((relativeEntry_countBandNumber (annulus B.1) (annulus_measurable B.1)).spectral S).P
        {((ny B.1 - 1 + 1 : ℕ) : ℝ)} y = y := hy' ▸ hy B.1
    have hxu := installedPositionOutside_sharpCounts c B r D hr.le S m k
      (mark (.inl 1)) x d b (nx B.1 - 1) hx''
    have hyv := installedPositionOutside_sharpCounts c B r D hr.le S m l
      (mark (.inl 0)) y d b (ny B.1 - 1) hy''
    change installedPositionMiddleForm c B L r ε S m
      (fun i => mark (.inr i)) b u v = 0
    by_cases he : a = B.1
    · subst a
      refine installedPositionMiddle_offCountShift B ε c L r S m _ b B.1
        (nx B.1 - 1) (ny B.1 - 1) u v hxu.2.1 hyv.2.1 ?_
      dsimp only [ω, k, l] at ha
      omega
    · have hD := annulus_pairwise_disjoint j (Ne.symm he)
      exact installedPositionMiddle_offCountShift B ε c L r S m _ b a
        (nx a) (ny a) u v (hxu.2.2 (annulus_measurable a) hD (nx a) (hx a))
        (hyv.2.2 (annulus_measurable a) hD (ny a) (hy a)) ha
  simp [hAt]

end QG.Scalar.Scattering.ParticleCalibration
