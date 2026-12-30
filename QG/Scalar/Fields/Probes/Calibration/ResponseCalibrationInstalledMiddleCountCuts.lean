import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularCountTransport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMeasuredTail

/-! Sharp counts after the installed outside removal, including overlapping slots. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- Each middle annulus has its prescribed post-removal count. The exterior
annulus loses one quantum when it occurs among the middle slots. -/
theorem installedPositionOutside_middleCountCuts {j : ℕ} (c : Constants) (B : Assignment j)
    (r D : ℝ) (hr : 0 ≤ r) {H : Hilbert} (S : Sectors H) (m k : ℕ) (mark : Option Bool)
    (x : H.E) (d : Spins 1) (b : Space3) (N : ℕ) :
    let J := ResponseCalibrationFiveAnnuli (radius B.2.1) (radius ∘ B.2.2)
    let A (a : J) := responseCalibrationBand a.val
    let hA (a : J) : MeasurableSet (A a) := measurableSet_Ico.preimage measurable_norm
    ∀ (n : J → ℕ),
    ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {((N+1 : ℕ) : ℝ)} x = x →
    (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P
      {((n a + if a.val = radius B.1 then 1 else 0 : ℕ) : ℝ)} x = x) →
    let y := installedPositionOutside c B r S m k hr mark (responseCalibrationRowCut S c r D x) d b
    countNumberSector S (m+k) y = y ∧
      ∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(n a : ℝ)} y = y := by
  intro J A hA n hx hn y
  have hOutside := installedPositionOutside_sharpCounts c B r D hr S m k mark x d b N hx
  refine ⟨by simpa only [Nat.add_comm] using hOutside.1, ?_⟩
  intro a
  by_cases h : a.val = radius B.1
  · have hEq : A a = responseCalibrationOutsideAnnulus (radius B.1) :=
      congrArg responseCalibrationBand h
    have ha := hn a
    simp only [ite_eq_left h] at ha
    have hCount := (installedPositionOutside_sharpCounts c B r D hr S m k mark x d b (n a)
      (by simpa only [hEq] using ha)).2.1
    simpa only [hEq] using hCount
  · have hDisjoint : Disjoint (responseCalibrationOutsideAnnulus (radius B.1)) (A a) := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
      have hIndex : ∃ u : Index j,
          responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) i = radius u := by
        fin_cases i
        · exact ⟨B.2.1, rfl⟩
        · exact ⟨B.2.1, rfl⟩
        · exact ⟨B.2.2 0, rfl⟩
        · exact ⟨B.2.2 1, rfl⟩
        · exact ⟨B.2.2 2, rfl⟩
      obtain ⟨u, hu⟩ := hIndex
      have hNe : B.1 ≠ u := fun he => h (hi.symm.trans (hu.trans (congrArg radius he.symm)))
      change Disjoint (annulus B.1) (responseCalibrationBand a.val)
      rw [← hi, hu]
      exact annulus_pairwise_disjoint j hNe
    exact hOutside.2.2 (hA a) hDisjoint (n a) (by simpa only [ite_eq_right h, add_zero] using hn a)

/-- The installed row consumes a uniform middle price on sharp counts.
The original marked outside factors supply both integrated endpoint masses. -/
theorem installedPositionRow_annular_le_of_middleCountCuts {j : ℕ}
    (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (hL : 0 < L) (hr : 0 < r)
    (place : Option ResponseCalibrationSevenSlots) (Nx Ny : ℕ) (x y : H.E)
    (hx : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {((Nx+1 : ℕ) : ℝ)} x = x)
    (hy : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
      (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {((Ny+1 : ℕ) : ℝ)} y = y)
    {C : ℝ} (hC : 0 ≤ C) :
    let J := ResponseCalibrationFiveAnnuli (radius B.2.1) (radius ∘ B.2.2)
    let A (a : J) := responseCalibrationBand a.val
    let hA (a : J) : MeasurableSet (A a) := measurableSet_Ico.preimage measurable_norm
    let ni := Fintype.card (TrialPositiveSlots ε) + 1
    let no := Fintype.card (TrialNegativeSlots ε) + 1
    let ω := responseCalibrationInstalledSlots ε
    let mark := responseCalibrationPositionMark ω place
    ∀ (nx ny : J → ℕ),
    (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P
      {((nx a + if a.val = radius B.1 then 1 else 0 : ℕ) : ℝ)} x = x) →
    (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P
      {((ny a + if a.val = radius B.1 then 1 else 0 : ℕ) : ℝ)} y = y) →
    (∀ (b : Space3) (u v : H.E),
      countNumberSector S (m+ni) u = u → countNumberSector S (m+no) v = v →
      (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(nx a : ℝ)} u = u) →
      (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(ny a : ℝ)} v = v) →
      ‖installedPositionMiddleForm c B L r ε S m (fun i => mark (.inr i)) b u v‖ ≤
        C * (‖u‖ * ‖v‖)) →
    ‖responseCalibrationPositionRow (m := m) S c r D ω
      (installedPolarizedKernel c B L r ε) place x y‖ ≤
      (responseCalibrationMarkCost c (radius B.1) (mark (.inl 1)) *
        responseCalibrationMarkCost c (radius B.1) (mark (.inl 0))) *
      (C * Real.sqrt (installedPositionAnnularMass c B r D S m ni (Nx+1) x) *
        Real.sqrt (installedPositionAnnularMass c B r D S m no (Ny+1) y)) := by
  intro J A hA ni no ω mark nx ny hnx hny hMiddle
  refine installedPositionRow_annular_le c B L r D ε S m hL hr place (Nx+1) (Ny+1) x y hx hy hC ?_
  intro P marks d
  apply ae_of_all
  intro b
  obtain ⟨hux, huc⟩ := installedPositionOutside_middleCountCuts c B r D hr.le S m ni
    (mark (.inl 1)) x d b Nx nx hx hnx
  obtain ⟨hvy, hvc⟩ := installedPositionOutside_middleCountCuts c B r D hr.le S m no
    (mark (.inl 0)) y d b Ny ny hy hny
  exact hMiddle b _ _ hux hvy huc hvc

end QG.Scalar.Scattering.ParticleCalibration
