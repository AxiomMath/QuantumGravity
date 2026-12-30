import QG.Scalar.Geometry.Normalization.PriorRecipe
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
import QG.Scalar.Scattering.Collision.Generators.FullCollisionLowerRows

/-! Install the signed collision comparison together with both ordered
calibrations on the common Borel registration. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Scalar.Geometry QG.Scalar.Scattering

section SignedPair

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (R : PriorRecipe c) (p : CutPlan R.factors.finalLaws P m)
    (q : CutPlan R.factors.stopLaws P k) (seedFinal seedStopped : OperatingData completedHilbert)
    {A : CollisionData}
    {pf : Packets (finalCut R.factors p seedFinal)}
    {ps : Packets (stoppedCut R.factors q seedStopped)}
    (hf : FullCollisionCoreBounds pf A) (hs : FullCollisionCoreBounds ps A)

/-- The same adjusted collision data supply both signed comparison laws.
The ordered calibration lists and the request families can differ. -/
def signedOperatingPair (available : CalibrationFit → Request completedHilbert → Bool)
    (tests : ∀ side, R.tests side) : OperatingData completedHilbert × OperatingData completedHilbert :=
  (R.operating .final hf.fullSignedComparisonData (fun _ _ => rfl) (fun _ _ _ => rfl)
    (available .final) (tests .final),
   R.operating .stopped hs.fullSignedComparisonData (fun _ _ => rfl) (fun _ _ _ => rfl)
    (available .stopped) (tests .stopped))

set_option maxHeartbeats 600000 in
/-- Both resulting collision generators act on the same packet columns
and conserving measures from which the generators were constructed. -/
theorem registeredSignedOperatingPair (available : CalibrationFit → Request completedHilbert → Bool)
    (tests : ∀ side, R.tests side) :
    let laws := signedOperatingPair R p q seedFinal seedStopped hf hs available tests
    let x := finalCut R.factors p laws.1
    let y := stoppedCut R.factors q laws.2
    let pFinal : Packets x := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
    let pStopped : Packets y := ⟨ps.inject, ps.same, ps.others, ps.measure, ps.coarea⟩
    RegisteredPair R.factors p q laws.1 laws.2 ∧
      GeneratorLaw pFinal A true ∧ GeneratorLaw pStopped A true ∧
      x.Q.readings = R.readings .final ∧ y.Q.readings = R.readings .stopped := by
  intro laws x y pFinal pStopped
  refine ⟨registerPair R.factors p q laws.1 laws.2, ?_, ?_, ?_, ?_⟩
  · exact hf.fullSignedRealization_generator
  · exact hs.fullSignedRealization_generator
  · exact R.operating_readings .final hf.fullSignedComparisonData (fun _ _ => rfl) (fun _ _ _ => rfl)
      (available .final) (tests .final)
  · exact R.operating_readings .stopped hs.fullSignedComparisonData (fun _ _ => rfl) (fun _ _ _ => rfl)
      (available .stopped) (tests .stopped)

/-- Each registered cut retains its signed comparison, its own installed rows,
field identification, and supplied deterministic request rule. -/
theorem signedOperatingPair_retains_prescriptions
    (available : CalibrationFit → Request completedHilbert → Bool)
    (tests : ∀ side, R.tests side) :
    let laws := signedOperatingPair R p q seedFinal seedStopped hf hs available tests
    let x := finalCut R.factors p laws.1
    let y := stoppedCut R.factors q laws.2
    x.θ.comparison = hf.fullSignedComparisonData ∧ y.θ.comparison = hs.fullSignedComparisonData ∧
      x.θ.calibrate = R.installedRows .final ∧ y.θ.calibrate = R.installedRows .stopped ∧
      x.θ.identify = R.identification .final ∧ y.θ.identify = R.identification .stopped ∧
      x.θ.available = available .final ∧ y.θ.available = available .stopped ∧
      (∀ r, x.Q.operation r = if available .final r then some r.proposed else none) ∧
      (∀ r, y.Q.operation r = if available .stopped r then some r.proposed else none) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end SignedPair

set_option maxHeartbeats 800000 in
/-- Choose one solved charge and one family of radii. Every later adjustment
has its ordered charge equation and separated windows, and supplies the full
signed operating data, ordinary lower rows and the original reserves on
both registered cuts of any qualifying prior recipe. -/
theorem exists_registeredSignedOperatingPair_with_lowerRows (c : Constants) (T L : ℝ) (hT : T ∈ Set.Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hBudget : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A₀ : CollisionData,
      A₀.χ = QG.Scalar.Scattering.step ∧ A₀.μ = μ ∧ A₀.contact = contact ∧ A₀.fixedPoint = g ∧
      A₀.bump = ⇑QG.Scalar.Scattering.bump ∧ A₀.adjust = 0 ∧ A₀.ratio = QG.Scalar.Scattering.ratio ∧
      (∀ n, A₀.R n < budget n) ∧ max (A₀.R 5) A₀.Rs < L ∧
      (∀ M > (0 : ℝ), c.vertex * M ≤ max (A₀.R 5) A₀.Rs → c.G * M ^ 2 / c.hbar < T) ∧
      ∀ δ : QG.Scalar.Scattering.Adjustment,
        let A := adjusted A₀ δ
        QG.Canonical.WindowSeparation A c ∧ OrderedChargeEquation c A ∧
        ∀ {P : WeightedAxes} {m k : ℕ → ℕ} (R : PriorRecipe c)
          (p : CutPlan R.factors.finalLaws P m) (q : CutPlan R.factors.stopLaws P k)
          (seedFinal seedStopped : OperatingData completedHilbert)
          (pf : Packets (finalCut R.factors p seedFinal)) (ps : Packets (stoppedCut R.factors q seedStopped)),
          Ceilings pf A ∧ Ceilings ps A ∧ OrdinaryBandReserve pf A ∧ OrdinaryBandReserve ps A ∧
          ∃ (hf : FullCollisionCoreBounds pf A) (hs : FullCollisionCoreBounds ps A),
            ∀ (available : CalibrationFit → Request completedHilbert → Bool) (tests : ∀ side, R.tests side),
              let laws := signedOperatingPair R p q seedFinal seedStopped hf hs available tests
              let x := finalCut R.factors p laws.1
              let y := stoppedCut R.factors q laws.2
              let pFinal : Packets x := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
              let pStopped : Packets y := ⟨ps.inject, ps.same, ps.others, ps.measure, ps.coarea⟩
              RegisteredPair R.factors p q laws.1 laws.2 ∧
                GeneratorLaw pFinal A true ∧ GeneratorLaw pStopped A true ∧
                x.θ.comparison = hf.fullSignedComparisonData ∧ y.θ.comparison = hs.fullSignedComparisonData ∧
                x.θ.calibrate = R.installedRows .final ∧ y.θ.calibrate = R.installedRows .stopped ∧
                x.Q.readings = R.readings .final ∧ y.Q.readings = R.readings .stopped ∧
                x.θ.available = available .final ∧ y.θ.available = available .stopped ∧
                FullCollisionCoreBounds pFinal A ∧ FullCollisionCoreBounds pStopped A ∧
                LowerOrdinaryRows pFinal A ∧ LowerOrdinaryRows pStopped A ∧
                OrdinaryBandReserve pFinal A ∧ OrdinaryBandReserve pStopped A := by
  obtain ⟨A₀, hχ, hμ', hContact, hg', hBump, hZero, hRatio, hRadii, hSize, hMass, hAdjust⟩ :=
    exists_fullCollisionData_with_lowerOrdinaryRows c T L hT hL budget hBudget μ contact g hμ hg
  refine ⟨A₀, hχ, hμ', hContact, hg', hBump, hZero, hRatio, hRadii, hSize, hMass, ?_⟩
  intro δ
  obtain ⟨hWindows, hCharge, hBounds⟩ := hAdjust δ
  refine ⟨hWindows, hCharge, ?_⟩
  intro P m k R p q seedFinal seedStopped pf ps
  obtain ⟨hCeilF, hf, hOrdF, hRowsF⟩ := hBounds pf
  obtain ⟨hCeilS, hs, hOrdS, hRowsS⟩ := hBounds ps
  refine ⟨hCeilF, hCeilS, hOrdF, hOrdS, hf, hs, ?_⟩
  intro available tests
  obtain ⟨hReg, hGenF, hGenS, hReadF, hReadS⟩ :=
    registeredSignedOperatingPair R p q seedFinal seedStopped hf hs available tests
  obtain ⟨hCompF, hCompS, hCalF, hCalS, _, _, hAvailF, hAvailS, _, _⟩ :=
    signedOperatingPair_retains_prescriptions R p q seedFinal seedStopped hf hs available tests
  exact ⟨hReg, hGenF, hGenS, hCompF, hCompS, hCalF, hCalS, hReadF, hReadS, hAvailF, hAvailS,
    ⟨hf.ratio_eq,hf.mark_radius,hf.integrable_ordinary,hf.ordinary_bound⟩,
    ⟨hs.ratio_eq,hs.mark_radius,hs.integrable_ordinary,hs.ordinary_bound⟩,
    hRowsF, hRowsS, hOrdF, hOrdS⟩

set_option maxHeartbeats 800000 in
/-- Choose one solved charge and one family of radii. Every later adjustment
has its ordered charge equation and separated windows, and supplies the full
signed operating data on both registered cuts of any qualifying prior recipe. -/
theorem exists_registeredSignedOperatingPair (c : Constants) (T L : ℝ) (hT : T ∈ Set.Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hBudget : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A₀ : CollisionData,
      A₀.χ = QG.Scalar.Scattering.step ∧ A₀.μ = μ ∧ A₀.contact = contact ∧ A₀.fixedPoint = g ∧
      A₀.bump = ⇑QG.Scalar.Scattering.bump ∧ A₀.adjust = 0 ∧ A₀.ratio = QG.Scalar.Scattering.ratio ∧
      (∀ n, A₀.R n < budget n) ∧ max (A₀.R 5) A₀.Rs < L ∧
      (∀ M > (0 : ℝ), c.vertex * M ≤ max (A₀.R 5) A₀.Rs → c.G * M ^ 2 / c.hbar < T) ∧
      ∀ δ : QG.Scalar.Scattering.Adjustment,
        let A := adjusted A₀ δ
        QG.Canonical.WindowSeparation A c ∧ OrderedChargeEquation c A ∧
        ∀ {P : WeightedAxes} {m k : ℕ → ℕ} (R : PriorRecipe c)
          (p : CutPlan R.factors.finalLaws P m) (q : CutPlan R.factors.stopLaws P k)
          (seedFinal seedStopped : OperatingData completedHilbert)
          (pf : Packets (finalCut R.factors p seedFinal)) (ps : Packets (stoppedCut R.factors q seedStopped)),
          Ceilings pf A ∧ Ceilings ps A ∧ OrdinaryBandReserve pf A ∧ OrdinaryBandReserve ps A ∧
          ∃ (hf : FullCollisionCoreBounds pf A) (hs : FullCollisionCoreBounds ps A),
            ∀ (available : CalibrationFit → Request completedHilbert → Bool) (tests : ∀ side, R.tests side),
              let laws := signedOperatingPair R p q seedFinal seedStopped hf hs available tests
              let x := finalCut R.factors p laws.1
              let y := stoppedCut R.factors q laws.2
              let pFinal : Packets x := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
              let pStopped : Packets y := ⟨ps.inject, ps.same, ps.others, ps.measure, ps.coarea⟩
              RegisteredPair R.factors p q laws.1 laws.2 ∧
                GeneratorLaw pFinal A true ∧ GeneratorLaw pStopped A true ∧
                x.θ.comparison = hf.fullSignedComparisonData ∧ y.θ.comparison = hs.fullSignedComparisonData ∧
                x.θ.calibrate = R.installedRows .final ∧ y.θ.calibrate = R.installedRows .stopped ∧
                x.Q.readings = R.readings .final ∧ y.Q.readings = R.readings .stopped ∧
                x.θ.available = available .final ∧ y.θ.available = available .stopped := by
  obtain ⟨A₀, hχ, hμ', hContact, hg', hBump, hZero, hRatio, hRadii, hSize, hMass, hAdjust⟩ :=
    exists_registeredSignedOperatingPair_with_lowerRows c T L hT hL budget hBudget μ contact g hμ hg
  refine ⟨A₀, hχ, hμ', hContact, hg', hBump, hZero, hRatio, hRadii, hSize, hMass, ?_⟩
  intro δ
  obtain ⟨hWindows, hCharge, hBounds⟩ := hAdjust δ
  refine ⟨hWindows, hCharge, ?_⟩
  intro P m k R p q seedFinal seedStopped pf ps
  obtain ⟨hCeilF, hCeilS, hOrdF, hOrdS, hf, hs, hLaws⟩ := hBounds R p q seedFinal seedStopped pf ps
  refine ⟨hCeilF, hCeilS, hOrdF, hOrdS, hf, hs, ?_⟩
  intro available tests
  obtain ⟨hReg, hGenF, hGenS, hCompF, hCompS, hCalF, hCalS, hReadF, hReadS, hAvailF, hAvailS, _⟩ :=
    hLaws available tests
  exact ⟨hReg, hGenF, hGenS, hCompF, hCompS, hCalF, hCalS, hReadF, hReadS, hAvailF, hAvailS⟩

end QG.Scalar.Integration
