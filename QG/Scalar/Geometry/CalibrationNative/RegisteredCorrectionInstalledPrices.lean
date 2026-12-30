import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionPaidWick
import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionWhitePrice
import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionCollarGerms

/-! Assemble the actual white contraction and the fitted correction on the paid schedule. -/

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
open private registeredCorrectionCollar_price from QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionSymbolPrices
open private physicalTraceBandScreen physicalTraceWhiteEntry from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow tubeRatio_subpower_sum from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance installedPriceScreenMapAddGroup : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance installedPriceScreenMapNormedSpace : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance installedPriceEnergyDualAddGroup {b : ℝ} : NormedAddCommGroup (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance
local instance installedPriceEnergyDualNormedSpace {b : ℝ} : NormedSpace ℝ (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance

private theorem physicalTraceStagePaidBudget_subpower {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F) :
    subpower atTop r (fun j => physicalTraceStagePaidBudget (nativeRadialScalarStage (V.stage j))
      (B.price j)) 0 := by
  have hJets : subpower atTop r (fun j => ∑ m ∈ Finset.range 5, |B.price j m|) 0 := by
    apply tubeRatio_subpower_sum
    intro m _ ε hε
    simpa only [abs_abs] using B.slow m ε hε
  have hMap := nativeCollar_sqrt_subpower (tubeRatio_subpower_mul (tubeRatio_subpower_const units.hbar)
    (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (s.slow s.band (by simp)).2.1))
  exact tubeRatio_subpower_add
    (tubeRatio_subpower_add (tubeRatio_subpower_add (tubeRatio_subpower_const 2) hMap)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _) B.profileSlow)) hJets

private theorem physicalTrace_nativeStage_finrank {s : Schedule} {j : ℕ} (S : Stage s j) :
    Module.finrank ℝ (NativeCollarEnergySpace S) = 2 * S.modes.d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (NativeCollarEnergySpace S), Complex.finrank_real_complex]
  simp [NativeCollarEnergySpace, nativeCollarEnergyCoordinates_rank]

private theorem physicalTrace_registered_count_subpower {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F) :
    let S j := nativeRadialScalarStage (V.stage j)
    let ι j := Fin (Module.finrank ℝ (NativeCollarEnergySpace (S j)))
    let I j := ((Fin (S j).count × Bool) × (Fin (S j).count × Bool)) × PhysicalTraceIndex (ι j)
    subpower atTop r (fun j => (Fintype.card (I j) : ℝ)) 0 := by
  intro S ι I
  let N j := ((V.stage j).count : ℝ)
  let d j := (2 : ℝ) * ((V.stage j).modes.d : ℝ)
  have hN : subpower atTop r N 0 := tubeRatio_subpower_of_paid_le B.profileSlow
    (.of_forall fun j => ⟨Nat.cast_nonneg _, (registeredTraceProbePrice_bound (V.stage j)).1⟩)
  have hd : subpower atTop r d 0 := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) V.rank
  have hCount (j : ℕ) : (Fintype.card (I j) : ℝ) =
      (N j * 2) * (N j * 2) * (d j * d j + (4 * (d j * 2) + 4 * 4)) := by
    simp only [I, PhysicalTraceIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool, ι, physicalTrace_nativeStage_finrank]
    have hm : (S j).modes = (V.stage j).modes := (V.modes j).symm
    rw [hm]
    change _ = ((V.stage j).count : ℝ) * _ * _ * _
    push_cast
    have hSCount : (S j).count = (V.stage j).count := rfl
    rw [hSCount]
    dsimp only [N, d]
    ring
  simp_rw [hCount]
  have hTwo := tubeRatio_subpower_const 2
  have hFour := tubeRatio_subpower_const 4
  have hN₂ := tubeRatio_subpower_mul hN hTwo
  exact tubeRatio_subpower_mul (tubeRatio_subpower_mul hN₂ hN₂)
    (tubeRatio_subpower_add (tubeRatio_subpower_mul hd hd)
      (tubeRatio_subpower_add (tubeRatio_subpower_mul hFour (tubeRatio_subpower_mul hd hTwo))
        (tubeRatio_subpower_mul hFour hFour)))

/-- On the ball in the signed native energy norm, the exact translated
and free contractions share one schedule-wide subpower bound. The
pointwise identification is with the original white series. -/
theorem physicalTrace_registered_white_ball {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    (hOrder : 4 ≤ order) (c : Constants) (A : ℕ → Shear c) (white : ℕ → WhiteBasis)
    (L strength t : ℕ → ℝ) {ell : ℝ} (hEll : 0 ≤ ell)
    (hL : ∀ j, 1 ≤ L j ∧ L j ≤ ell * r j)
    (hStrength : subpower atTop r (fun j => strength j / L j) 0)
    (ht : subpower atTop r t 0) (hBand : ∀ j, 2 ≤ s.band j) :
    let S j := nativeRadialScalarStage (V.stage j)
    let E j := SignedFreeNativeEnergy (s.band j)
    let literal (j : ℕ) (w : screenSpace) := ∫ y : Space3,
      (regularEnergyProbePower (S j).probe (DS.translate y (frameRep w))) ^ 2 *
        regularEnergyLocalQuotient (S j).probe (S j).cutoff (F j) (regularEnergyNativeFree (S j))
          ((S j).project (DS.translate y (frameRep w)))
    ∃ (U : ∀ j, E j →L[ℝ] screenSpace →L[ℝ] screenSpace) (H : ∀ j, E j → ℝ) (W : ℕ → ℝ),
      (∀ j, ContDiff ℝ 2 (H j)) ∧ subpower atTop r W 0 ∧
      (∀ j (z : E j), ‖z‖ ≤ 2 → ‖H j z‖ ≤ W j ∧ ‖fderiv ℝ (H j) z‖ ≤ W j) ∧
      (∀ j (x : SignedFreeNativeBand (s.band j)),
        U j ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict x) =
          t j • physicalWickShear (signedFreeNativeWickForm (A j)
            (zero_lt_one.trans_le (hL j).1) (strength j) (frameRep x))) ∧
      (∀ (hGate : s.χ = dyadicGate s.floor),
        let correction j := physicalTraceNativeCorrection ((s.slow s.band (by simp)).2.2 j).le
          (fun e => s.χ j (r j * e))
          (physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)) (H j)
        (∀ j, ContDiff ℝ 2 (correction j)) ∧ (∀ j z, 2 < ‖z‖ → correction j z = 0) ∧
          ∃ C₀ C₁ : ℕ → ℝ, subpower atTop r C₀ 0 ∧ subpower atTop r C₁ 0 ∧
            (∀ j z, |correction j z| ≤ C₀ j) ∧ (∀ j z, ‖fderiv ℝ (correction j) z‖ ≤ C₁ j)) ∧
      ∀ j (x : SignedFreeNativeBand (s.band j)),
        (∀ y ∈ closedBall (0 : Space3) (s.band j),
          B.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (V.stage j) (DS.translate y (frameRep x)))]
            nativeCollarLiteralQuotient (V.stage j) (F j)) →
        (∀ y ∉ closedBall (0 : Space3) (s.band j),
          probePower (V.stage j).probe ((V.stage j).project (DS.translate y (frameRep x))) ≤ (V.stage j).edge / 2) →
        let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
        let w := physicalTraceBandScreen x
        let entry (a : ℕ × Bool) := physicalTraceWhiteEntry (literal j) w (U j z)
          (normalTraceWhiteBasis (white j) a)
        HasSum (fun i => (entry (i, false) + entry (i, true)) +
          normalTracePairDiagonal (U j z) (nativeWeight_measurable (S j)) (Real.sqrt_nonneg _)
            (nativeWeight_bound (S j)) (white j) i) (H j z) := by
  intro S E literal
  let ι j := Fin (Module.finrank ℝ (NativeCollarEnergySpace (S j)))
  let I j := ((Fin (S j).count × Bool) × (Fin (S j).count × Bool)) × PhysicalTraceIndex (ι j)
  let basis (j : ℕ) : OrthonormalBasis (ι j) ℝ (NativeCollarEnergySpace (S j)) :=
    stdOrthonormalBasis ℝ (NativeCollarEnergySpace (S j))
  obtain ⟨C, hC, hWick⟩ := physicalTrace_paid_nativeStage_wick c
  let Q j := signedFreeNativeTracePrice C (s.band j) (L j) (strength j) (t j)
  let shearPrice j := 2 * Real.sqrt (Q j)
  let M j := physicalTraceStagePaidBudget (S j) (B.price j)
  let P j := physicalTracePaidCap (M j)
  have hQ₀ (j : ℕ) : 0 ≤ Q j := by
    dsimp only [Q, signedFreeNativeTracePrice]
    positivity
  have hP₀ (j : ℕ) : 0 ≤ P j := by dsimp only [P, physicalTracePaidCap]; positivity
  have hQ := signedFreeNativeTracePrice_registered_subpower s hEll L strength t hL hStrength ht
    (C := C)
  have hShear := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (nativeCollar_sqrt_subpower hQ)
  have hM := physicalTraceStagePaidBudget_subpower V B
  have hP : subpower atTop r P 0 := tubeRatio_subpower_mul
    (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 3) hM) 4)
    (tubeRatio_subpower_pow hM 2)
  have hCount := physicalTrace_registered_count_subpower V B
  have hStage (j : ℕ) := hWick (V.stage j) (hBand j) (A j) (white j) (hL j).1
    (strength j) (t j) (F j) (registeredCorrectionCollar V B j)
    ((registeredCorrectionCollar_price V B j).1.of_le (by exact_mod_cast hOrder))
    (B.price j) (fun m hm => (registeredCorrectionCollar_price V B j).2 m (hm.trans hOrder))
    (registeredCorrectionCollar_inactive V B j) (basis j)
  choose U D G hU hT hG hPaid hTrace hFree hRead hEq using hStage
  let T (j : ℕ) (z : E j) := (1 / 2 : ℝ) * ∑ i, ∑ k, (D j i k).integral (U j) z
  have hPieces (j : ℕ) (i : I j) (z : E j) (hz : ‖z‖ ≤ 2) :
      ‖(D j i.1 i.2).left‖ ≤ P j ∧ ‖(D j i.1 i.2).right‖ ≤ P j ∧
      (D j i.1 i.2).firstPrice ≤ P j ∧ (D j i.1 i.2).secondPrice ≤ P j ∧
      ‖(D j i.1 i.2).coefficient z‖ ≤ P j ∧ ‖fderiv ℝ (D j i.1 i.2).coefficient z‖ ≤ P j := by
    obtain ⟨hLeft, hRight, hFirst, hSecond, hC⟩ := hPaid j i.1 i.2
    exact ⟨hLeft, hRight, hFirst, hSecond, hC z hz⟩
  have hTPrices (j : ℕ) (z : E j) :
      ‖T j z‖ ≤ (1 / 2 : ℝ) * ∑ i : I j, (D j i.1 i.2).valuePrice (U j) z ∧
      ‖fderiv ℝ (T j) z‖ ≤ (1 / 2 : ℝ) * ∑ i : I j, (D j i.1 i.2).slopePrice (U j) z := by
    simpa only [I, T, Fintype.sum_prod_type] using And.intro (hTrace j z).1 (hTrace j z).2.1
  obtain ⟨W, hW, hWBall⟩ := physicalTrace_registered_white_ball_of_paid_summands s I
    (fun j i => D j i.1 i.2) U T G hT hG P shearPrice Q hP₀ (fun _ => by dsimp [shearPrice]; positivity)
    hQ₀ hP hShear hQ hCount hU hPieces hTPrices
    (fun j z => ⟨(hFree j z).1, (hFree j z).2.1⟩)
  have hH (j : ℕ) : ContDiff ℝ 2 (T j + G j) := (hT j).add (hG j)
  refine ⟨U, (fun j => T j + G j), W, hH, hW, hWBall, hRead, ?_, ?_⟩
  · intro hGate
    exact physicalTrace_registeredCorrection_symbol_prices V B (by omega) hGate _ hH W hW hWBall
  intro j x hIn hExt
  refine hEq j x (fun y hy => registeredCorrectionCollar_germ V B j _ (hIn y hy)) (fun y hy => ?_)
  change probePower (V.stage j).probe ((S j).project _) ≤ (V.stage j).edge / 2
  rw [nativeRadialScalarStage_project, ← V.project]
  exact hExt y hy

end QG.Scalar.Geometry
