import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeUniformWick
import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionInstalledPrices

/-! The registered white contraction with its native translation invariance. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Fields QG.Scalar.Geometry
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
open private registeredCorrectionCollar_price from
  QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionSymbolPrices
open private physicalTraceStagePaidBudget_subpower physicalTrace_registered_count_subpower from
  QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionInstalledPrices
open private physicalTraceStagePaidBudget_ge from
  QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionPaidWick
open private physicalTraceBandScreen physicalTraceWhiteEntry from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance {b : ℝ} : NormedAddCommGroup (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance
local instance {b : ℝ} : NormedSpace ℝ (SignedFreeNativeEnergy b →L[ℝ] ℝ) := inferInstance

private theorem summand_paid {s : Schedule} {j : ℕ} (S : Stage s j) (K : ℕ → ℝ)
    {D : PhysicalTraceSummand (volume : Measure Space3) (SignedFreeNativeEnergy (s.band j)) screenSpace}
    (hD : physicalTraceNativeSummandPriced S K 2 (Real.sqrt (units.hbar * (2 * s.band j))) D) :
    let R := physicalTraceStagePaidBudget S K
    let P := R + (12 * (1 + R)) ^ 2 * (9 * R)
    physicalTraceSummandPaid D P ∧
      ∀ z, ‖z‖ ≤ 2 → ‖iteratedFDeriv ℝ 2 D.coefficient z‖ ≤ P := by
  intro R P
  obtain ⟨hR, hShear, hProbe, hScaled, _⟩ := physicalTraceStagePaidBudget_ge S K
  change 2 ≤ R at hR
  have hSum : ∑ m ∈ Finset.range 5, |K m| ≤ R := by
    unfold R physicalTraceStagePaidBudget
    have hNonneg : 0 ≤ (1 + Real.sqrt ((2 * Real.pi) ^ (3 : ℕ))) * registeredTraceProbePrice S :=
      mul_nonneg (by positivity) (registeredTraceProbePrice_nonneg S)
    linarith only [Real.sqrt_nonneg (units.hbar * (2 * s.band j)), hNonneg]
  have hRcap : R ≤ R + (12 * (1 + R)) ^ 2 * (9 * R) := by
    exact le_add_of_nonneg_right (by positivity)
  have hRead := (max_le hShear hProbe).trans hRcap
  obtain ⟨hLeft, hRight, hFirst, hSecond, hCoeff⟩ := hD
  have hBound (z : SignedFreeNativeEnergy (s.band j)) (hz : ‖z‖ ≤ 2) (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n D.coefficient z‖ ≤ P := by
    have hMult : 4 * (1 + registeredTraceProbePrice S) * (1 + ‖z‖) ≤ 12 * (1 + R) := by
      calc
        _ ≤ 4 * (1 + R) * 3 := by
          gcongr
          linarith only [hz]
        _ = _ := by ring
    have hMult₀ : 0 ≤ 4 * (1 + registeredTraceProbePrice S) * (1 + ‖z‖) := by
      have := registeredTraceProbePrice_nonneg S
      positivity
    calc
      _ ≤ _ := hCoeff z n hn
      _ ≤ (12 * (1 + R)) ^ 2 * (R * (1 + (2 : ℝ)) ^ 2) := by
        exact mul_le_mul (pow_le_pow_left₀ hMult₀ hMult _)
          (mul_le_mul_of_nonneg_right hSum (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ R by linarith only [hR]]
  refine ⟨⟨hLeft.trans (hScaled.trans hRcap), hRight.trans (hScaled.trans hRcap),
    hFirst.trans hRead, hSecond.trans hRead, ?_⟩, fun z hz => hBound z hz 2 le_rfl⟩
  intro z hz
  exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hBound z hz 0 (by decide),
    by simpa only [norm_iteratedFDeriv_one] using hBound z hz 1 (by decide)⟩

private theorem summand_second_price {b : ℝ}
    (D : PhysicalTraceSummand (volume : Measure Space3) (SignedFreeNativeEnergy b) screenSpace)
    (U : SignedFreeNativeEnergy b →L[ℝ] screenSpace →L[ℝ] screenSpace)
    {z : SignedFreeNativeEnergy b} (hz : ‖z‖ ≤ 2) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hU : ‖U‖ ≤ S) (hPaid : physicalTraceSummandPaid D P)
    (hSecond : ‖iteratedFDeriv ℝ 2 D.coefficient z‖ ≤ P) :
    D.secondPriceBound U z ≤ 34 * P ^ 5 * (1 + S) ^ 2 := by
  obtain ⟨hLeft, hRight, hFirst, hSecondWhite, hCoefficient⟩ := hPaid
  obtain ⟨hValue, hSlope⟩ := hCoefficient z hz
  let C := (1 + S) ^ 2
  have hUz : ‖U z‖ ≤ 2 * S := (U.le_opNorm z).trans (by
    simpa only [mul_comm S 2] using mul_le_mul hU hz (norm_nonneg _) hS)
  have hCov₀ : (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4 ≤ C := by
    calc
      _ ≤ (2 * (2 * S) + (2 * S) ^ 2) / 4 := by gcongr
      _ ≤ C := by dsimp only [C]; nlinarith only [hS]
  have hCov₁ : (1 + ‖U z‖) * ‖U‖ / 2 ≤ C := by
    calc
      _ ≤ (1 + 2 * S) * S / 2 := by gcongr
      _ ≤ C := by dsimp only [C]; nlinarith only [hS]
  have hCov₂ : ‖U‖ ^ 2 / 2 ≤ C := by
    calc
      _ ≤ S ^ 2 / 2 := by gcongr
      _ ≤ C := by dsimp only [C]; nlinarith only [hS, sq_nonneg S]
  have hFirst₀ := D.firstNonneg
  have hSecond₀ := D.secondNonneg
  dsimp only [PhysicalTraceSummand.secondPriceBound]
  calc
    _ ≤ P * P * (P * P) * (2 * P * C + 4 * 2 * (P * C + P * C) +
        (2 : ℝ) ^ 2 * (P * C + 2 * P * C + P * C)) := by gcongr
    _ = _ := by dsimp only [C]; ring

/-- The registered literal white series retains the orbit invariance of the
same translated and free contractions that supply its first three jet prices. -/
theorem lineInvariant_white_ball {s : Schedule} {J : ℝ}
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
      (∀ j y z, H j (physicalTrace_translateNativeEnergy (s.band j) y z) = H j z) ∧
      (∃ C₂ : ℕ → ℝ, subpower atTop r C₂ 0 ∧
        ∀ j z, ‖z‖ ≤ 2 → ‖iteratedFDeriv ℝ 2 (H j) z‖ ≤ C₂ j) ∧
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
  obtain ⟨C, hC, hWick⟩ := physicalTrace_priced_nativeStage_uniform_wick c
  let Q j := signedFreeNativeTracePrice C (s.band j) (L j) (strength j) (t j)
  let shearPrice j := 2 * Real.sqrt (Q j)
  let M j := physicalTraceStagePaidBudget (S j) (B.price j)
  let P j := M j + (12 * (1 + M j)) ^ 2 * (9 * M j)
  have hM₂ (j : ℕ) : 2 ≤ M j := (physicalTraceStagePaidBudget_ge (S j) (B.price j)).1
  have hQ₀ (j : ℕ) : 0 ≤ Q j := by
    dsimp only [Q, signedFreeNativeTracePrice]
    positivity
  have hP₀ (j : ℕ) : 0 ≤ P j := by
    have h := hM₂ j
    dsimp only [P]
    positivity
  have hQ := signedFreeNativeTracePrice_registered_subpower s hEll L strength t hL hStrength ht
    (C := C)
  have hShear := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (nativeCollar_sqrt_subpower hQ)
  have hM := physicalTraceStagePaidBudget_subpower V B
  have hP : subpower atTop r P 0 := tubeRatio_subpower_add hM
    (tubeRatio_subpower_mul
      (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 12)
        (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hM)) 2)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 9) hM))
  have hCount := physicalTrace_registered_count_subpower V B
  have hStage (j : ℕ) := hWick (V.stage j) (hBand j) (A j) (white j) (hL j).1
    (strength j) (t j) (F j) (registeredCorrectionCollar V B j)
    ((registeredCorrectionCollar_price V B j).1.of_le (by exact_mod_cast hOrder))
    (B.price j) (fun m hm => (registeredCorrectionCollar_price V B j).2 m (hm.trans hOrder))
    (registeredCorrectionCollar_inactive V B j) (basis j)
  choose U D G hU hT hG hPriced hTrace hFree hRead hOrbit hEq using hStage
  let T (j : ℕ) (z : E j) := (1 / 2 : ℝ) * ∑ i, ∑ k, (D j i k).integral (U j) z
  have hPieces (j : ℕ) (i : I j) (z : E j) (hz : ‖z‖ ≤ 2) :
      ‖(D j i.1 i.2).left‖ ≤ P j ∧ ‖(D j i.1 i.2).right‖ ≤ P j ∧
      (D j i.1 i.2).firstPrice ≤ P j ∧ (D j i.1 i.2).secondPrice ≤ P j ∧
      ‖(D j i.1 i.2).coefficient z‖ ≤ P j ∧ ‖fderiv ℝ (D j i.1 i.2).coefficient z‖ ≤ P j := by
    obtain ⟨hLeft, hRight, hFirst, hSecond, hCoeff⟩ :=
      (summand_paid (S j) (B.price j) (hPriced j i.1 i.2)).1
    exact ⟨hLeft, hRight, hFirst, hSecond, hCoeff z hz⟩
  have hTPrices (j : ℕ) (z : E j) :
      ‖T j z‖ ≤ (1 / 2 : ℝ) * ∑ i : I j, (D j i.1 i.2).valuePrice (U j) z ∧
      ‖fderiv ℝ (T j) z‖ ≤ (1 / 2 : ℝ) * ∑ i : I j, (D j i.1 i.2).slopePrice (U j) z := by
    simpa only [I, T, Fintype.sum_prod_type] using And.intro (hTrace j z).1 (hTrace j z).2.1
  obtain ⟨W, hW, hWBall⟩ := physicalTrace_registered_white_ball_of_paid_summands s I
    (fun j i => D j i.1 i.2) U T G hT hG P shearPrice Q hP₀ (fun _ => by dsimp [shearPrice]; positivity)
    hQ₀ hP hShear hQ hCount hU hPieces hTPrices
    (fun j z => ⟨(hFree j z).1, (hFree j z).2.1⟩)
  have hH (j : ℕ) : ContDiff ℝ 2 (T j + G j) := (hT j).add (hG j)
  refine ⟨U, (fun j => T j + G j), W, hH, hW, hWBall, hRead, ?_, ?_, ?_, ?_⟩
  · intro j y z
    exact congrArg₂ (· + ·) (hOrbit j y z).1 (hOrbit j y z).2
  · let V₂ j := 34 * (P j) ^ 5 * (1 + shearPrice j) ^ 2
    let C₂ j := (1 / 2 : ℝ) * (Fintype.card (I j) : ℝ) * V₂ j + 2 * Q j
    have hV₂ : subpower atTop r V₂ 0 := tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 34) (tubeRatio_subpower_pow hP 5))
      (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hShear) 2)
    refine ⟨C₂, tubeRatio_subpower_add
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hCount) hV₂)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hQ), ?_⟩
    intro j z hz
    have hTerm (i : I j) : (D j i.1 i.2).secondPriceBound (U j) z ≤ V₂ j := by
      have hPaid := summand_paid (S j) (B.price j) (hPriced j i.1 i.2)
      exact summand_second_price _ _ hz (hP₀ j) (by dsimp only [shearPrice]; positivity)
        (hU j) hPaid.1 (hPaid.2 z hz)
    have hSum := Finset.sum_le_sum fun (i : I j) (_ : i ∈ Finset.univ) => hTerm i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
    have hT₂ : ‖iteratedFDeriv ℝ 2 (T j) z‖ ≤
        (1 / 2 : ℝ) * ∑ i : I j, (D j i.1 i.2).secondPriceBound (U j) z := by
      simpa only [I, T, Fintype.sum_prod_type] using (hTrace j z).2.2
    rw [iteratedFDeriv_add_apply (hT j).contDiffAt (hG j).contDiffAt]
    exact (norm_add_le _ _).trans ((add_le_add
      (hT₂.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))) (hFree j z).2.2).trans_eq
      (by simp only [C₂, Q, mul_assoc]))
  · intro hGate
    exact physicalTrace_registeredCorrection_symbol_prices V B (by omega) hGate _ hH W hW hWBall
  intro j x hIn hExt
  refine hEq j x (fun y hy => registeredCorrectionCollar_germ V B j _ (hIn y hy)) (fun y hy => ?_)
  change probePower (V.stage j).probe ((S j).project _) ≤ (V.stage j).edge / 2
  rw [nativeRadialScalarStage_project, ← V.project]
  exact hExt y hy

end QG.Scalar.Integration.RegisteredClockBlocks
