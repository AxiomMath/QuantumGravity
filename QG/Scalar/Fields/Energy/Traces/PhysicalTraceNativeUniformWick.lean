import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteWickPrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWickOrbit
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeStage
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
import QG.Scalar.Fields.Energy.Traces.PhysicalTracePairedWhite
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInstalledFreeCorrection

/-! The native Wick witness uses a single price constant across the registered stages. -/

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance uniformWhiteWickNorm : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance uniformWhiteWickSpace : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance

open private rawForm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
open private squareTraceDerivative squareTraceDerivative_apply squareTrace_hasFDerivAt
  squareTraceDerivative_norm from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyDerivative
open scoped ENNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false

open private physicalTraceBandScreen physicalTraceBandScreen_high physicalTraceWhiteEntry from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick

/-- The paired free Hessian contraction has a smooth extension on native energy
coordinates. The value, gradient and second derivative retain the uniform
price of the physical weighted Wick columns. -/
private theorem physicalWickShear_native_uniform_energyExtension (c : Constants) :
    ∃ C > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (_hBand : s.band j ≤ b^2) (strength t : ℝ),
      let hL₀ := zero_lt_one.trans_le hL
      let price := signedFreeNativeTracePrice C b L strength t
      ∃ F : SignedFreeNativeEnergy b → ℝ, ContDiff ℝ 2 F ∧
        (∀ z, ‖F z‖ ≤ price * ‖z‖^2 ∧
          ‖fderiv ℝ F z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 F z‖ ≤ 2 * price) ∧
        ∀ x : SignedFreeNativeBand b,
          let P := rawForm A hL₀ strength (frameRep x)
          let U := t • physicalWickShear P
          HasSum (normalTracePairDiagonal U (nativeWeight_measurable S) (Real.sqrt_nonneg _)
            (nativeWeight_bound S) B) (F ((signedFreeNativeEnergyRead b).rangeRestrict x)) := by
  obtain ⟨C, hC, hMap⟩ := signedFreeNativeColumnMap_exists c
  refine ⟨C, hC, fun {s j} S A B b L hb hL hBand strength t => ?_⟩
  let hL₀ := zero_lt_one.trans_le hL
  let price := signedFreeNativeTracePrice C b L strength t
  have hPrice : 0 ≤ price := by unfold price signedFreeNativeTracePrice; positivity
  have hw : ∀ k, |nativeWeight S k| ≤ b := fun k =>
    (nativeWeight_bound S k).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hb, by
      change 1 * s.band j ≤ b^2
      simpa using hBand⟩)
  obtain ⟨T, hT, hApp⟩ := hMap A B hb hL strength t (nativeWeight_measurable S) hw
  let F (z : SignedFreeNativeEnergy b) := (1/4 : ℝ) * ‖T z‖^2
  let D := (1/2 : ℝ) • (innerSL ℝ).bilinearComp T T
  have hD (z : SignedFreeNativeEnergy b) : fderiv ℝ F z = D z := by
    rw [(squareTrace_hasFDerivAt T z).fderiv]
    ext u
    simp only [squareTraceDerivative_apply, D, smul_apply, smul_eq_mul,
      bilinearComp_apply, innerSL_apply_apply]
  have hH (z : SignedFreeNativeEnergy b) : fderiv ℝ (fderiv ℝ F) z = D := by
    rw [funext hD, D.fderiv]
  have hQ : ContDiff ℝ 2 (fun z : SignedFreeNativeEnergy b => ‖T z‖^2) :=
    T.contDiff.norm_sq ℝ
  refine ⟨F, hQ.const_smul (1/4 : ℝ), ?_, ?_⟩
  · intro z
    constructor
    · rw [Real.norm_of_nonneg (by unfold F; positivity)]
      have hz := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z) 2
      rw [mul_pow] at hz
      calc
        _ ≤ (1/4 : ℝ) * (‖T‖ ^ 2 * ‖z‖^2) := mul_le_mul_of_nonneg_left hz (by norm_num)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg ‖z‖)]
    · constructor
      · rw [(squareTrace_hasFDerivAt T z).fderiv]
        exact (squareTraceDerivative_norm T z).trans (by
          linarith only [mul_le_mul_of_nonneg_right hT (norm_nonneg z)])
      · apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
        intro m
        rw [iteratedFDeriv_two_apply, hH, Fin.prod_univ_two]
        simp only [D, smul_apply, smul_eq_mul, bilinearComp_apply, innerSL_apply_apply,
          norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
        calc
          _ ≤ (1/2 : ℝ) * (‖T (m 0)‖ * ‖T (m 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
          _ ≤ (1/2 : ℝ) * ((‖T‖ * ‖m 0‖) * (‖T‖ * ‖m 1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (T.le_opNorm _) (T.le_opNorm _) (norm_nonneg _) (by positivity))
              (by norm_num)
          _ = (‖T‖ ^ 2 / 2) * (‖m 0‖ * ‖m 1‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
  · intro x P U
    let z := (signedFreeNativeEnergyRead b).rangeRestrict x
    have hSum : (∑' i, (1 / 4 : ℝ) * normAmp
        (signedFreeNativeColumn A B hL₀ strength t (nativeWeight S) (frameRep x) i)^2) = F z := by
      have hNorm : ‖T z‖^2 = ∑' i, ‖T z i‖^2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T z)
      change _ = (1/4 : ℝ) * ‖T z‖^2
      rw [hNorm, ← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [hApp x i, ampLp_norm (signedFreeNativeColumn_valid A B hL₀ strength t
        (nativeWeight_measurable S) (zero_le_one.trans hb) hw (frameRep x) i)]
    exact hSum ▸ physicalWickShear_native_trace_columns S A B hL₀ strength t (frameRep x)


/-- The physical translated quotient and the tapered free energy use one
screened Wick shear and one white basis. Their combined half-contraction has
an energy-chart extension on the full high band. -/
theorem physicalTrace_priced_nativeStage_uniform_wick (c : Constants) :
    ∃ C > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S₀ : Stage s j) (_hBand : 2 ≤ s.band j)
      (A : Shear c) (B : WhiteBasis) {L : ℝ} (hL : 1 ≤ L) (strength t : ℝ)
      (F : Amp → ℝ)
      (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
      (_hβ : ContDiff ℝ 4 β) (K : ℕ → ℝ)
      (_hK : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ K m)
      (_hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
      {ι : Type} [Fintype ι]
      (_basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀))),
      let S := nativeRadialScalarStage S₀
      let b := s.band j
      let E := SignedFreeNativeEnergy b
      let price := signedFreeNativeTracePrice C b L strength t
      let literal (w : screenSpace) := ∫ y : Space3,
        (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
          regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
            (S.project (DS.translate y (frameRep w)))
      ∃ (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
        (D : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace)
        (G : E → ℝ),
        let T (z : E) := (1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z
        ‖U‖ ≤ 2 * Real.sqrt price ∧ ContDiff ℝ 2 T ∧ ContDiff ℝ 2 G ∧
        (∀ i k, physicalTraceNativeSummandPriced S K 2
          (Real.sqrt (units.hbar * (2 * s.band j))) (D i k)) ∧
        (∀ z, ‖T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).valuePrice U z ∧
          ‖fderiv ℝ T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).slopePrice U z ∧
          ‖iteratedFDeriv ℝ 2 T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).secondPriceBound U z) ∧
        (∀ z, ‖G z‖ ≤ price * ‖z‖^2 ∧ ‖fderiv ℝ G z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 G z‖ ≤ 2 * price) ∧
        (∀ x : SignedFreeNativeBand b, U ((signedFreeNativeEnergyRead b).rangeRestrict x) =
          t • physicalWickShear
            (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x))) ∧
        (∀ y z, T (physicalTrace_translateNativeEnergy b y z) = T z ∧
          G (physicalTrace_translateNativeEnergy b y z) = G z) ∧
        ∀ x : SignedFreeNativeBand b,
          (∀ y ∈ closedBall (0 : Space3) b,
            β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y (frameRep x)))]
              nativeCollarLiteralQuotient S F) →
          (∀ y ∉ closedBall (0 : Space3) b,
            probePower S.probe (S.project (DS.translate y (frameRep x))) ≤ S.edge / 2) →
          let z := (signedFreeNativeEnergyRead b).rangeRestrict x
          let w := physicalTraceBandScreen x
          let entry (a : ℕ × Bool) := physicalTraceWhiteEntry literal w (U z)
            (normalTraceWhiteBasis B a)
          HasSum (fun i => (entry (i, false) + entry (i, true)) +
            normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
              (nativeWeight_bound S) B i) (T z + G z) := by
  obtain ⟨C₁, hC₁, hShear⟩ := signedFreeNativeShear_exists c
  obtain ⟨C₂, hC₂, hFree⟩ := physicalWickShear_native_uniform_energyExtension c
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun {s j} S₀ hBand A B L hL strength t F β hβ K hK hInactive ι _ basis => ?_⟩
  let S := nativeRadialScalarStage S₀
  let b := s.band j
  let E := SignedFreeNativeEnergy b
  let I := ContinuousLinearMap.id ℝ E
  let white := physicalTracePairedWhite B
  have hWhite (n : ℕ) : white n = normalTraceWhiteBasis B (physicalTraceWhiteIndex n) :=
    physicalTracePairedWhite_apply B n
  have hb : 1 ≤ b := by dsimp only [b]; linarith
  have hbb : s.band j ≤ b^2 := by change b ≤ b^2; nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)]
  have hPrice {u v : ℝ} (h : u ≤ v) : signedFreeNativeTracePrice u b L strength t ≤
      signedFreeNativeTracePrice v b L strength t := by
    unfold signedFreeNativeTracePrice
    gcongr
  obtain ⟨U, hU, hUread⟩ := hShear A B hb hL strength t
  obtain ⟨G, hG, hGprice, hGread⟩ := hFree S A B hb hL hbb strength t
  let rep := @signedFreeNativeEnergyRep b
  obtain ⟨D, hT, hDprice, hTprice, hSmooth, hTread⟩ := physicalTrace_priced_nativeStage_cutoff S₀ F β hβ K hK
    hInactive basis rep signedFreeNativeEnergyRep_valid signedFreeNativeEnergyRep_energy_valid
    (fun z => (signedFreeNativeEnergyRep_norm z).le) signedFreeNativeEnergyRep_add
    signedFreeNativeEnergyRep_smul U white I (fun _ => 1) (fun _ => 0)
    contDiff_const contDiff_const
  let price := signedFreeNativeTracePrice (max C₁ C₂) b L strength t
  refine ⟨U, D, G, hU.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hPrice (le_max_left _ _))) (by norm_num)), ?_, hG, hDprice, ?_, ?_,
    fun x => (hUread x).1, ?_, ?_⟩
  · dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT
    simp only [one_pow] at hT
    exact hT
  · intro z
    have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hI₂ : ‖I‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg I) hI
    have h := hTprice z
    have hSlope (i k) : 0 ≤ (D i k).slopePrice U z := by
      unfold PhysicalTraceSummand.slopePrice
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    have hSecond (i k) : 0 ≤ (D i k).secondPriceBound U z := by
      unfold PhysicalTraceSummand.secondPriceBound
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at h
    norm_num only [norm_one, one_pow, Pi.zero_apply, norm_zero, mul_zero, zero_mul,
      zero_add, add_zero, iteratedFDeriv_succ_const, one_mul, zero_pow, ne_eq,
      Nat.reduceEqDiff, div_eq_inv_mul] at h
    let T (w : E) := (1 / 2 : ℝ) * ∑ i, ∑ k, (D i k).integral U w
    let C₀ := ∑ i, ∑ k, (D i k).valuePrice U z
    let C₁ := ∑ i, ∑ k, (D i k).slopePrice U z
    let C₂ := ∑ i, ∑ k, (D i k).secondPriceBound U z
    let d := ‖fderiv ℝ (fun _ : E => (1 : ℝ)) z‖
    have h' : ‖T z‖ ≤ 1 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (d * C₀ + 1 / 2 * C₁) * ‖I‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (1 / 2 * C₂ + 2 * d * C₁ + d ^ 2 * C₀) * ‖I‖ ^ 2 := h
    have hd : d = 0 := by
      have h0 : fderiv ℝ (fun _ : E => (1 : ℝ)) z = (0 : E →L[ℝ] ℝ) :=
        fderiv_const_apply 1
      exact (congrArg norm h0).trans (norm_zero (E := E →L[ℝ] ℝ))
    simp only [hd, zero_mul, mul_zero, zero_add, add_zero, zero_pow (by decide : 2 ≠ 0)] at h'
    refine ⟨h'.1, h'.2.1.trans (mul_le_of_le_one_right ?_ hI),
      h'.2.2.trans (mul_le_of_le_one_right ?_ hI₂)⟩
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSlope i k
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSecond i k
  · intro z
    have h₂ := hPrice (le_max_right C₁ C₂)
    obtain ⟨h₀, h₁, h₂'⟩ := hGprice z
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)),
      h₁.trans (by gcongr), h₂'.trans (by gcongr)⟩
  · intro y z
    apply physicalTrace_nativeWick_orbit A S B (zero_lt_one.trans_le hL) strength t β hSmooth.1 U
      (fun z => (1 / 2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) G
      (fun x => (hUread x).1) ?_ ?_ y z
    · intro white x zₓ
      have h := hSmooth.2 white zₓ (physicalTraceBandScreen x) (signedFreeNativeEnergyRep_read x)
      dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at h
      simp only [one_pow, ← mul_assoc, show (1 / 2 : ℝ) * (4 : ℝ)⁻¹ = 1 / 8 by norm_num] at h
      exact h
    · intro x zₓ
      have h := hGread x
      change HasSum (normalTracePairDiagonal (t • physicalWickShear
        (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x)))
        (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S) B) (G zₓ) at h
      rw [← (hUread x).1] at h
      exact h
  · intro x hIn hExt z w entry
    have hT0 := hTread z w (frameRep x) hBand (signedFreeNativeEnergyRep_read x)
      (physicalTraceBandScreen_high x) hIn hExt
    have hT1 : HasSum (fun n => entry (physicalTraceWhiteIndex n))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT0
      simp only [hWhite, one_pow, ← mul_assoc,
        show (1 / 2 : ℝ) * (4 : ℝ)⁻¹ = 1/8 by norm_num] at hT0
      exact hT0
    have hOnProd : HasSum entry ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) :=
      physicalTraceWhiteIndex.hasSum_iff.mp hT1
    have hT2 : HasSum (fun i => entry (i, false) + entry (i, true))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      simpa only [Fintype.sum_bool, add_comm (entry (_, true)) (entry (_, false))] using
        hOnProd.prod_fiberwise (fun i => hasSum_fintype (fun a : Bool => entry (i, a)))
    have hF := hGread x
    change HasSum (normalTracePairDiagonal (t • physicalWickShear
      (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x)))
      (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S) B) (G z) at hF
    rw [← (hUread x).1] at hF
    exact hT2.add hF

end QG.Scalar.Fields
