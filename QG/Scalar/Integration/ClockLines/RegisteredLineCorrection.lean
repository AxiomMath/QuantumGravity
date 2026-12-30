import QG.Scalar.Integration.ClockLines.RegisteredLineInvariantWhite
import QG.Scalar.Integration.ClockLines.RegisteredLineCorrectionGate
import QG.Scalar.Integration.ClockLines.RegisteredLineLocalization
import QG.Witness.Elementary

/-! The shear of the actual cut, transported to native energy coordinates.
The two Hessian slots retain the paired white sum at the literal fit. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry
open private registeredCorrection_radius_pos registeredCorrection_length_pos
  from QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionCommonClockSeed
open private tubeRatio_subpower_const from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2700000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

open Witness

/-- One correction for the vacuum of the installed physical boundary.
The strength is the dyadic radius and the time is that of Shear.twist. -/
structure LineCorrection (L : LineLaunch D N) (c : Constants) where
  U : ∀ j, SignedFreeNativeEnergy ((D.schedule N).band j) →L[ℝ] screenSpace →L[ℝ] screenSpace
  H : ∀ j, SignedFreeNativeEnergy ((D.schedule N).band j) → ℝ
  wick : ∀ j ≥ (D.schedule N).floor, ∀ x : SignedFreeNativeBand ((D.schedule N).band j),
    U j ((signedFreeNativeEnergyRead ((D.schedule N).band j)).rangeRestrict x) =
      (-1 / c.hbar) • physicalWickShear (signedFreeNativeWickForm (lateShear c)
        (registeredCorrection_length_pos c j) (r j) (frameRep x))
  literal : let s := D.schedule N
    ∀ j (x : SignedFreeNativeBand (s.band j)),
      (∀ y ∈ closedBall (0 : Space3) (s.band j),
        L.collar.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (L.V.stage j) (DS.translate y (frameRep x)))]
          nativeCollarLiteralQuotient (L.V.stage j) (L.F j)) →
      (∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower (L.V.stage j).probe ((L.V.stage j).project (DS.translate y (frameRep x))) ≤
          (L.V.stage j).edge / 2) →
      let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
      HasSum (fun i => s.χ j (r j * ‖z‖ ^ 2) ^ 2 *
          registeredCorrectionWhitePair (L.V.stage j) (L.F j) (U j) whiteBasis x i)
        (L.numerator H j z - registeredCorrectionLiteralCut (L.V.stage j) (L.F j) x)
  move : ∀ j y z, L.numerator H j (physicalTrace_translateNativeEnergy ((D.schedule N).band j) y z) =
    L.numerator H j z
  smooth : ∀ j, ContDiff ℝ 2 (L.numerator H j)
  localSmooth : ∀ j, ContDiff ℝ 2 (L.localized H j)
  bounds : ∃ P₀ P₁ P₂ : ℕ → ℝ,
    (∀ j, 0 ≤ P₀ j ∧ 0 ≤ P₁ j ∧ 0 ≤ P₂ j) ∧
    subpower atTop r P₀ 0 ∧ subpower atTop r P₁ 0 ∧ subpower atTop r P₂ 0 ∧
    (∀ j z, |L.localized H j z| ≤ P₀ j) ∧ (∀ j z, ‖fderiv ℝ (L.localized H j) z‖ ≤ P₁ j) ∧
    (∀ j z, ‖iteratedFDeriv ℝ 2 (L.localized H j) z‖ ≤ P₂ j)

/-- The length cap used for the bounded white contraction drops out
at every live row. Inactive gates vanish at the level of the symbol. -/
theorem LineLaunch.correction (L : LineLaunch D N) (c : Constants)
    (hLengthFloor : 1 ≤ length c (r N)) : Nonempty (LineCorrection L c) := by
  let s := D.schedule N
  let ℓ j := max 1 (length c (r j))
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hEll : 0 ≤ 1 + c.length := by positivity
  have hℓ (j : ℕ) : 1 ≤ ℓ j ∧ ℓ j ≤ (1 + c.length) * r j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    refine ⟨le_max_left _ _, max_le ?_ ?_⟩
    · nlinarith only [hr, mul_nonneg hc.le (registeredCorrection_radius_pos j).le]
    · unfold length
      nlinarith only [(registeredCorrection_radius_pos j).le]
  have hLive (j : ℕ) (hj : s.floor ≤ j) : ℓ j = length c (r j) := by
    have hj' : N ≤ j := by simpa only [s, (D.timing N).1] using hj
    have hr : r N ≤ r j := pow_le_pow_right₀ (by norm_num) hj'
    exact max_eq_right (hLengthFloor.trans (mul_le_mul_of_nonneg_right hr hc.le))
  have hStrength : subpower atTop r (fun j => r j / ℓ j) 0 := by
    intro ε hε
    filter_upwards [tubeRatio_subpower_const c.length⁻¹ ε hε, eventually_ge_atTop s.floor] with j h hj
    have eq : r j / ℓ j = c.length⁻¹ := by
      rw [hLive j hj, length, div_mul_eq_div_div, div_self (registeredCorrection_radius_pos j).ne',
        one_div]
    rw [eq]
    exact h
  have hGate : s.χ = dyadicGate s.floor := (D.timing N).2.2.2.2.2.1
  have hb := registeredCorrection_commonClock_band D N
  obtain ⟨U, H, W, hH, hW, first, read, orbit, ⟨C₂, hC₂, second⟩, price, white⟩ :=
    lineInvariant_white_ball L.V L.collar le_rfl c (fun _ => lateShear c) (fun _ => whiteBasis)
      ℓ r (fun _ => -1 / c.hbar) hEll hℓ hStrength (tubeRatio_subpower_const _) hb
  obtain ⟨smooth, off, C₀, C₁, h₀, h₁, value, slope⟩ := price hGate
  obtain ⟨fit, localSmooth, bounds⟩ := L.localized_price H hH W C₂ hW hC₂
    (fun j z hz => ⟨(first j z hz).1, (first j z hz).2, second j z hz⟩) off C₀ C₁ h₀ h₁ value slope
  refine ⟨⟨U, H, ?_, ?_, L.numerator_translate H fit orbit, smooth, localSmooth, bounds⟩⟩
  · intro j hj x
    have hEq (l : ℝ) (hl : 0 < l) (he : l = length c (r j)) :
        physicalWickShear (signedFreeNativeWickForm (lateShear c) hl (r j) (frameRep x)) =
          physicalWickShear (signedFreeNativeWickForm (lateShear c)
            (registeredCorrection_length_pos c j) (r j) (frameRep x)) := by
      subst l
      rfl
    exact (read j x).trans (congrArg ((-1 / c.hbar) • ·)
      (hEq _ (zero_lt_one.trans_le (hℓ j).1) (hLive j hj)))
  · intro _ j x hIn hExt
    exact physicalTrace_registeredCorrection_literal_hasSum L.V L.collar j (hb j) x (H j)
      (registeredCorrectionWhitePair (L.V.stage j) (L.F j) (U j) whiteBasis x)
      (white j x hIn hExt) hIn hExt

variable {L : LineLaunch D N} {c : Constants}

theorem LineLaunch.localized_inactive (L : LineLaunch D N)
    (H : ∀ j, SignedFreeNativeEnergy ((D.schedule N).band j) → ℝ)
    (j : ℕ) (hj : j < (D.schedule N).floor) : L.localized H j = 0 := by
  let s := D.schedule N
  have h := physicalTrace_registeredCorrection_inactive_stage
    (show s.χ = dyadicGate s.floor from (D.timing N).2.2.2.2.2.1) hj (L.scalarFit j) (H j)
    ((s.slow s.band (by simp)).2.2 j).le
  funext z
  unfold localized physicalTraceNativeLocalizedCorrection
  rw [h, Pi.zero_apply, zero_div, mul_zero, mul_zero]

/-- Both paths recover the paired white series and the two differentiated
cutoffs wherever the original gate meets the fitted trajectory. -/
theorem LineCorrection.gate (K : LineCorrection L c) (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) :
    let s := D.schedule N
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) → ∀ f : Bool,
        let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        ∃ x : SignedFreeNativeBand (s.band j),
          frameRep x =ᵐ[volume] registeredTrace_highBand (s.band j) u ∧
          let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
          HasSum (fun k => s.χ j (r j * ‖z‖ ^ 2) ^ 2 *
            registeredCorrectionWhitePair (L.V.stage j) (L.F j) (K.U j) whiteBasis x k)
              (L.numerator K.H j z - registeredCorrectionLiteralCut (L.V.stage j) (L.F j) x) := by
  intro s
  obtain ⟨j₀, h⟩ := lineCorrection_gate L.collar P hP
  refine ⟨j₀, fun i => ?_⟩
  filter_upwards [h i] with R hR t ht j hj gate f
  obtain ⟨x, hx, hIn, hOut⟩ := hR t ht j hj gate f
  exact ⟨x, hx, K.literal j x hIn hOut⟩

end QG.Scalar.Integration.RegisteredClockBlocks
