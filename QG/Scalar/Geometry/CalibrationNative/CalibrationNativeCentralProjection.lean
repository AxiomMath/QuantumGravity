import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationSelectedLow
import QG.Scalar.Integration.Calibration.RegisteredCalibrationSupport

/-! Central ordinary-energy decomposition for the original state and vector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Scalar.Fields
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

open private nativeLowProjection_sq_eq_stateMass from QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeLow
open private spectralProjection_contract from QG.Scalar.Geometry.CalibrationNative.RegisteredCompressedDampingTransfer
open private boundedAdd from QG.Spectral.Continuous

private theorem calibrationCentral_split {H : Hilbert} (E : Spectrum H) {lo hi : ℝ}
    (hOrder : lo ≤ hi) : E.P (Iio lo) + E.P (Ioi hi) + E.P (Icc lo hi) = 1 := by
  let A := indBB (measurableSet_Iio (a := lo))
  let B := indBB (measurableSet_Ioi (a := hi))
  let C := indBB (measurableSet_Icc (a := lo) (b := hi))
  have hInd : ind (Iio lo) + ind (Ioi hi) + ind (Icc lo hi) = (1 : ℝ → ℂ) := by
    funext e
    by_cases hlo : e < lo
    · simp [ind, hlo, not_le.mpr hlo, not_lt_of_ge (hlo.le.trans hOrder)]
    · by_cases hhi : hi < e
      · simp [ind, hlo, hhi, not_le.mpr hhi]
      · simp [ind, hlo, hhi, le_of_not_gt hlo, le_of_not_gt hhi]
  apply ContinuousLinearMap.ext
  intro v
  change E.P (Iio lo) v + E.P (Ioi hi) v + E.P (Icc lo hi) v = v
  rw [← boundedInd E measurableSet_Iio, ← boundedInd E measurableSet_Ioi,
    ← boundedInd E measurableSet_Icc, ← boundedAdd E A B,
    ← boundedAdd E (bbAdd A B) C, hInd, boundedOne]

private theorem calibrationSpectralReadNorm {H : Hilbert} (ρ : State H) (A : Spectrum H)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ‖amplify ℕ (A.P I) (densityColumns ρ)‖ = Real.sqrt ((stateLaw ρ A).real I) := by
  rw [← nativeLowProjection_sq_eq_stateMass A ρ hI, Real.sqrt_sq (norm_nonneg _)]

private theorem calibrationAmplifiedReadNorm {H : Hilbert} (ρ : State H) (P : Op H) :
    ‖amplify ℕ P (densityColumns ρ)‖ = Real.sqrt (ρ.read (P.adjoint * P)).re := by
  have hRead : HasSum (fun j => ‖amplify ℕ P (densityColumns ρ) j‖ ^ 2)
      (ρ.read (P.adjoint * P)).re := by
    change HasSum (fun j => ‖P (ρ.vec j)‖ ^ 2) (ρ.read (P.adjoint.comp P)).re
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      using Complex.hasSum_re (readSum ρ (P.adjoint.comp P))
  rw [hRead.unique (idleSquare _), Real.sqrt_sq (norm_nonneg _)]

private theorem calibrationProjection_le_of_margin {H : Hilbert} (A : Spectrum H)
    {I : Set ℝ} (hI : MeasurableSet I) {b d : ℝ} (hd : 0 < d) (m : ℕ)
    (hGap : ∀ e ∈ I, d ≤ |e - b|) {v z : H.E}
    (hPower : Graph (A.mult fun e => ((e - b : ℝ) : ℂ)^m) v z) :
    ‖A.P I v‖ ≤ d⁻¹ ^ m * ‖z‖ := by
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (indBB hI).1 (by fun_prop) hPower
    (show 0 ≤ d⁻¹ ^ m by positivity) (Eventually.of_forall fun e => by
      by_cases he : e ∈ I
      · rw [show ind I e = 1 by simp [ind, he], norm_one,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
        exact one_le_pow₀ ((inv_mul_cancel₀ hd.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hGap e he) (inv_nonneg.mpr hd.le)))
      · simp only [ind, indicator_of_notMem he, norm_zero]
        positivity)
  have hEq := graphUnique (graphBounded A (indBB hI) v) hy
  rwa [← boundedInd A hI, hEq]

/-- The exact moved normal state and fresh vector are projected on possibly
separate ordinary spectral events, on the original energy law. -/
def calibrationNativeSpectralRead {c : Constants} {x : Realized c} {w : Field x}
    {pr : Prior} {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (T : Control pr w A a n) (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (R : ℝ) (s : Amp) (Iₘ I𝒻 : Set ℝ) : ℝ :=
  let ρ := inFrame (calibrationMovedInput T E S B R s) (calibrationUnloaded T R s)
  let v := calibrationFreshInput E S B R (A.y a) x.F.o
  Real.sqrt ((stateLaw ρ x.F.energy).real Iₘ) + ‖x.F.energy.P I𝒻 v‖

section
variable {c : Constants} {x : Realized c} {w : Field x} {pr : Prior}
  {Sh : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Sh δ}
  {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
  (T : Control pr w A a n) (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)

/-- Transfer a common spectral gap on the two events from the centered
power on the truncated words to the original words in their exact laws. -/
theorem calibrationNativeSpectralRead_le_of_powerMargin (R : ℝ) (s : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s) ρ)
    {bₘ b𝒻 d : ℝ} (hd : 0 < d) (m : ℕ) {Iₘ I𝒻 : Set ℝ}
    (hIₘ : MeasurableSet Iₘ) (hI𝒻 : MeasurableSet I𝒻)
    (hGapₘ : ∀ e ∈ Iₘ, d ≤ |e - length c R * bₘ|)
    (hGap𝒻 : ∀ e ∈ I𝒻, d ≤ |e - length c R * b𝒻|)
    (zₘ : Idle x.H ℕ) (z𝒻 : x.H.E)
    (hPowerₘ : ∀ j, Graph (x.F.energy.mult fun e => ((e - length c R * bₘ : ℝ) : ℂ)^m)
      (calibrationNativeTruncatedMoved T E S B R s (ρ.vec j)) (zₘ j))
    (hPower𝒻 : Graph (x.F.energy.mult fun e => ((e - length c R * b𝒻 : ℝ) : ℂ)^m)
      (calibrationNativeTruncatedFresh E S B R (A.y a) x.F.o) z𝒻) :
    calibrationNativeSpectralRead T E S B R s Iₘ I𝒻 ≤
      calibrationNativeTruncationError T E S B R s ρ 1 1 + d⁻¹ ^ m * (‖zₘ‖ + ‖z𝒻‖) := by
  let D := x.F.energy
  let U := calibrationMovedInput T E S B R s
  let U' := calibrationNativeTruncatedMoved T E S B R s
  let V := calibrationFreshInput E S B R (A.y a)
  let V' := calibrationNativeTruncatedFresh E S B R (A.y a)
  let u := densityColumns (inFrame U ρ)
  let u' := densityColumns (inFrame U' ρ)
  have hLaw : stateLaw (inFrame U (calibrationUnloaded T R s)) D = stateLaw (inFrame U ρ) D := by
    apply sameLaw
    intro op
    rw [pushed, pushed, hSame]
  have hDiff : u - u' = amplify ℕ (unitaryOp U - 1 • unitaryOp U') (densityColumns ρ) := by
    apply lp.ext
    funext j
    change U (ρ.vec j) - U' (ρ.vec j) = ((unitaryOp U - 1 • unitaryOp U') (ρ.vec j))
    simp [unitaryOp]
  have hNorm (I : Set ℝ) (hI : MeasurableSet I) (v : Idle x.H ℕ) :
      ‖amplify ℕ (D.P I) v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using idleBound (c := 1) zero_le_one fun j => by
      rw [amplifyApply, one_mul]
      exact spectralProjection_contract D hI _
  have hMove : ‖amplify ℕ (D.P Iₘ) u'‖ ≤ d⁻¹ ^ m * ‖zₘ‖ :=
    idleBound (by positivity) (fun j => calibrationProjection_le_of_margin D hIₘ hd m hGapₘ (hPowerₘ j))
  have hFresh := calibrationProjection_le_of_margin D hI𝒻 hd m hGap𝒻 hPower𝒻
  change Real.sqrt ((stateLaw (inFrame U (calibrationUnloaded T R s)) D).real Iₘ) + ‖D.P I𝒻 (V x.F.o)‖ ≤ _
  rw [hLaw, ← calibrationSpectralReadNorm (inFrame U ρ) D hIₘ]
  change ‖amplify ℕ (D.P Iₘ) u‖ + ‖D.P I𝒻 (V x.F.o)‖ ≤ _
  have h₁ : ‖amplify ℕ (D.P Iₘ) u‖ ≤ ‖u - u'‖ + d⁻¹^m * ‖zₘ‖ := by
    nth_rw 1 [← sub_add_cancel u u']
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hNorm Iₘ hIₘ _) hMove)
  have h₂ : ‖D.P I𝒻 (V x.F.o)‖ ≤ ‖V x.F.o - V' x.F.o‖ + d⁻¹^m * ‖z𝒻‖ := by
    nth_rw 1 [← sub_add_cancel (V x.F.o) (V' x.F.o)]
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (spectralProjection_contract D hI𝒻 _) hFresh)
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [hDiff]
  dsimp only [calibrationNativeTruncationError]
  simp only [one_smul]
  change _ = (‖amplify ℕ (unitaryOp U - unitaryOp U') (densityColumns ρ)‖ +
    ‖V x.F.o - V' x.F.o‖) + d⁻¹ ^ m * (‖zₘ‖ + ‖z𝒻‖)
  ring

/-- Transfer a common spectral gap on the two events from the centered
cube on the truncated words to the original words in their exact laws. -/
theorem calibrationNativeSpectralRead_le_of_margin (R : ℝ) (s : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s) ρ)
    {bₘ b𝒻 d : ℝ} (hd : 0 < d) {Iₘ I𝒻 : Set ℝ}
    (hIₘ : MeasurableSet Iₘ) (hI𝒻 : MeasurableSet I𝒻)
    (hGapₘ : ∀ e ∈ Iₘ, d ≤ |e - length c R * bₘ|)
    (hGap𝒻 : ∀ e ∈ I𝒻, d ≤ |e - length c R * b𝒻|)
    (zₘ : Idle x.H ℕ) (z𝒻 : x.H.E)
    (hCubeₘ : ∀ j, Graph (x.F.energy.mult fun e => ((e - length c R * bₘ : ℝ) : ℂ)^3)
      (calibrationNativeTruncatedMoved T E S B R s (ρ.vec j)) (zₘ j))
    (hCube𝒻 : Graph (x.F.energy.mult fun e => ((e - length c R * b𝒻 : ℝ) : ℂ)^3)
      (calibrationNativeTruncatedFresh E S B R (A.y a) x.F.o) z𝒻) :
    calibrationNativeSpectralRead T E S B R s Iₘ I𝒻 ≤
      calibrationNativeTruncationError T E S B R s ρ 1 1 + d⁻¹ ^ 3 * (‖zₘ‖ + ‖z𝒻‖) :=
  calibrationNativeSpectralRead_le_of_powerMargin T E S B R s ρ hSame hd 3 hIₘ hI𝒻
    hGapₘ hGap𝒻 zₘ z𝒻 hCubeₘ hCube𝒻

/-- A common late-action projection can be priced using separate central
intervals for the moved and fresh readings. The central part on each
reading retains its incident high-frequency support test. -/
theorem calibrationActiveRead_le_of_central (R : ℝ) (s : Amp)
    (P Q : Op x.H) (hP : ‖P‖ ≤ 1) {loₘ hiₘ lo𝒻 hi𝒻 : ℝ}
    (hOrderₘ : loₘ ≤ hiₘ) (hOrder𝒻 : lo𝒻 ≤ hi𝒻)
    (hCentₘ : ∀ v, ‖P (x.F.energy.P (Icc loₘ hiₘ) v)‖ ≤ ‖Q v‖)
    (hCent𝒻 : ∀ v, ‖P (x.F.energy.P (Icc lo𝒻 hi𝒻) v)‖ ≤ ‖Q v‖) :
    calibrationActiveRead T E S B R s P ≤
      calibrationNativeSpectralRead T E S B R s (Iio loₘ) (Iio lo𝒻) +
      calibrationNativeSpectralRead T E S B R s (Ioi hiₘ) (Ioi hi𝒻) +
      calibrationActiveRead T E S B R s Q := by
  let D := x.F.energy
  let ρ := inFrame (calibrationMovedInput T E S B R s) (calibrationUnloaded T R s)
  let v := calibrationFreshInput E S B R (A.y a) x.F.o
  have hSplit {lo hi : ℝ} (hOrder : lo ≤ hi) (u : x.H.E) :
      D.P (Iio lo) u + D.P (Ioi hi) u + D.P (Icc lo hi) u = u :=
    DFunLike.congr_fun (calibrationCentral_split D hOrder) u
  have hPoint {lo hi : ℝ} (hOrder : lo ≤ hi)
      (hCent : ∀ u, ‖P (D.P (Icc lo hi) u)‖ ≤ ‖Q u‖) (u : x.H.E) :
      ‖P u‖ ≤ ‖D.P (Iio lo) u‖ + ‖D.P (Ioi hi) u‖ + ‖Q u‖ := by
    conv_lhs => rw [← hSplit hOrder u, map_add, map_add]
    apply (norm_add_le _ _).trans
    have hC (y : x.H.E) : ‖P y‖ ≤ ‖y‖ := by simpa only [one_mul] using P.le_of_opNorm_le hP y
    exact add_le_add ((norm_add_le _ _).trans (add_le_add (hC _) (hC _))) (hCent u)
  let u := densityColumns ρ
  let lo := amplify ℕ (D.P (Iio loₘ)) u
  let hi := amplify ℕ (D.P (Ioi hiₘ)) u
  let q := amplify ℕ Q u
  let p := amplify ℕ P u
  have hAdd : p = amplify ℕ P lo + amplify ℕ P hi +
      amplify ℕ (P.comp (D.P (Icc loₘ hiₘ))) u := by
    apply lp.ext
    funext j
    change P (u j) = P (D.P (Iio loₘ) (u j)) + P (D.P (Ioi hiₘ) (u j)) +
      P (D.P (Icc loₘ hiₘ) (u j))
    rw [← map_add, ← map_add, hSplit hOrderₘ]
  have hAmpNorm (w : Idle x.H ℕ) : ‖amplify ℕ P w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using (amplify ℕ P).le_of_opNorm_le ((amplifyBound ℕ P).trans hP) w
  have hQ : ‖amplify ℕ (P.comp (D.P (Icc loₘ hiₘ))) u‖ ≤ ‖q‖ := by
    apply lp.norm_mono (by norm_num)
    exact fun j => hCentₘ (u j)
  have h₁ : ‖p‖ ≤ ‖lo‖ + ‖hi‖ + ‖q‖ := by
    rw [hAdd]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hAmpNorm lo) (hAmpNorm hi))) hQ)
  have h₂ := hPoint hOrder𝒻 hCent𝒻 v
  dsimp only [calibrationActiveRead, calibrationNativeSpectralRead]
  change Real.sqrt (ρ.read (P.adjoint * P)).re + ‖P v‖ ≤
    (Real.sqrt ((stateLaw ρ D).real (Iio loₘ)) + ‖D.P (Iio lo𝒻) v‖) +
    (Real.sqrt ((stateLaw ρ D).real (Ioi hiₘ)) + ‖D.P (Ioi hi𝒻) v‖) +
    (Real.sqrt (ρ.read (Q.adjoint * Q)).re + ‖Q v‖)
  rw [← calibrationAmplifiedReadNorm ρ P, ← calibrationAmplifiedReadNorm ρ Q,
    ← calibrationSpectralReadNorm ρ D measurableSet_Iio, ← calibrationSpectralReadNorm ρ D measurableSet_Ioi]
  linarith only [h₁, h₂]

end
end QG.Scalar.Geometry
