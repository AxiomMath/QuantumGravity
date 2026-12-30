import QG.Scalar.Geometry.CalibrationNative.RegisteredCompressedDampingTransfer

/-! The native cutoff on the moved and fresh calibrations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private nativeLowProjection_le_centeredPower from QG.Scalar.Geometry.CalibrationNative.RegisteredCompressedDampingTransfer
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- High-frequency truncation of the physical macroscopic label. -/
def calibrationNativeTruncatedLabel (L : ℝ) (g : Amp) : Amp :=
  {k : Space3 | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}.indicator g

theorem calibrationNativeTruncatedLabel_valid (L : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (calibrationNativeTruncatedLabel L f) := by
  let I : Set Space3 := {k | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}
  have hI : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  refine ⟨fun i => ?_, hf.2.mono (fun k hk => ?_)⟩
  · convert (hf.1 i).indicator hI.nullMeasurableSet using 1
    funext k
    change I.indicator f k i = I.indicator (fun z => f z i) k
    by_cases hk : k ∈ I <;> simp [hk]
  · change Screen k (I.indicator f k)
    by_cases hm : k ∈ I
    · rwa [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      exact screen_zero k

private theorem calibrationNativeDilationTail {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    {f : Amp} (hf : Amplitude f) (m : ℕ) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    let u := R • dilate L f
    normAmp (u - calibrationNativeTruncatedLabel L u) ≤
      R * (L ^ (1 / 20 : ℝ))⁻¹ ^ m * normAmp (weightAmp (labelWeight m) f) := by
  intro u
  let B := L ^ (1 / 20 : ℝ)
  let Q := R * B⁻¹ ^ m
  let v := dilate L (weightAmp (labelWeight m) f)
  have hB : 0 < B := Real.rpow_pos_of_pos hL _
  have hQ : 0 ≤ Q := by positivity
  have hu : Amplitude u := amplitude_smul (R : ℂ) (dilate_valid hL hf)
  have hv : Amplitude v := dilate_valid hL hw
  have hNorm : normAmp ((Q : ℂ) • v) = Q * normAmp (weightAmp (labelWeight m) f) := by
    rw [← ampLp_norm (amplitude_smul _ hv), ampLp_smul _ hv, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hQ, ampLp_norm hv]
    simp only [v, normAmp, dilate_pair hL]
  rw [← hNorm]
  apply normAmp_le_of_component_le (amplitude_sub hu (calibrationNativeTruncatedLabel_valid L hu))
    (amplitude_smul _ hv)
  intro k i
  let I : Set Space3 := {k | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}
  change ‖u k i - I.indicator u k i‖ ≤ ‖((Q : ℂ) • v) k i‖
  by_cases hk : k ∈ I
  · rw [indicator_of_mem hk, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_notMem hk, Pi.zero_apply, sub_zero]
    have hBand : B ≤ ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      have hEq : B = L * L ^ (-(19 / 20) : ℝ) := by
        calc
          _ = L ^ ((1 : ℝ) + (-(19 / 20) : ℝ)) := by norm_num [B]
          _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hk) hL.le
    have hWeight : B ^ m ≤ labelWeight m (L • k) := by
      unfold labelWeight
      exact (pow_le_pow_left₀ hB.le (hBand.trans (by linarith)) m).trans
        (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
    have hBase : R ≤ Q * labelWeight m (L • k) := by
      have h := mul_le_mul_of_nonneg_left hWeight hQ
      have he : Q * B ^ m = R := by
        rw [show Q = R * B⁻¹ ^ m from rfl, mul_assoc, ← mul_pow, inv_mul_cancel₀ hB.ne',
          one_pow, mul_one]
      rwa [he] at h
    change ‖(R : ℂ) * ((L ^ (3 / 2 : ℝ) : ℝ) * f (L • k) i)‖ ≤
      ‖(Q : ℂ) * ((L ^ (3 / 2 : ℝ) : ℝ) * ((labelWeight m (L • k) : ℂ) * f (L • k) i))‖
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR, Real.norm_of_nonneg hQ,
      Real.norm_of_nonneg (show 0 ≤ labelWeight m (L • k) by unfold labelWeight; positivity)]
    calc
      _ ≤ (Q * labelWeight m (L • k)) * (‖L ^ (3 / 2 : ℝ)‖ * ‖f (L • k) i‖) :=
        mul_le_mul_of_nonneg_right hBase (by positivity)
      _ = _ := by ring

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {p : Prior}
  {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
  {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
  (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)

/-- The macroscopic labels of the exact calibration satisfy the rapid physical truncation
estimate under the comoving weighted label bounds. -/
theorem calibration_nativeLabelTails (R : ℝ) (hR : 0 < R) (hL : 0 < length c R) (m : ℕ)
    (hm : Amplitude (toAmp units (A.y a) + (R⁻¹ ^ 2) • (multiplier T.diff T.mass • T.velocity)))
    (hmW : Amplitude (weightAmp (labelWeight m)
      (toAmp units (A.y a) + (R⁻¹ ^ 2) • (multiplier T.diff T.mass • T.velocity))))
    (hf : Amplitude (toAmp units (A.y a)))
    (hfW : Amplitude (weightAmp (labelWeight m) (toAmp units (A.y a)))) :
    let L := length c R
    let u := calibrationReferenceLabel (c := c) R (A.y a)
    let v := u + calibrationMoveLabel T R
    let f := toAmp units (A.y a)
    let g := f + (R⁻¹ ^ 2) • (multiplier T.diff T.mass • T.velocity)
    normAmp (v - calibrationNativeTruncatedLabel L v) +
      normAmp (u - calibrationNativeTruncatedLabel L u) ≤
      R * (L ^ (1 / 20 : ℝ))⁻¹ ^ m * (normAmp (weightAmp (labelWeight m) g) +
        normAmp (weightAmp (labelWeight m) f)) := by
  intro L u v f g
  have he : v = R • dilate L g := by
    dsimp only [v, u, f, g, calibrationReferenceLabel, calibrationMoveLabel]
    rw [dilate_add_amp, smul_add]
    congr 1
    change dilate L (((R⁻¹ : ℝ) : ℂ) • (multiplier T.diff T.mass • T.velocity)) =
      (R : ℂ) • dilate L (((R⁻¹ ^ 2 : ℝ) : ℂ) • (multiplier T.diff T.mass • T.velocity))
    rw [dilate_smul_amp, dilate_smul_amp, smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [he, mul_add]
  exact add_le_add (calibrationNativeDilationTail hL hR.le hm m hmW)
    (calibrationNativeDilationTail hL hR.le hf m hfW)

/-- Only the macroscopic Weyl label is truncated. The selected ordinary
recentring still acts on the very same density columns. -/
def calibrationNativeTruncatedMoved (R : ℝ) (s₀ : Amp) : Unitary x.H x.H :=
  let L := length c R
  (x.F.D (dilate L s₀)).trans (E.W sectors basis (calibrationNativeTruncatedLabel L
    (calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R)))

/-- The fresh truncated preparation acts on the original Fock vacuum. -/
def calibrationNativeTruncatedFresh (R : ℝ) (y : Amp) : Unitary x.H x.H :=
  E.W sectors basis (calibrationNativeTruncatedLabel (length c R)
    (calibrationReferenceLabel (c := c) R y))

/-- The sum of the two native low-projection norms on the untruncated
calibrations, with the moved norm intrinsic to its normal state. -/
def calibrationNativeLowPrice (R : ℝ) (s₀ : Amp) (bₘ b𝒻 : ℝ) : ℝ :=
  let L := length c R
  let D := x.F.energy
  let Uₘ := calibrationMovedInput T E sectors basis R s₀
  let U𝒻 := calibrationFreshInput E sectors basis R (A.y a)
  Real.sqrt ((stateLaw (inFrame Uₘ (calibrationUnloaded T R s₀)) D).real (Iio (L * bₘ / 2))) +
    ‖D.P (Iio (L * b𝒻 / 2)) (U𝒻 x.F.o)‖

/-- Norm replacement by the native truncated word up to a constant phase
for each reading. The carrier norm is the physical square-summed norm. -/
def calibrationNativeTruncationError (R : ℝ) (s₀ : Amp) (ρ : State x.H) (γₘ γ𝒻 : ℂ) : ℝ :=
  let Uₘ := calibrationMovedInput T E sectors basis R s₀
  let U𝒻 := calibrationFreshInput E sectors basis R (A.y a)
  let Uₘ' := calibrationNativeTruncatedMoved T E sectors basis R s₀
  let U𝒻' := calibrationNativeTruncatedFresh E sectors basis R (A.y a)
  ‖amplify ℕ (unitaryOp Uₘ - γₘ • unitaryOp Uₘ') (densityColumns ρ)‖ +
    ‖U𝒻 x.F.o - γ𝒻 • U𝒻' x.F.o‖

private theorem cutWeyl_nativeTruncation_norm {H : Hilbert} (E : Shear c)
    (sectors : Sectors H) (basis : WhiteBasis) (L : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    ‖E.W sectors basis f v - E.W sectors basis (calibrationNativeTruncatedLabel L f) v‖ =
      ‖E.W sectors basis (f - calibrationNativeTruncatedLabel L f) v - v‖ := by
  let I : Set Space3 := {k | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}
  let a := calibrationNativeTruncatedLabel L f
  let b := f - a
  have hab : pairAmp a b = 0 := by
    unfold pairAmp
    rw [← integral_zero (μ := (volume : Measure Space3)) (G := ℂ)]
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by
      change (∑ i : Component, (starRingEnd ℂ) (I.indicator f k i) *
        (f k i - I.indicator f k i)) = 0
      by_cases hk : k ∈ I <;> simp [hk]
  have hCompose : E.W sectors basis a (E.W sectors basis b v) = E.W sectors basis f v := by
    rw [E.W_mul sectors basis (calibrationNativeTruncatedLabel_valid L hf)
      (amplitude_sub hf (calibrationNativeTruncatedLabel_valid L hf)),
      show ordinaryPhase a b = 1 by simp [ordinaryPhase, hab], one_smul,
      show a + b = f by dsimp only [b]; abel]
  change ‖E.W sectors basis f v - E.W sectors basis a v‖ = _
  rw [← hCompose, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The preparation error is exactly the small omitted Weyl letter acting
before the retained macroscopic letter. The cutoff gives disjoint label
supports, so the Weyl product contributes phase one. -/
theorem calibrationNativeTruncationError_eq_omittedWeyl
    (R : ℝ) (s₀ : Amp) (ρ : State x.H)
    (hm : Amplitude (calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R))
    (hf : Amplitude (calibrationReferenceLabel (c := c) R (A.y a))) :
    let L := length c R
    let g𝒻 := calibrationReferenceLabel (c := c) R (A.y a)
    let gₘ := g𝒻 + calibrationMoveLabel T R
    let tailₘ := E.W sectors basis (gₘ - calibrationNativeTruncatedLabel L gₘ)
    let tail𝒻 := E.W sectors basis (g𝒻 - calibrationNativeTruncatedLabel L g𝒻)
    let translated := inFrame (x.F.D (dilate L s₀)) ρ
    calibrationNativeTruncationError T E sectors basis R s₀ ρ 1 1 =
      ‖amplify ℕ (unitaryOp tailₘ - 1) (densityColumns translated)‖ +
        ‖tail𝒻 x.F.o - x.F.o‖ := by
  intro L g𝒻 gₘ tailₘ tail𝒻 translated
  unfold calibrationNativeTruncationError
  dsimp only
  rw [one_smul, one_smul]
  apply congrArg₂ (· + ·)
  · apply le_antisymm
    · apply lp.norm_mono (by norm_num)
      intro j
      exact (cutWeyl_nativeTruncation_norm E sectors basis L hm (translated.vec j)).le
    · apply lp.norm_mono (by norm_num)
      intro j
      exact (cutWeyl_nativeTruncation_norm E sectors basis L hm (translated.vec j)).ge
  · exact cutWeyl_nativeTruncation_norm E sectors basis L hf x.F.o

private theorem rawThird_nativeLow {H : Hilbert} (D : Spectrum H) {L b : ℝ}
    (hL : 0 < L) (hb : 0 < b) {u z : H.E}
    (h : Graph (D.mult fun e => ((e - L * b : ℝ) : ℂ) ^ 3) u z) :
    ‖D.P (Iio (L * b / 2)) u‖ ≤ ((2 / b) ^ 3 * L⁻¹ ^ 3) * ‖z‖ := by
  have hNorm := graphSmul (by fun_prop) h (((L⁻¹ : ℝ) : ℂ) ^ 3)
  have he : (((L⁻¹ : ℝ) : ℂ) ^ 3) • (fun e => ((e - L * b : ℝ) : ℂ) ^ 3) =
      (fun e => ((e / L - b : ℝ) : ℂ) ^ 3) := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_pow, ← Complex.ofReal_mul]
    congr 2
    rw [div_eq_inv_mul]
    field_simp
  rw [he] at hNorm
  have hLow := nativeLowProjection_le_centeredPower D u _ hL hb 3 hNorm
  simpa only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hL.le), mul_assoc] using hLow

private theorem nativeLowProjection_sq_eq_stateMass {H : Hilbert}
    (D : Spectrum H) (ρ : State H) {I : Set ℝ} (hI : MeasurableSet I) :
    ‖amplify ℕ (D.P I) (densityColumns ρ)‖ ^ 2 = (stateLaw ρ D).real I := by
  let V := amplify ℕ (D.P I) (densityColumns ρ)
  rw [← (idleSquare V).tsum_eq]
  unfold stateLaw
  rw [Measure.real, Measure.sum_apply _ hI, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun j => (D.mass (ρ.vec j) I hI).symm
  · intro j
    let _ := D.finite (ρ.vec j)
    exact measure_ne_top _ _

/-- The exact comparison word supplies the native low-energy price for the untruncated
installed inputs. A carrier with the same normal state can be used, without an ordinary
count projection. -/
theorem calibration_nativeLowPrice_of_truncatedThird
    (R : ℝ) (s₀ : Amp) (ρ : State x.H)
    (hSame : SameState (calibrationUnloaded T R s₀) ρ) {bₘ b𝒻 : ℝ}
    (hL : 0 < length c R) (hₘ : 0 < bₘ) (h𝒻 : 0 < b𝒻)
    {γₘ γ𝒻 : ℂ} (hγₘ : ‖γₘ‖ = 1) (hγ𝒻 : ‖γ𝒻‖ = 1)
    (zₘ : Idle x.H ℕ) (z𝒻 : x.H.E)
    (hCubeₘ : ∀ j, Graph (x.F.energy.mult fun e => ((e - length c R * bₘ : ℝ) : ℂ) ^ 3)
      (calibrationNativeTruncatedMoved T E sectors basis R s₀ (ρ.vec j)) (zₘ j))
    (hCube𝒻 : Graph (x.F.energy.mult fun e => ((e - length c R * b𝒻 : ℝ) : ℂ) ^ 3)
      (calibrationNativeTruncatedFresh E sectors basis R (A.y a) x.F.o) z𝒻) :
    calibrationNativeLowPrice T E sectors basis R s₀ bₘ b𝒻 ≤
      calibrationNativeTruncationError T E sectors basis R s₀ ρ γₘ γ𝒻 +
        (length c R)⁻¹ ^ 3 * ((2 / bₘ) ^ 3 * ‖zₘ‖ + (2 / b𝒻) ^ 3 * ‖z𝒻‖) := by
  let L := length c R
  let D := x.F.energy
  let Uₘ := calibrationMovedInput T E sectors basis R s₀
  let U𝒻 := calibrationFreshInput E sectors basis R (A.y a)
  let Uₘ' := calibrationNativeTruncatedMoved T E sectors basis R s₀
  let U𝒻' := calibrationNativeTruncatedFresh E sectors basis R (A.y a)
  let εₘ := ‖amplify ℕ (unitaryOp Uₘ - γₘ • unitaryOp Uₘ') (densityColumns ρ)‖
  let ε𝒻 := ‖U𝒻 x.F.o - γ𝒻 • U𝒻' x.F.o‖
  let M := D.P (Iio (L * bₘ / 2))
  let N := D.P (Iio (L * b𝒻 / 2))
  let uₘ := densityColumns (inFrame Uₘ ρ)
  let vₘ := densityColumns (inFrame Uₘ' ρ)
  have hTransport : stateLaw (inFrame Uₘ (calibrationUnloaded T R s₀)) D =
      stateLaw (inFrame Uₘ ρ) D := by
    apply sameLaw
    intro B
    rw [pushed, pushed, hSame]
  have hDiffₘ : ‖uₘ - γₘ • vₘ‖ = εₘ := rfl
  have hM₀ : ‖amplify ℕ M (uₘ - γₘ • vₘ)‖ ≤ εₘ := by
    rw [← hDiffₘ]
    simpa only [one_mul] using idleBound (c := 1) (by norm_num) (v := uₘ - γₘ • vₘ)
      (w := amplify ℕ M (uₘ - γₘ • vₘ)) (fun j => by
        rw [one_mul, amplifyApply]
        exact (fromSpectral D).contract measurableSet_Iio _)
  have hM₁ : ‖amplify ℕ M vₘ‖ ≤ ((2 / bₘ) ^ 3 * L⁻¹ ^ 3) * ‖zₘ‖ :=
    idleBound (by positivity) (fun j => rawThird_nativeLow D hL hₘ (hCubeₘ j))
  have hM : ‖amplify ℕ M uₘ‖ ≤ εₘ + ((2 / bₘ) ^ 3 * L⁻¹ ^ 3) * ‖zₘ‖ := by
    rw [← sub_add_cancel uₘ (γₘ • vₘ), map_add]
    have hPhase : ‖amplify ℕ M (γₘ • vₘ)‖ = ‖amplify ℕ M vₘ‖ := by
      rw [map_smul, norm_smul, hγₘ, one_mul]
    exact (norm_add_le _ _).trans (add_le_add hM₀ (hPhase ▸ hM₁))
  have hN : ‖N (U𝒻 x.F.o)‖ ≤ ε𝒻 + ((2 / b𝒻) ^ 3 * L⁻¹ ^ 3) * ‖z𝒻‖ := by
    rw [← sub_add_cancel (U𝒻 x.F.o) (γ𝒻 • U𝒻' x.F.o), map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((fromSpectral D).contract measurableSet_Iio _) (by
        rw [map_smul, norm_smul, hγ𝒻, one_mul]
        exact rawThird_nativeLow D hL h𝒻 hCube𝒻))
  change Real.sqrt ((stateLaw (inFrame Uₘ (calibrationUnloaded T R s₀)) D).real
    (Iio (L * bₘ / 2))) + ‖N (U𝒻 x.F.o)‖ ≤
      (εₘ + ε𝒻) + L⁻¹ ^ 3 * ((2 / bₘ) ^ 3 * ‖zₘ‖ + (2 / b𝒻) ^ 3 * ‖z𝒻‖)
  rw [hTransport, ← nativeLowProjection_sq_eq_stateMass D (inFrame Uₘ ρ) measurableSet_Iio,
    Real.sqrt_sq (norm_nonneg _)]
  exact (add_le_add hM hN).trans_eq (by ring)

/-- The third unnormalized power has scale `L^(39/20)`. With the stated norm replacement
and a common positive floor for the two centers, its contribution to the signed price is
`O(L^(-1/20))`. -/
theorem calibration_scaledNativeLowPrice_of_eqSeven
    (R : ℝ) (s₀ : Amp) (ρ : State x.H)
    (hSame : SameState (calibrationUnloaded T R s₀) ρ) {b₀ bₘ b𝒻 C : ℝ}
    (hL : 0 < length c R) (h₀ : 0 < b₀) (hₘ : b₀ ≤ bₘ) (h𝒻 : b₀ ≤ b𝒻)
    {γₘ γ𝒻 : ℂ} (hγₘ : ‖γₘ‖ = 1) (hγ𝒻 : ‖γ𝒻‖ = 1)
    (zₘ : Idle x.H ℕ) (z𝒻 : x.H.E)
    (hCubeₘ : ∀ j, Graph (x.F.energy.mult fun e => ((e - length c R * bₘ : ℝ) : ℂ) ^ 3)
      (calibrationNativeTruncatedMoved T E sectors basis R s₀ (ρ.vec j)) (zₘ j))
    (hCube𝒻 : Graph (x.F.energy.mult fun e => ((e - length c R * b𝒻 : ℝ) : ℂ) ^ 3)
      (calibrationNativeTruncatedFresh E sectors basis R (A.y a) x.F.o) z𝒻)
    (hCube : ‖zₘ‖ + ‖z𝒻‖ ≤ C * (length c R) ^ (39 / 20 : ℝ))
    (hTail : calibrationNativeTruncationError T E sectors basis R s₀ ρ γₘ γ𝒻 ≤
      C * (length c R)⁻¹ ^ 2) :
    let L := length c R
    L * calibrationNativeLowPrice T E sectors basis R s₀ bₘ b𝒻 ≤
      C * L⁻¹ + ((2 / b₀) ^ 3 * C) * L ^ (-(1 / 20) : ℝ) := by
  intro L
  have hL' : 0 < L := hL
  have hU := calibration_nativeLowPrice_of_truncatedThird T E sectors basis R s₀ ρ hSame
    hL (h₀.trans_le hₘ) (h₀.trans_le h𝒻) hγₘ hγ𝒻 zₘ z𝒻 hCubeₘ hCube𝒻
  have hCenter {b : ℝ} (hb : b₀ ≤ b) : (2 / b) ^ 3 ≤ (2 / b₀) ^ 3 :=
    pow_le_pow_left₀ (by positivity [h₀.trans_le hb]) (div_le_div_of_nonneg_left (by norm_num) h₀ hb) 3
  have hPrice : (2 / bₘ) ^ 3 * ‖zₘ‖ + (2 / b𝒻) ^ 3 * ‖z𝒻‖ ≤
      (2 / b₀) ^ 3 * (C * L ^ (39 / 20 : ℝ)) := by
    calc
      _ ≤ (2 / b₀) ^ 3 * ‖zₘ‖ + (2 / b₀) ^ 3 * ‖z𝒻‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hCenter hₘ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hCenter h𝒻) (norm_nonneg _))
      _ = (2 / b₀) ^ 3 * (‖zₘ‖ + ‖z𝒻‖) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hCube (by positivity)
  have hPower : L * L⁻¹ ^ 3 * L ^ (39 / 20 : ℝ) = L ^ (-(1 / 20) : ℝ) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (-3 : ℝ) * L ^ (39 / 20 : ℝ) := by
        rw [Real.rpow_one, Real.rpow_neg hL'.le]
        norm_num [inv_pow]
      _ = _ := by rw [← Real.rpow_add hL', ← Real.rpow_add hL']; norm_num
  have hInv : L * L⁻¹ ^ 2 = L⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hL'.ne', one_mul]
  calc
    _ ≤ L * (C * L⁻¹ ^ 2 + L⁻¹ ^ 3 * ((2 / b₀) ^ 3 * (C * L ^ (39 / 20 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hU.trans (add_le_add hTail
        (mul_le_mul_of_nonneg_left hPrice (by positivity)))) hL'.le
    _ = C * (L * L⁻¹ ^ 2) + ((2 / b₀) ^ 3 * C) * (L * L⁻¹ ^ 3 * L ^ (39 / 20 : ℝ)) := by ring
    _ = _ := by rw [hPower, hInv]

end QG.Scalar.Geometry
