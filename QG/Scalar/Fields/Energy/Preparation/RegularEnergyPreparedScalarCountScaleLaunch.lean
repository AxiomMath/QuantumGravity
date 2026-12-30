import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarCountScale
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Boson.Motion

/-! The installed reference supplies a positive occupation at the
scheduled launch and the applied-window test includes that column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Spectral
open QG.Scalar.Geometry (energy_amp_ae)
open QG.Scalar.Geometry.NativeFractionWindowScale (appliedWindow_empty_count residualBall_vacuum)
open QG.Scalar.Geometry.NativeCountLaw QG.Scalar.Geometry.NativePoissonTail

open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ} {s : Schedule}
variable {a : QG.Canonical.BH.Pair J}

private theorem count_launch_dilation_pos {R : ℝ} (hR : 0 < R) : 0 < length c R :=
  mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))

/-- At the installed launch mark the ordinary amplitude is valid and
has strictly positive physical norm. -/
theorem regularCountWindow_launch_initial (a : QG.Canonical.BH.Pair J) (i : Bool) :
    Amplitude (initial (a.ref i) 8) ∧ 0 < normAmp (initial (a.ref i) 8) := by
  let A := (a.ref i).evolution
  let y := launchData (a.ref i) 8
  have hy : Amplitude (toAmp units y) := (A.lift (A.launch 8)).2.2.1
  have hDate : A.launch 8 ≤ A.launch 4 :=
    (A.ordered (by norm_num) (by norm_num) (by norm_num : (4 : ℝ) < 8)).le
  have he : (1 : ℝ) / 8 ≤ e₀ y := (A.placed _ hDate).1
  refine ⟨hy, ?_⟩
  change 0 < normAmp (toAmp units y)
  rw [← ampLp_norm hy, norm_pos_iff]
  intro h
  have hA := frameRep_ampLp hy
  rw [h] at hA
  have h0 : toAmp units y =ᵐ[volume] (0 : Amp) :=
    hA.symm.trans realFrame_rep_zero
  have hY : y =ᵐ[volume] (0 : Amp) := by
    filter_upwards [h0, energy_amp_ae y] with k hk hky
    rw [← hky]
    simp [toEnergy, weightedAmp, hk]
  have hNorm : normAmp y = normAmp 0 := by
    rw [normAmp, normAmp, realFrame_pair_congr hY hY]
  rw [e₀, hNorm, normAmp_zero] at he
  norm_num at he

private theorem count_launch_displacement_valid (p : FittedPath s a) (i : Bool)
    {R : ℝ} (hR : 0 < R) :
    Amplitude (R • dilate (length c R) (toAmp units (p.z i R 0))) := by
  rw [p.start]
  exact amplitude_smul (R : ℂ)
    (dilate_valid (count_launch_dilation_pos hR) (regularCountWindow_launch_initial a i).1)

/-- The count mean of the actual launch displacement at radius R is
quadratic in R, with the coefficient fixed by the installed reference. -/
theorem regularCountWindow_launch_mean (x : Realized c) (p : FittedPath s a) (i : Bool)
    {R : ℝ} (hR : 0 < R) :
    let u := x.F.D (R • dilate (length c R) (toAmp units (p.z i R 0))) x.F.o
    rawMean x.F.number u = R ^ 2 * normAmp (initial (a.ref i) 8) ^ 2 := by
  let z := R • dilate (length c R) (toAmp units (p.z i R 0))
  have hz : Amplitude z := count_launch_displacement_valid p i hR
  have hLaw := coherent_count_law x.F hz
  have hRate : rawMean x.F.number (x.F.D z x.F.o) = (countRate z : ℝ) := by
    unfold rawMean ScalarModel.firstMoment
    rw [hLaw]
    exact poisson_count_mean (countRate z)
  have hL : 0 < length c R := count_launch_dilation_pos hR
  have hNorm :
      normAmp z = R * normAmp (initial (a.ref i) 8) := by
    dsimp only [z]
    rw [p.start]
    change normAmp (R • dilate (length c R) (initial (a.ref i) 8)) = _
    rw [normAmp_smul_real (dilate_valid hL (regularCountWindow_launch_initial a i).1)
      hR.le, normAmp_dilate hL]
  change rawMean x.F.number (x.F.D z x.F.o) = _
  rw [hRate]
  change normAmp z ^ 2 = _
  rw [hNorm, mul_pow]

private theorem count_dilate_real_smul (L k : ℝ) (y : Amp) :
    dilate L (k • y) = k • dilate L y := by
  funext q i
  simp only [dilate, Pi.smul_apply, Complex.real_smul, mul_left_comm]

/-- The canonical native rescaling by R/r_j gives exactly the physical
displacement used on the vacuum in the empty-product test. -/
theorem regularCountWindow_native_eq_displacement (x : Realized c) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (y : Amp) :
    nativeVector (x := x) j (native R j y) =
      x.F.D (R • dilate (length c R) (toAmp units y)) x.F.o := by
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) := count_launch_dilation_pos hr
  have hRatio : 0 < R / r j := div_pos hR hr
  have hLength : length c (r j) * (R / r j) = length c R := by
    unfold length
    field_simp
  have hScale : r j * (R / r j) = R := by field_simp
  rw [nativeVector, native, count_dilate_real_smul, smul_smul,
    dilate_compose hL hRatio, hLength, hScale]

/-- Every active stage has a strictly positive scaled occupation bound
on its native launch column, with the same coefficient for all dates j. -/
theorem regularCountWindow_launch_native_mean_lower (x : Realized c) (p : FittedPath s a)
    (i : Bool) :
    let α := normAmp (initial (a.ref i) 8) ^ 2 / 16
    0 < α ∧ ∀ R j, active R j →
      α * (r j) ^ 2 ≤ rawMean x.F.number (nativeVector (x := x) j (native R j (p.z i R 0))) := by
  intro α
  have hq : 0 < normAmp (initial (a.ref i) 8) := (regularCountWindow_launch_initial a i).2
  refine ⟨by dsimp [α]; positivity, ?_⟩
  intro R j hActive
  have hr : 0 < r j := by unfold r; positivity
  have hR : 0 < R := by linarith [hActive.2]
  rw [regularCountWindow_native_eq_displacement x hR, regularCountWindow_launch_mean x p i hR]
  have hSq : (r j) ^ 2 ≤ (4 * R) ^ 2 := pow_le_pow_left₀ hr.le hActive.2 2
  have hMul := mul_le_mul_of_nonneg_right hSq (sq_nonneg (normAmp (initial (a.ref i) 8)))
  dsimp [α]
  nlinarith only [hMul]

/-- The scheduled launch tests the native column at the quadratic count scale. -/
theorem regularCountWindow_launch_applied (d : Canonical.BH.HighClock x f J)
    (p : FittedPath d.s a) (i : Bool) {R ε : ℝ} (hR : 0 < R) {j q m : ℕ}
    (hActive : active R j) (hApplied : appliedWindow d R (p.z i R 0) j q m ε) :
    let u := nativeVector (x := x) j (native R j (p.z i R 0))
    ‖d.data.windows.counts.window x.F.number j ((r j) ^ 2) u - u‖ ≤ ε := by
  rw [regularCountWindow_native_eq_displacement x hR]
  exact appliedWindow_empty_count d hApplied (residualBall_vacuum x R q) hActive

end QG.Scalar.Fields
