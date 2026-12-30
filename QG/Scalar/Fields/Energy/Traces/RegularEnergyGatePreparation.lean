import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedLabelCollar
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCharts

/-! The full Fourier preparation on the positive scale intervals of the energy gate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open QG.Canonical.ClockMargins (referencePath)
open NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private energy_translate native_sub from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private regularEnergy_translate_sub regularEnergy_translate_cancel
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private dilatedEnergy_eq_weighted dilatedEnergy_sub dilatedEnergy_inv
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private compactScale_pos compactScale_inv compactScale_fourier_loss
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private native_project_sub from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private amplitude_congr smoothEnergy_congr xWeight_congr xNorm_congr
  from QG.Scalar.Geometry.Spacetime.Restart
open private taperedDilatedEnergy_energy_le fixedAnnulusRate_nonneg
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem energy_native_translate_ae {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp) (x : Space3) :
    toEnergy units (DS.translate x (native R j y)) =ᵐ[volume]
      DS.translate x (dilatedEnergy (R / r j) y) := by
  rw [energy_translate, dilatedEnergy_eq_weighted (div_pos hR (by unfold r; positivity))]
  exact (toEnergy_native_ae hR j y).mono fun k hk => by simp only [DS.translate, hk]

/-- The rapid fitted energy error survives the native mesh on the actual
fitted path at every positive scale. The only dilation cost is the
Fourier weight of the original native change of variables. -/
theorem fittedPath_native_projected_energy_error_of_pos {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (F : FittedPath s a) (i : Bool) (m n : ℕ) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, ∀ x : Space3,
      let L := R / r j
      let v := nativeRadialPhysicalProject s j (DS.translate x (native R j (F.z i R t)))
      let w := nativeRadialPhysicalProject s j (DS.translate x (native R j (referencePath a i t)))
      X m (toEnergy units (v - w)) ∧ xNorm m (toEnergy units (v - w)) ≤
        (2 * 4 ^ m) * (Real.sqrt L * (max 1 L⁻¹) ^ m) * (R ^ n)⁻¹ := by
  filter_upwards [F.follows i, F.accuracy i m n, eventually_gt_atTop (0 : ℝ)]
    with R hFollows hAccuracy hR t ht j x L v w
  let z := F.z i R t
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  let y := referencePath a i t
  let f := DS.translate x (native R j (z - y))
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  have hz := NativePlaneLocality.amplitude_native hR j (hFollows t ht).2.1
  have hy : Amplitude (native R j y) := NativePlaneLocality.amplitude_native hR j (A.lift T).2.2.1
  have hfEq : f = DS.translate x (native R j z) - DS.translate x (native R j y) := by
    dsimp only [f]
    rw [native_sub R, regularEnergy_translate_sub]
  have hf : Amplitude f :=
    hfEq.symm ▸ amplitude_sub (amplitude_translated hz x) (amplitude_translated hy x)
  have hD := dilatedEnergy_X_of_pos hL
    (x_sub ((hFollows t ht).1 m) ((A.lift T).2.1 m))
  have hEnergy := energy_native_translate_ae hR j (z - y) x
  have hX : X m (toEnergy units f) :=
    (amplitude_congr (xWeight_congr hEnergy)).mpr (X_translate hD.1 x)
  have hNorm : xNorm m (toEnergy units f) ≤
      (Real.sqrt L * (max 1 L⁻¹) ^ m) * (R ^ n)⁻¹ := by
    rw [xNorm_congr hEnergy, xNorm_translate]
    exact hD.2.trans (mul_le_mul_of_nonneg_left (hAccuracy t ht) (by positivity))
  have hDiff : v - w = nativeRadialPhysicalProject s j f := by
    rw [hfEq, native_project_sub s j (amplitude_translated hz x) (amplitude_translated hy x)]
  rw [hDiff]
  obtain ⟨hProjectedX, hProjectedNorm⟩ := nativeRadialPhysicalProject_toEnergy_le s j m hf hX
  exact ⟨hProjectedX, hProjectedNorm.trans
    ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring))⟩

private theorem regularEnergyAnnularShift_native_reference_zero_of_pos (A : QG.Canonical.BH.Continuation g J)
    (t R : ℝ) (j : ℕ) (hR : 0 < R) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (x : Space3) :
    regularEnergyAnnularShift D (DS.translate x (native R j (A.y t))) =ᵐ[volume] 0 := by
  let L := R / r j
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  let z := native R j (A.y t)
  have hz : Amplitude z := NativePlaneLocality.amplitude_native hR j (A.lift t).2.2.1
  have hs : ScalarOnly z := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hL.ne').ae (A.lift t).1] with k hk
    intro i l
    have he : A.y t ((R / r j) • k) (tt i l) = 0 := hk i l
    simp [z, native, dilate, toAmp, weightedAmp, he]
  obtain ⟨w, _, _, hrad, _, hw⟩ := continuation_scalar_fourier_representative A t
  let e := axis (0 : Axis)
  have he : ‖e‖ = 1 := by simp [e, axis, EuclideanSpace.single, PiLp.norm_single]
  let f (ρ : ℝ) : ℂ := (L * L ^ (3/2 : ℝ)) • w ((L * ρ) • e) sc
  apply regularEnergyAnnularShift_translated_radial_eq_zero D hlo hhi hz hs f _ x
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    hL.ne').ae hw] with k hk
  change w (L • k) sc = toAmp units (A.y t) (L • k) sc at hk
  have hn : ‖L • k‖ = ‖(L * ‖k‖) • e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hL.le (norm_nonneg k)), he, mul_one]
  change L • (L ^ (3/2 : ℝ) • toAmp units (A.y t) (L • k) sc) = f ‖k‖
  rw [← hk, hrad _ _ hn, smul_smul]

private theorem regularEnergyPrepared_native_reference_bounds (A : QG.Canonical.BH.Continuation g J)
    (t R : ℝ) (j : ℕ) (hR : 0 < R) {H : ℝ} (hH : 1 ≤ H) (x : Space3)
    (hL : R / r j ∈ Icc H⁻¹ H) :
    let w := DS.translate x (native R j (A.y t))
    Amplitude w ∧ SmoothEnergy (toEnergy units w) ∧
      ∀ m, xNorm m (toEnergy units w) ≤
        (Real.sqrt H * H ^ m) * xNorm m (A.y t) := by
  intro w
  have hEnergy := energy_native_translate_ae hR j (A.y t) x
  have hD (m : ℕ) := dilatedEnergy_X_of_pos (compactScale_pos hH hL) ((A.lift t).2.1 m)
  refine ⟨amplitude_translated (NativePlaneLocality.amplitude_native hR j (A.lift t).2.2.1) x,
    (smoothEnergy_congr hEnergy).mpr (smoothEnergy_translate (fun m => (hD m).1) x), fun m => ?_⟩
  rw [xNorm_congr hEnergy, xNorm_translate]
  exact (hD m).2.trans
    (mul_le_mul_of_nonneg_right (compactScale_fourier_loss hH hL m) (xNorm_nonneg _ _))

/-- The positive-scale chart on the literal prepared native coefficient
argument. A scalar reference pays no inverse shear at the centre. The
explicit Fourier preparation budget depends on the depthwise scale cap,
the fixed annulus, and reference orders six and seven. -/
theorem regularEnergyPrepared_gate_recentered_energy_error (A : QG.Canonical.BH.Continuation g J)
    (t R : ℝ) {s : Schedule} {j : ℕ} (hR : 0 < R) (S : Stage s j)
    {H lo hi : ℝ} (hH : 1 ≤ H) (hL : R / r j ∈ Icc H⁻¹ H)
    (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (x : Space3) {v : Amp} (hv : Amplitude v) :
    let L := R / r j
    let w := DS.translate x (native R j (A.y t))
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let e := xNorm 6 (toEnergy units (v - w))
    let B (m : ℕ) := Real.sqrt H * H ^ m
    let N := B 6 * xNorm 6 (A.y t)
    X 6 (toEnergy units (v - w)) →
    xNorm 6 (DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹ (prepare v)) - A.y t) ≤
      B 6 * ((2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (e + 2 * N)) * e +
        (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (B 7 * xNorm 7 (A.y t)))) := by
  intro L w prepare e B N hGap
  have hLi : 0 < L⁻¹ := inv_pos.mpr (compactScale_pos hH hL)
  obtain ⟨hw, hW, hNorm⟩ := regularEnergyPrepared_native_reference_bounds A t R j hR hH x hL
  have hZero := regularEnergyAnnularShift_native_reference_zero_of_pos A t R j hR D hlo hhi x
  have hOne (u : Amp) : dilatedEnergy 1 u = u := by
    funext k i
    simp [dilatedEnergy]
  have hp : SmoothEnergy (prepare v) := by
    simpa only [hOne] using regularEnergyAnnularInverse_smoothEnergy_of_pos S D
      (L := 1) (by norm_num) hv
  have hPrice := regularEnergyPrepared_xNorm_le_energy_errors S D hlo
    (L := 1) (by norm_num) hv hw hW hGap hZero
  simp only [hOne] at hPrice
  have hD := (dilatedEnergy_X_of_pos hLi (x_sub (hp 6) (hW 6))).2
  have hLoss : Real.sqrt L⁻¹ * (max 1 (L⁻¹)⁻¹) ^ (6 : ℕ) ≤ B 6 :=
    compactScale_fourier_loss hH (compactScale_inv hH hL) 6
  have hEnergy := energy_native_translate_ae hR j (A.y t) x
  have hReference : dilatedEnergy L⁻¹ (toEnergy units w) =ᵐ[volume]
      DS.translate (L⁻¹ • x) (A.y t) := by
    have hComm : dilatedEnergy L⁻¹ (DS.translate x (dilatedEnergy L (A.y t))) =
        DS.translate (L⁻¹ • x) (dilatedEnergy L⁻¹ (dilatedEnergy L (A.y t))) := by
      funext k i
      have hPhase : ⟪L⁻¹ • k, x⟫_ℝ = ⟪k, L⁻¹ • x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      simp only [dilatedEnergy, DS.translate, hPhase, Pi.smul_apply, smul_eq_mul]
      ring
    have hBack : dilatedEnergy L⁻¹ (dilatedEnergy L (A.y t)) = A.y t := by
      simpa only [inv_inv] using dilatedEnergy_inv hLi (A.y t)
    rw [← show dilatedEnergy L⁻¹ (DS.translate x (dilatedEnergy L (A.y t))) =
      DS.translate (L⁻¹ • x) (A.y t) from hComm.trans (congrArg _ hBack)]
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hLi.ne').ae hEnergy] with k hk
    funext i
    simp only [dilatedEnergy]
    change (↑L⁻¹ : ℂ) ^ 2 * toEnergy units (DS.translate x (native R j (A.y t))) (L⁻¹ • k) i =
      (↑L⁻¹ : ℂ) ^ 2 * DS.translate x (dilatedEnergy (R / r j) (A.y t)) (L⁻¹ • k) i
    rw [hk]
  rw [dilatedEnergy_sub] at hD
  rw [xNorm_congr (EventuallyEq.rfl.sub hReference)] at hD
  have hEq : DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹ (prepare v)) - A.y t =
      DS.translate (-(L⁻¹ • x))
        (dilatedEnergy L⁻¹ (prepare v) - DS.translate (L⁻¹ • x) (A.y t)) := by
    rw [regularEnergy_translate_sub]
    rw [show DS.translate (-(L⁻¹ • x)) (DS.translate (L⁻¹ • x) (A.y t)) = A.y t by
      simpa only [neg_neg] using regularEnergy_translate_cancel (-(L⁻¹ • x)) (A.y t)]
  rw [hEq, xNorm_translate]
  refine hD.trans ((mul_le_mul_of_nonneg_right hLoss (xNorm_nonneg _ _)).trans ?_)
  have hB : 0 ≤ B 6 := by dsimp only [B]; positivity
  apply mul_le_mul_of_nonneg_left _ hB
  refine hPrice.trans ?_
  have hRate := fixedAnnulusRate_nonneg D 6
  have hb : 0 < s.band j := (s.slow _ (by simp)).2.2 j
  have he : 0 ≤ e := xNorm_nonneg _ _
  gcongr
  · exact hNorm 6
  · exact hNorm 7

end QG.Scalar.Fields
