import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsNativeMargin
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation

/-! The full prepared entrance error in the native Fourier energy norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule active r units)

open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergyPrepared_taper_error from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError
open private scalarOnly_native from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsNativeMargin
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_congr smoothEnergy_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private regularEnergy_translate_sub regularEnergy_translate_cancel
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1200000

private theorem annular_amplitude_of_energy {lo hi : ℝ} (hlo : 0 < lo)
    {m : ℕ} {z : Amp} (hz : X m (toEnergy units z)) :
    let B := regularEnergyAnnularBand lo hi
    Amplitude (B.indicator z) ∧
      normAmp (B.indicator z) ≤ (Real.sqrt (units.hbar * lo))⁻¹ * xNorm m (toEnergy units z) := by
  intro B
  let W := B.indicator fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹
  have hB : MeasurableSet B := measurableSet_Icc.preimage measurable_norm
  have hW : Measurable W :=
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).measurable.inv).indicator hB
  have hK : 0 ≤ (Real.sqrt (units.hbar * lo))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBound (k : Space3) : |W k| ≤ (Real.sqrt (units.hbar * lo))⁻¹ * bracket k ^ m := by
    have hb : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    by_cases hk : k ∈ B
    · have hkl : lo ≤ ‖k‖ := (show ‖k‖ ∈ Icc lo hi from hk).1
      rw [show W k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact ((inv_le_inv₀ (Real.sqrt_pos.2 (mul_pos units.quantum (hlo.trans_le hkl)))
        (Real.sqrt_pos.2 (mul_pos units.quantum hlo))).2
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkl units.quantum.le))).trans
        (le_mul_of_one_le_right hK (one_le_pow₀ hb))
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact mul_nonneg hK (pow_nonneg (zero_le_one.trans hb) _)
  have he : weightedAmp (toEnergy units z) W = B.indicator z := by
    funext k
    by_cases hk : k ∈ B
    · have hkl : lo ≤ ‖k‖ := (show ‖k‖ ∈ Icc lo hi from hk).1
      have hRoot : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos units.quantum (hlo.trans_le hkl))).ne'
      simp only [weightedAmp, toEnergy, W, indicator_of_mem hk, smul_smul,
        inv_mul_cancel₀ hRoot, one_smul]
    · simp only [weightedAmp, W, indicator_of_notMem hk, zero_smul]
  rw [← he]
  exact weighted_amplitude_of_X hz hW hBound

private theorem taperedDilatedEnergy_energy_le {s : Schedule} {j m : ℕ}
    (S : Stage s j) {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {v : Amp} (hv : X m (toEnergy units v)) :
    X m (taperedDilatedEnergy S L v) ∧
      xNorm m (taperedDilatedEnergy S L v) ≤ 2 * 4 ^ m * xNorm m (toEnergy units v) := by
  let W (k : Space3) := bracket k ^ m * S.taper ‖k‖
  have hTaper : Continuous S.taper := by
    have h : Continuous (fun r => 1 - (1 - S.taper r)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hW : Measurable W := by unfold W bracket; fun_prop
  have hBound (k : Space3) : |W k| ≤ 1 * bracket k ^ m := by
    have hb : 0 ≤ bracket k ^ m := pow_nonneg (Real.sqrt_nonneg _) _
    have ht := taper_interval S ‖k‖
    rw [abs_of_nonneg (mul_nonneg hb ht.1), one_mul]
    exact mul_le_of_le_one_right hb ht.2
  have he : xWeight m (toEnergy units (weightedAmp v fun k => S.taper ‖k‖)) =
      weightedAmp (toEnergy units v) W := by
    funext k
    simp only [xWeight, toEnergy, weightedAmp, W, smul_smul]
    congr 1
    ring
  obtain ⟨hV, hNorm⟩ : X m (toEnergy units (weightedAmp v fun k => S.taper ‖k‖)) ∧
      xNorm m (toEnergy units (weightedAmp v fun k => S.taper ‖k‖)) ≤ xNorm m (toEnergy units v) := by
    simpa only [X, xNorm, he, one_mul] using weighted_amplitude_of_X hv hW hBound
  obtain ⟨hD, hDNorm⟩ := dilatedEnergy_X_active hL hV
  exact ⟨hD, hDNorm.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))⟩

/-- The fixed annulus price uses its lower radius for the two inputs and
its upper radius for the output, in the full Fourier Lebesgue norms. -/
def regularEnergyPreparedFixedAnnulusRate {lo hi : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (m : ℕ) : ℝ :=
  (2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi))) *
    ((12 / units.hbar) * ‖D.form‖) * ((Real.sqrt (units.hbar * lo))⁻¹) ^ 2

private theorem fixedAnnulusRate_nonneg {lo hi : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (m : ℕ) :
    0 ≤ regularEnergyPreparedFixedAnnulusRate D m := by
  unfold regularEnergyPreparedFixedAnnulusRate
  positivity [units.quantum]

/-- The full input error is measured before preparation in energy units.
Only the taper tail carries an inverse bandwidth factor. The Lipschitz
cost depends on the fixed annulus and the energy norm of the reference. -/
theorem regularEnergyPrepared_xNorm_le_energy_errors {s : Schedule} {j m : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hL : L ∈ Icc (1 / 4 : ℝ) 4) {v w : Amp}
    (hv : Amplitude v) (hw : Amplitude w) (hW : SmoothEnergy (toEnergy units w))
    (hGap : X m (toEnergy units (v - w)))
    (hZero : regularEnergyAnnularShift D w =ᵐ[volume] 0) :
    let e := xNorm m (toEnergy units (v - w))
    let N := xNorm m (toEnergy units w)
    let y := dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) v)
    xNorm m (y - dilatedEnergy L (toEnergy units w)) ≤
      (2 * 4 ^ m + regularEnergyPreparedFixedAnnulusRate D m * (e + 2 * N)) * e +
        (2 * 4 ^ m) * ((2 / s.band j) * xNorm (m + 1) (toEnergy units w)) := by
  intro e N y
  let B := regularEnergyAnnularBand lo hi
  let M := (Real.sqrt (units.hbar * lo))⁻¹
  let H := 2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi))
  let C := (12 / units.hbar) * ‖D.form‖
  let T := taperedDilatedEnergy S L
  let f := regularEnergyAnnularShift D v
  have hM : 0 ≤ M := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [units.quantum]
  have hEnergyAdd : toEnergy units (v - w) + toEnergy units w = toEnergy units v := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub, sub_add_cancel]
  have hvE : X m (toEnergy units v) := hEnergyAdd ▸ x_add hGap (hW m)
  have hvN : xNorm m (toEnergy units v) ≤ e + N :=
    hEnergyAdd ▸ xNorm_add_le hGap (hW m)
  obtain ⟨hvB, hvBN⟩ := annular_amplitude_of_energy (hi := hi) hlo hvE
  obtain ⟨hwB, hwBN⟩ := annular_amplitude_of_energy (hi := hi) hlo (hW m)
  have hMaskSub : B.indicator v - B.indicator w = B.indicator (v - w) := by
    funext k
    by_cases hk : k ∈ B <;> simp [hk, Pi.sub_apply]
  have hGapB : normAmp (B.indicator v - B.indicator w) ≤ M * e := by
    rw [hMaskSub]
    exact (annular_amplitude_of_energy (hi := hi) hlo hGap).2
  have hBsum : normAmp (B.indicator v) + normAmp (B.indicator w) ≤ M * (e + 2 * N) := by
    calc
      _ ≤ M * (e + N) + M * N :=
        add_le_add (hvBN.trans (mul_le_mul_of_nonneg_left hvN hM)) hwBN
      _ = _ := by ring
  have hShift : normAmp f ≤ C * (M * (e + 2 * N)) * (M * e) := by
    have hLip := regularEnergyPrepared_annularShift_lipschitz D hvB hwB
    have hShiftEq : f - regularEnergyAnnularShift D w =ᵐ[volume] f := by
      simpa only [sub_zero] using (show f =ᵐ[volume] f from EventuallyEq.rfl).sub hZero
    rw [← regularEnergyAnnularShift_restrict D hv, ← regularEnergyAnnularShift_restrict D hw,
      normAmp_congr hShiftEq] at hLip
    have hInput : 0 ≤ e + 2 * N :=
      add_nonneg (xNorm_nonneg _ _) (mul_nonneg (by norm_num) (xNorm_nonneg _ _))
    exact hLip.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBsum hC) hGapB (Real.sqrt_nonneg _)
      (mul_nonneg hC (mul_nonneg hM hInput)))
  have he : y - dilatedEnergy L (toEnergy units w) =
      (T (v - w) - T f) + (T w - dilatedEnergy L (toEnergy units w)) := by
    change T (v - f) - dilatedEnergy L (toEnergy units w) = _
    simp only [map_sub]
    abel
  rw [he]
  obtain ⟨hV, hVNorm⟩ := taperedDilatedEnergy_energy_le S hL hGap
  obtain ⟨hF, hFNorm⟩ := regularEnergyPrepared_annularShift_xNorm_le S D hL m v
  obtain ⟨hTail, hTailNorm⟩ := regularEnergyPrepared_taper_error (m := m) S (hW (m + 1))
  obtain ⟨hTailD, hTailDNorm⟩ := dilatedEnergy_X_active hL hTail
  rw [dilatedEnergy_sub] at hTailD hTailDNorm
  have hMain : xNorm m (T (v - w) - T f) ≤
      (2 * 4 ^ m + regularEnergyPreparedFixedAnnulusRate D m * (e + 2 * N)) * e := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    refine (xNorm_add_le hV (x_smul (-1 : ℝ) hF)).trans ?_
    rw [xNorm_smul (-1 : ℝ) hF, abs_neg, abs_one, one_mul]
    exact (add_le_add hVNorm (hFNorm.trans (mul_le_mul_of_nonneg_left hShift hH))).trans_eq
      (by dsimp only [regularEnergyPreparedFixedAnnulusRate, H, C, M]; ring)
  exact (xNorm_add_le (x_sub hV hF) hTailD).trans
    (add_le_add hMain (hTailDNorm.trans (mul_le_mul_of_nonneg_left hTailNorm (by positivity))))

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem regularEnergyPrepared_native_reference_norm (A : Continuation g J)
    (t R : ℝ) (j : ℕ) (hR : active R j) (a : Space3) :
    let w := DS.translate a (native R j (A.y t))
    Amplitude w ∧ SmoothEnergy (toEnergy units w) ∧
      ∀ m, xNorm m (toEnergy units w) ≤ 2 * 4 ^ m * xNorm m (A.y t) := by
  intro w
  let z := native R j (A.y t)
  obtain ⟨hz, hScalarSmooth, hScalarNorm⟩ := continuation_active_native_fourier A t R j hR
  have hw : Amplitude w := amplitude_translated hz a
  have hScalar : scalar z =ᵐ[volume] z := by
    filter_upwards [scalarOnly_native A t R j hR] with k hk
    funext i
    rcases i with ⟨i, l⟩ | ⟨⟩
    · exact (hk i l).symm
    · rfl
  have hEnergy : toEnergy units (scalar z) =ᵐ[volume] toEnergy units z :=
    hScalar.mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
  have hComm : toEnergy units w = DS.translate a (toEnergy units z) := by
    funext k i
    simp only [w, z, toEnergy, weightedAmp, DS.translate, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
    ring
  have hW : SmoothEnergy (toEnergy units w) :=
    hComm.symm ▸ smoothEnergy_translate ((smoothEnergy_congr hEnergy).mp hScalarSmooth) a
  have hNorm (m : ℕ) : xNorm m (toEnergy units w) ≤ 2 * 4 ^ m * xNorm m (A.y t) := by
    rw [hComm, xNorm_translate, ← xNorm_congr hEnergy]
    exact hScalarNorm m
  exact ⟨hw, hW, hNorm⟩

/-- The exact native inverse shear, taper, inverse dilation and fixed
recentering enter the selected physical order-six chart whenever the
displayed full Fourier error budget is strictly below its radius. -/
theorem regularEnergyPrepared_native_recentered_energy_error (A : Continuation g J)
    (t R : ℝ) {s : Schedule} {j : ℕ} (hR : active R j) (S : Stage s j)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (a : Space3) {v : Amp} (hv : Amplitude v) :
    let L := R / r j
    let w := DS.translate a (native R j (A.y t))
    let y := dilatedEnergy L⁻¹ (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) v)
    X 6 (toEnergy units (v - w)) →
    let e := xNorm 6 (toEnergy units (v - w))
    let N := 2 * 4 ^ (6 : ℕ) * xNorm 6 (A.y t)
    xNorm 6 (DS.translate (-(L⁻¹ • a)) y - A.y t) ≤
      (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (e + 2 * N)) * e +
        (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t))) := by
  intro L w y hGap e N
  obtain ⟨hw, hW, hNorm⟩ := regularEnergyPrepared_native_reference_norm A t R j hR a
  have hLp : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio R j hR).1
  have hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    have hRange := active_ratio R j hR
    refine ⟨?_, ?_⟩
    · rw [← one_div]
      exact (le_div_iff₀ hLp).2 (by linarith only [hRange.2])
    · rw [← one_div]
      exact (div_le_iff₀ hLp).2 (by linarith only [hRange.1])
  have hEq : DS.translate (-(L⁻¹ • a)) y - A.y t =
      DS.translate (-(L⁻¹ • a)) (y - DS.translate (L⁻¹ • a) (A.y t)) := by
    rw [regularEnergy_translate_sub]
    rw [show DS.translate (-(L⁻¹ • a)) (DS.translate (L⁻¹ • a) (A.y t)) = A.y t by
      simpa only [neg_neg] using regularEnergy_translate_cancel (-(L⁻¹ • a)) (A.y t)]
  rw [hEq, xNorm_translate,
    ← xNorm_congr (EventuallyEq.rfl.sub (regularEnergyPrepared_native_reference A t R j hR a))]
  have hBound := regularEnergyPrepared_xNorm_le_energy_errors S D hlo hL hv hw hW hGap
    (regularEnergyAnnularShift_native_centre_eq_zero A t R j hR D hlo hhi a)
  have hRate := fixedAnnulusRate_nonneg D 6
  have hb : 0 < s.band j := (s.slow _ (by simp)).2.2 j
  have he : 0 ≤ e := xNorm_nonneg _ _
  refine hBound.trans ?_
  have h₆ := hNorm 6
  have h₇ := hNorm 7
  change (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 *
    (e + 2 * xNorm 6 (toEnergy units w))) * e +
      (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * xNorm 7 (toEnergy units w)) ≤ _
  gcongr

/-- A full native energy cap gives a strict margin at the physical
entrance under the explicit fixed-annulus and taper-tail budget. -/
theorem regularEnergyPrepared_native_recentered_energy_margin (A : Continuation g J)
    (t R : ℝ) {s : Schedule} {j : ℕ} (hR : active R j) (S : Stage s j)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (a : Space3) {v : Amp} (hv : Amplitude v)
    {E ε : ℝ} :
    let L := R / r j
    let w := DS.translate a (native R j (A.y t))
    let y := dilatedEnergy L⁻¹ (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) v)
    let N := 2 * 4 ^ (6 : ℕ) * xNorm 6 (A.y t)
    X 6 (toEnergy units (v - w)) → xNorm 6 (toEnergy units (v - w)) ≤ E →
    (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N)) * E +
        (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t))) < ε →
    xNorm 6 (DS.translate (-(L⁻¹ • a)) y - A.y t) < ε := by
  intro L w y N hX hCap hBudget
  have hBound := regularEnergyPrepared_native_recentered_energy_error A t R hR S D hlo hhi a hv hX
  have hRate := fixedAnnulusRate_nonneg D 6
  have he : 0 ≤ xNorm 6 (toEnergy units (v - w)) := xNorm_nonneg _ _
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (xNorm_nonneg _ _)
  refine (hBound.trans ?_).trans_lt hBudget
  change (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 *
    (xNorm 6 (toEnergy units (v - w)) + 2 * N)) * xNorm 6 (toEnergy units (v - w)) +
      (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t))) ≤ _
  have hEN : 0 ≤ E + 2 * N := add_nonneg (he.trans hCap) (mul_nonneg (by norm_num) hN)
  have hCoeff : 2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 *
      (xNorm 6 (toEnergy units (v - w)) + 2 * N) ≤
      2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hCap le_rfl) hRate)
  exact add_le_add (mul_le_mul hCoeff hCap he
    (add_nonneg (by norm_num) (mul_nonneg hRate hEN))) le_rfl

end QG.Scalar.Fields
