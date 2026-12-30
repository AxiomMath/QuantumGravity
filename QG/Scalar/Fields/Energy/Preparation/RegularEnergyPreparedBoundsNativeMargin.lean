import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAnnulus
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsMesh
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsRadialShift
import QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

/-! The native continuation centre pays only mesh error and taper tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule active r units)

open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_congr smoothEnergy_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 900000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem scalarOnly_native (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hR : active R j) : ScalarOnly (native R j (A.y t)) := by
  let L := R / r j
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio R j hR).1
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    hL.ne').ae (A.lift t).1] with k hk
  intro i l
  have he : A.y t ((R / r j) • k) (tt i l) = 0 := hk i l
  simp [native, dilate, toAmp, weightedAmp, he]

/-- The translation and active native dilation do not introduce a
fixed-annulus reference error at the actual continuation centre. -/
theorem regularEnergyAnnularShift_native_centre_eq_zero (A : Continuation g J) (t R : ℝ)
    (j : ℕ) (hR : active R j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (a : Space3) :
    regularEnergyAnnularShift D (DS.translate a (native R j (A.y t))) =ᵐ[volume] 0 := by
  obtain ⟨F, _, _, _, hF⟩ := continuation_native_radial_euler A t
  exact regularEnergyAnnularShift_translated_radial_eq_zero D hlo hhi
    (continuation_active_native_fourier A t R j hR).1 (scalarOnly_native A t R j hR)
    (fun ρ => ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ρ)⁻¹) • F ((R / r j) * ρ))
    (hF R j hR) a

/-- The inverse active dilation identifies the actual uncompressed
reference with a spatial translate of the original continuation input,
as a full Cartesian Lebesgue amplitude. -/
theorem regularEnergyPrepared_native_reference (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hR : active R j) (a : Space3) :
    let L := R / r j
    dilatedEnergy L⁻¹ (toEnergy units (DS.translate a (native R j (A.y t)))) =ᵐ[volume]
      DS.translate (L⁻¹ • a) (A.y t) := by
  intro L
  let z := native R j (A.y t)
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio R j hR).1
  have hScalar : scalar z =ᵐ[volume] z := by
    filter_upwards [scalarOnly_native A t R j hR] with k hk
    funext i
    rcases i with ⟨i,l⟩ | ⟨⟩
    · exact (hk i l).symm
    · rfl
  have hEnergy : toEnergy units (scalar z) =ᵐ[volume] toEnergy units z :=
    hScalar.mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
  have hDilate : toEnergy units z =ᵐ[volume] dilatedEnergy L (A.y t) :=
    hEnergy.symm.trans (native_scalarEnergy_eq_dilated hL (A.lift t).1)
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_pos.mpr hL).ne').ae hDilate] with k hk
  change toEnergy units z (L⁻¹ • k) = dilatedEnergy L (A.y t) (L⁻¹ • k) at hk
  funext i
  have hPhase : ⟪L⁻¹ • k, a⟫_ℝ = ⟪k, L⁻¹ • a⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hComm : ∀ k i, toEnergy units (DS.translate a z) k i =
      cis (-⟪k,a⟫_ℝ) * toEnergy units z k i := by
    intro k i
    simp only [toEnergy, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  change ((L⁻¹ : ℝ) : ℂ) ^ 2 * toEnergy units (DS.translate a z) (L⁻¹ • k) i = _
  rw [hComm, congrFun hk i, hPhase]
  simp only [dilatedEnergy, DS.translate, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_inv_cancel₀ hL.ne', one_smul]
  have hScale : ((L⁻¹ : ℝ) : ℂ) ^ 2 * (L : ℂ) ^ 2 = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne', Complex.ofReal_one, one_pow]
  calc
    _ = (((L⁻¹ : ℝ) : ℂ) ^ 2 * (L : ℂ) ^ 2) *
      (cis (-⟪k,L⁻¹ • a⟫_ℝ) * A.y t k i) := by ring
    _ = _ := by rw [hScale, one_mul]

/-- On the literal unsheared translated native centre the prepared
order-six error has only the mesh error, its fixed-annulus Lipschitz cost,
and the high-frequency taper tail. The norm is on the full amplitude,
including every tensor slot. -/
theorem regularEnergyPrepared_xNorm_le_nativeCentre_errors (A : Continuation g J)
    (t R : ℝ) {s : Schedule} {j : ℕ} (hR : active R j) (S : Stage s j)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hL : L ∈ Icc (1 / 4 : ℝ) 4) (a : Space3)
    (p : EuclideanSpace ℂ (Fin S.modes.d)) :
    let b := s.band j
    let C := 2 * 4 ^ (6 : ℕ) * (Real.sqrt (1 + b ^ 2) ^ (6 : ℕ) * Real.sqrt (units.hbar * b))
    let H := 2 * 4 ^ (6 : ℕ) * (Real.sqrt (1 + hi ^ 2) ^ (6 : ℕ) * Real.sqrt (units.hbar * hi))
    let w := DS.translate a (native R j (A.y t))
    let v := S.project (S.modes.vector p)
    let y := dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) v)
    let M := (12 / units.hbar) * ‖D.form‖ * (normAmp v + normAmp w)
    xNorm 6 (y - dilatedEnergy L (toEnergy units w)) ≤
      (C + H * M) * normAmp (v - w) +
        (2 * 4 ^ (6 : ℕ)) * ((2 / b) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t))) := by
  intro b C H w v y M
  let z := native R j (A.y t)
  obtain ⟨hz,hScalarSmooth,hScalarNorm⟩ := continuation_active_native_fourier A t R j hR
  have hw : Amplitude w := amplitude_translated hz a
  have hScalar : scalar z =ᵐ[volume] z := by
    filter_upwards [scalarOnly_native A t R j hR] with k hk
    funext i
    rcases i with ⟨i,l⟩ | ⟨⟩
    · exact (hk i l).symm
    · rfl
  have hEnergy : toEnergy units (scalar z) =ᵐ[volume] toEnergy units z :=
    hScalar.mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
  have hSmooth : SmoothEnergy (toEnergy units z) := (smoothEnergy_congr hEnergy).mp hScalarSmooth
  have hComm : toEnergy units w = DS.translate a (toEnergy units z) := by
    funext k i
    simp only [w, z, toEnergy, weightedAmp, DS.translate, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
    ring
  have hNorm : xNorm 7 (toEnergy units w) ≤ 2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t) := by
    rw [hComm, xNorm_translate, ← xNorm_congr hEnergy]
    exact hScalarNorm 7
  have hwSmooth : SmoothEnergy (toEnergy units w) :=
    hComm.symm ▸ smoothEnergy_translate hSmooth a
  have hBound := regularEnergyPrepared_xNorm_le_fixedAnnulus_errors S D hL 6 p hw hwSmooth
  change xNorm 6 (y - dilatedEnergy L (toEnergy units w)) ≤
    C * normAmp (v - w) + H * (M * normAmp (v - w) + normAmp (regularEnergyAnnularShift D w)) +
      (2 * 4 ^ (6 : ℕ)) * ((2 / b) * xNorm 7 (toEnergy units w)) at hBound
  have hShift : normAmp (regularEnergyAnnularShift D w) = 0 := by
    rw [normAmp_congr (regularEnergyAnnularShift_native_centre_eq_zero A t R j hR D hlo hhi a),
      normAmp_zero]
  rw [hShift, add_zero] at hBound
  have hb : 0 < b := zero_lt_one.trans_le (by
    have h : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg h])
  have h2b : 0 ≤ 2 / b := by positivity
  have hTail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm h2b)
    (by positivity : (0 : ℝ) ≤ 2 * 4 ^ (6 : ℕ))
  refine hBound.trans ?_
  simpa only [add_mul, mul_assoc] using
    add_le_add (le_refl (C * normAmp (v - w) + H * (M * normAmp (v - w)))) hTail

end QG.Scalar.Fields
