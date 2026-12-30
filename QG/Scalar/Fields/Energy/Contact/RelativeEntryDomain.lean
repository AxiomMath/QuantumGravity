import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Boson.SmoothCut
import QG.Scalar.Laboratory.Controls.ScoreAmplitude
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Domain of the physical relative-energy entrance at every positive scale. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Boson.Labels
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

/-- The exact incident amplitude is the amplitude of the Schwartz
    configuration and momentum label dilated in physical coordinates. -/
theorem relativeEntry_amplitude_rescale {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (z : Label) :
    amplitude h (scoreRescaleLabel (inv_pos.mpr hL) z) =
      L • dilate L (amplitude h z) := by
  funext k i
  let y := scoreRescaleLabel (inv_pos.mpr hL) z
  obtain ⟨hq, hp⟩ := scoreSliceFourier_dilate (inv_pos.mpr hL) z i k
  have hq' : fourierSlice y.1 k i = (L : ℂ)^3 * fourierSlice z.1 (L • k) i := by
    rw [fourierSlice_component, transformSchwartz_apply]
    change transform (fun p => sliceComponent i y.1 p) k = _
    simp only [(scoreRescaleLabel_apply (inv_pos.mpr hL) z i _).1, y]
    simpa only [inv_pow, inv_inv, Complex.ofReal_pow] using hq
  have hp' : fourierSlice y.2 k i = (L : ℂ)^2 * fourierSlice z.2 (L • k) i := by
    rw [fourierSlice_component, transformSchwartz_apply]
    change transform (fun p => sliceComponent i y.2 p) k = _
    simp only [(scoreRescaleLabel_apply (inv_pos.mpr hL) z i _).2, y]
    rw [hp, inv_pow, inv_inv, Complex.ofReal_pow, Complex.ofReal_inv]
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hNorm : ‖L • k‖ = L * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hSqrt : √(2 * h * (L * ‖k‖)) = √L * √(2 * h * ‖k‖) := by
    rw [show 2 * h * (L * ‖k‖) = L * (2 * h * ‖k‖) by ring, Real.sqrt_mul hL.le]
  have hPow : L * L ^ (3/2 : ℝ) = L^2 * √L := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hL, Real.rpow_one]
    ring
  change amplitude h y k i = (L : ℂ) * ((L ^ (3/2 : ℝ) : ℝ) *
    amplitude h z (L • k) i)
  rw [← mul_assoc, ← Complex.ofReal_mul, hPow]
  simp only [amplitude, hq', hp', hNorm, hSqrt, Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases hk : k = 0
  · simp [hk]
  · have hRootL : (√L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
    have hRoot : (√(2 * h * ‖k‖) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) hh)
        (norm_pos_iff.mpr hk))).ne'
    field_simp

/-- The graph control of the assigned field-to-spectral identification
    transfers every nonnegative free power to the physical energy. -/
theorem relativeEntry_assigned_energy_domain {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {L : ℝ} (hL : 0 < L) (a : Label) {p : ℝ} (hp : 0 ≤ p) :
    w.W (L • dilate L (amplitude c.hbar a)) x.o ∈ (x.D.energy.power p).domain := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  let z := scoreRescaleLabel (inv_pos.mpr hL) a
  have hz : L • dilate L (amplitude c.hbar a) = amplitude c.hbar z :=
    (relativeEntry_amplitude_rescale c.quantum hL a).symm
  obtain ⟨q, C, _, _, hGraph⟩ := hAssigned.2.2.2.1 p hp
  let v := A.W S B (amplitude c.hbar z) S.vac
  have hv : v ∈ (x.F.energy.power q).domain := by
    rw [hF]
    have hScale := S.energyScale c.quantum
    exact (A.smooth_displaced B hScale).mem_power hScale.nonnegative q z
  obtain ⟨u, hu, _⟩ := hGraph ⟨v, hv⟩
  have hVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  have hKick : w.W (L • dilate L (amplitude c.hbar a)) x.o = x.J v := by
    rw [hz]
    calc
      _ = w.W (amplitude c.hbar z) (x.J S.vac) := congrArg _ hVac.symm
      _ = _ := field_action x A S B hx w (amplitude_valid c.quantum z) S.vac
  rw [hKick]
  have ht := (transportPower (sharpReturn_energy_transport x) p (x.J v)
    (x.energyMap.symm u)).mpr (by
      simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply] using hu)
  exact ht.choose

/-- In particular the relative entrance always lies in the actual
    physical root domain. -/
theorem relativeEntry_assigned_root_domain {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {L : ℝ} (hL : 0 < L) (a : Label) :
    w.W (L • dilate L (amplitude c.hbar a)) x.o ∈ x.D.energy.root.domain := by
  rw [← halfPowerDomain (sharpReturn_trueEnergy_nonnegative x)]
  exact relativeEntry_assigned_energy_domain hAssigned w A S B hx hL a (by norm_num)

end QG.Scalar.Fields
