import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadProfilePrice
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadKernelCharge

/-! Application of the profile bounds to the two comoving charge directions. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private normAmp_nonneg from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The logarithmic profile uses the local charge floor and the capped
charge bound. The affine profile uses the weighted bound for the charge. -/
theorem broad_scaled_profile {c : Constants} {N : ℕ} {l : ℝ} (hl : 1 ≤ l)
    (w : SplittingWindows N c) (i : ℕ) {B : ℝ}
    (hu : c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹)
    {f : Amp} (hf : Amplitude f) {A : ℝ} (hA : 1 ≤ A) :
    let s := idealColourCutRadius w i
    let u := w.J i
    let z := wickVertexDyadicStageLength u
    let D := normAmp (idealColourLocalCenter w i (dilate l (l • f))) / l
    let x := newtonProfileCentre c l B (1 / s) f
    let t := newtonProfileCentre c l B (u ^ 32 / s) f
    let F := broadChargeDirection c l B (1 / s)
    let G := broadChargeDirection c l B (u ^ 32 / s)
    let p := F ⟨f, hf⟩
    let q := G ⟨f, hf⟩
    let M := (24 / min c.length 1 + A ^ 2 + A * c.length) * z
    D ≤ A → normAmp q ≤ A → ∀ (χ ψ : ℝ → ℝ) (K J : ℝ),
      1 ≤ K → 1 ≤ J → |χ x| ≤ 1 → |ψ t| ≤ 1 → |deriv χ x| * x ≤ K →
      |iteratedDeriv 2 χ x| * x ^ 2 ≤ K → |deriv ψ t| ≤ K * J →
      |iteratedDeriv 2 ψ t| ≤ K * J ^ 2 →
      let p' := broadProfileDirection χ ψ x t p q
      Amplitude p' ∧ D * normAmp p' ≤ 2 * (K * J * M) ∧
        ∃ P ≥ (0 : ℝ), BroadTangentBound (broadProfileHessian χ ψ x t p q F G) P ∧
          D ^ 2 * P ≤ 10 * (K * J * M) ^ 2 := by
  intro s u z D x t F G p q M hDA hqA χ ψ K J hK hJ hc hd hc' hc'' hd' hd''
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hs₀ : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hz : 1 ≤ z := (idealColourCut_stage w i).1
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD : 0 ≤ D := div_nonneg (normAmp_nonneg _) hl₀.le
  let C := 24 / min c.length 1
  have hC : 0 ≤ C := div_nonneg (by norm_num) (le_min hLength.le zero_le_one)
  have hSize : 0 ≤ C + A ^ 2 + A * c.length := by positivity
  have hM : 0 ≤ M := mul_nonneg hSize (zero_le_one.trans hz)
  have hBase : C + A ^ 2 + A * c.length ≤ M := le_mul_of_one_le_right hSize hz
  have hLocalM : C * z ≤ M :=
    mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg A, mul_nonneg hA₀ hLength.le])
      (zero_le_one.trans hz)
  have hAffine : A ^ 2 ≤ M := (by
    linarith only [hC, mul_nonneg hA₀ hLength.le] : A ^ 2 ≤ C + A ^ 2 + A * c.length).trans hBase
  have hAffineHessian : A * c.length ≤ M := (by
    linarith only [hC, sq_nonneg A] : A * c.length ≤ C + A ^ 2 + A * c.length).trans hBase
  obtain ⟨hx, hLocal, hpNorm⟩ := broad_kernel_charge w i hl₀ hu hf
  change 0 ≤ x at hx
  change normAmp p ≤ (l / s) * Real.sqrt x at hpNorm
  have hLog : D * (l / s) ≤ M * Real.sqrt x := by
    calc
      _ = normAmp (idealColourLocalCenter w i (dilate l (l • f))) / s := by
        change (normAmp (idealColourLocalCenter w i (dilate l (l • f))) / l) * (l / s) = _
        field_simp [hl₀.ne', hs₀.ne']
      _ ≤ (24 * z / min c.length 1) * Real.sqrt x := hLocal
      _ = (C * z) * Real.sqrt x := by dsimp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLocalM (Real.sqrt_nonneg _)
  have hp' : D * normAmp p ≤ M * x := by
    calc
      _ ≤ D * ((l / s) * Real.sqrt x) := mul_le_mul_of_nonneg_left hpNorm hD
      _ = (D * (l / s)) * Real.sqrt x := by rw [mul_assoc]
      _ ≤ (M * Real.sqrt x) * Real.sqrt x := mul_le_mul_of_nonneg_right hLog (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx]
  have hq' : D * normAmp q ≤ M := by
    apply le_trans _ hAffine
    rw [pow_two]
    exact mul_le_mul hDA hqA (normAmp_nonneg _) hA₀
  have hLogHessian : D ^ 2 * (l * (1 / s)) ^ 2 ≤ M ^ 2 * x := by
    calc
      _ = (D * (l / s)) ^ 2 := by rw [mul_one_div, mul_pow]
      _ ≤ (M * Real.sqrt x) ^ 2 := pow_le_pow_left₀ (by positivity) hLog 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hx]
  have hAffineHessian' : D ^ 2 * c.length ^ 2 ≤ M ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hDA hLength.le).trans hAffineHessian) 2
  have hF : BroadTangentBound F ((l * (1 / s)) ^ 2) := BroadTangentBound.cap c l B (1 / s)
  have hG : BroadTangentBound G (c.length ^ 2) := BroadTangentBound.charge c l B (u ^ 32 / s)
  simpa only [mul_assoc] using broad_profile_price (hF.valid ⟨f, hf⟩) (hG.valid ⟨f, hf⟩)
    hF hG hx hD hM hK hJ (sq_nonneg _) (sq_nonneg _) hp' hq' hLogHessian hAffineHessian'
    hc hd hc' hc'' hd' hd''

end QG.Scalar.Dynamics.Radiation
