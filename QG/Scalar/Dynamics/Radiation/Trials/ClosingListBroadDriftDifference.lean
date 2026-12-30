import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra
import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight

/-! The exact impulse updates the ordinary label by a difference of fitted centres. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private idealImpulseDrift_linear
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra
open private dilate_add_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
private theorem broad_drift_add {c : Constants} (A : Shear c) (u d : realFrameSpace) (τ : ℝ) :
    ((A.form d).translated u).drift τ + (A.form u).drift τ =
      (A.form (u + d)).drift τ := by
  have hLinear : (A.form (u + d)).L = ((A.form d).translated u).L + (A.form u).L := by
    rw [idealImpulseDrift_linear]
    ext v
    simp only [A.form_L, add_apply, smul_apply, smul_eq_mul, map_add]
    rw [A.swap₁ u d v]
    ring
  let R := (InnerProductSpace.toDual ℝ realFrameSpace).symm
  change (-τ) • R ((A.form d).translated u).L + (-τ) • R (A.form u).L =
    (-τ) • R (A.form (u + d)).L
  rw [hLinear, R.map_add, smul_add]

/-- The translated laboratory drift becomes the difference of the two fitted
drifts after pulling back the dilation. -/
theorem broad_impulse_eq {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {x z : Amp} (hx : Amplitude x) (hz : Amplitude z) :
    idealImpulseExit A l (l • x) (dilate l (l • z)) =ᵐ[volume]
      l • (x + (responseLargeKickCenterLabel A hl (x + z) - responseLargeKickCenterLabel A hl x)) := by
  let F (f : Amp) := dilate l (l • f)
  let W (f : Amp) := (A.form (shift (F f))).drift (-1 / c.hbar)
  let B := ((A.form (shift (F z))).translated (shift (F x))).drift (-1 / c.hbar)
  let D := dilationFrame hl
  have hUndilate (f : Amp) : dilate l⁻¹ (dilate l f) = f := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hl) f
  have hShift : shift (F (x + z)) = shift (F x) + shift (F z) := by
    simp only [F, smul_add, dilate_add_amp]
    exact shift_add (dilate_valid hl (line_valid hx l)) (dilate_valid hl (line_valid hz l))
  have hWhite : B + W x = W (x + z) := by
    simp only [B, W, hShift]
    exact broad_drift_add A _ _ _
  have hPull : configuration (D.symm B) =ᵐ[volume] dilate l⁻¹ (configuration B) := by
    have h := dilate_congr_amp (inv_pos.mpr hl) (dilationFrame_configuration hl (D.symm B))
    rw [show dilationFrame hl (D.symm B) = B from D.apply_symm_apply B, hUndilate] at h
    exact h.symm
  have hConfig : dilate l⁻¹ (configuration B) + configuration (D.symm (W x)) =ᵐ[volume]
      configuration (D.symm (W (x + z))) := by
    have h := config_add (D.symm B) (D.symm (W x))
    rw [← map_add, hWhite] at h
    exact (hPull.symm.add EventuallyEq.rfl).trans h.symm
  have hCenter (f : Amp) : l • responseLargeKickCenterLabel A hl f =
      l • f + configuration (D.symm (W f)) := by
    change (l : ℂ) • (f + (l⁻¹ : ℂ) • configuration (D.symm (W f))) = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'), one_smul]
    rfl
  change dilate l⁻¹ (F z + (F x + configuration B)) =ᵐ[volume] _
  rw [dilate_add_amp, dilate_add_amp, show dilate l⁻¹ (F z) = l • z from hUndilate _,
    show dilate l⁻¹ (F x) = l • x from hUndilate _, smul_add, smul_sub,
    hCenter (x + z), hCenter x, smul_add]
  filter_upwards [hConfig] with k hk
  simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
  rw [← hk]
  abel

/-- The incoming amplitude can be replaced by any almost-everywhere equal
representative in the fitted-centre difference. -/
theorem broad_impulse_ae {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)
    {x z : Amp} (hx : Amplitude x) (hz : Amplitude z) {y : Amp} (hy : Amplitude y)
    (he : x =ᵐ[volume] y) :
    idealImpulseExit A l (l • x) (dilate l (l • z)) =ᵐ[volume]
      l • (y + (responseLargeKickCenterLabel A hl (y + z) - responseLargeKickCenterLabel A hl y)) := by
  have hCenter {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hfg : f =ᵐ[volume] g) :
      responseLargeKickCenterLabel A hl f =ᵐ[volume] responseLargeKickCenterLabel A hl g := by
    have hScale : (l • f : Amp) =ᵐ[volume] l • g :=
      hfg.mono fun k hk => by simp only [Pi.smul_apply, hk]
    have hShift := shift_congr (dilate_valid hl (line_valid hf l))
      (dilate_valid hl (line_valid hg l)) (dilate_congr_amp hl hScale)
    unfold responseLargeKickCenterLabel
    rw [hShift]
    exact hfg.add EventuallyEq.rfl
  apply (broad_impulse_eq A hl hx hz).trans
  have heAdd : x + z =ᵐ[volume] y + z := he.add EventuallyEq.rfl
  filter_upwards [he, hCenter hx hy he, hCenter (amplitude_add hx hz) (amplitude_add hy hz) heAdd]
    with k hk hc hcAdd
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hk, hc, hcAdd]

end QG.Scalar.Dynamics.Radiation
