import QG.Scalar.Integration.Calibration.QuadraticWickDisplacement
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-! Label arithmetic for the centered quadratic Wick action. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Scalar.Geometry
open private riesz riesz_apply riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

private def wickSlope (P : WickForm) (g : Amp) : realFrameSpace :=
  (P.quadraticPart.translated (shift g)).drift 1

private def wickShiftLabel (P : WickForm) (g : Amp) (t : ℝ) : Amp :=
  g + (t : ℂ) • configuration (wickSlope P g)

set_option backward.isDefEq.respectTransparency false in
private theorem wickSlope_eq (P : WickForm) (g : Amp) :
    wickSlope P g = (-2 : ℝ) • riesz (P.B (shift g)) := by
  have hL : (P.quadraticPart.translated (shift g)).L = (2 : ℝ) • P.B (shift g) := by
    change (0 : WhiteLinear) + (2 : ℝ) • P.B (shift g) = _
    exact zero_add _
  unfold wickSlope WickForm.drift
  rw [hL, riesz_smul, smul_smul]
  exact congrArg (fun x : ℝ => x • riesz (P.B (shift g))) (by norm_num : -(1 : ℝ) * 2 = -2)

set_option backward.isDefEq.respectTransparency false in
private theorem wickSlope_add (P : WickForm) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    wickSlope P (f + g) = wickSlope P f + wickSlope P g := by
  rw [wickSlope_eq, wickSlope_eq, wickSlope_eq, shift_add hf hg, map_add]
  unfold riesz
  rw [map_add, smul_add]

set_option backward.isDefEq.respectTransparency false in
private theorem wickSlope_smul (P : WickForm) {f : Amp} (hf : Amplitude f) (t : ℝ) :
    wickSlope P ((t : ℂ) • f) = t • wickSlope P f := by
  rw [wickSlope_eq, wickSlope_eq, shift_smul t hf, map_smul]
  change (-2 : ℝ) • riesz (t • (P.B (shift f) : realFrameSpace →L[ℝ] ℝ)) = _
  rw [riesz_smul, smul_comm]

private theorem wickShiftLabel_valid (P : WickForm) {g : Amp} (hg : Amplitude g) (t : ℝ) :
    Amplitude (wickShiftLabel P g t) := amplitude_add hg (amplitude_smul _ (config_valid _))

private theorem wickShiftLabel_smul_ae (P : WickForm) {f : Amp} (hf : Amplitude f) (r t : ℝ) :
    wickShiftLabel P ((r : ℂ) • f) t =ᵐ[volume] (r : ℂ) • wickShiftLabel P f t := by
  unfold wickShiftLabel
  rw [wickSlope_smul P hf r]
  filter_upwards [config_smul r (wickSlope P f)] with k hk
  simp only [Pi.add_apply, Pi.smul_apply, hk, smul_add]
  exact congrArg ((r : ℂ) • f k + ·) (smul_comm _ _ _)

private theorem wickShiftLabel_action {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) {g : Amp} (hg : Amplitude g) (t : ℝ) (v : H.E) :
    P.quadraticPart.action S B t (S.displacement g v) =
      S.displacement (wickShiftLabel P g t) (P.quadraticPart.action S B t v) := by
  rw [quadraticWick_displacement S B P hg]
  have hDrift : (P.quadraticPart.translated (shift g)).drift t = t • wickSlope P g := by
    unfold wickSlope WickForm.drift
    rw [smul_smul]
    ring_nf
  rw [hDrift]
  rw [S.displacement_congr (amplitude_add hg (config_valid _)) (wickShiftLabel_valid P hg t)
    ((EventuallyEq.refl _ g).add (config_smul t (wickSlope P g)))]

set_option maxHeartbeats 900000 in
private theorem wickSlope_weighted {c : Constants} (E : Shear c) (u : realFrameSpace) (g : Amp)
    (m : ℕ) : Amplitude (weightAmp (labelWeight m) (configuration (wickSlope (E.form u) g))) := by
  let d := shift g
  let w := wickSlope (E.form u) g
  let a : Fin 3 → ℝ := ![-3, 3, 3]
  let v : Fin 3 → realFrameSpace := ![u + d, u, d]
  apply weighted_shearRiesz_configuration E a v w
  intro z
  have he : w = (-2 : ℝ) • riesz ((E.form u).B d) := wickSlope_eq _ _
  rw [he]
  let e : realFrameSpace := riesz ((E.form u).B d)
  have hInner : ⟪e, z⟫_ℝ = (E.form u).B d z :=
    riesz_apply ((E.form u).B d : realFrameSpace →L[ℝ] ℝ) z
  calc
    _ = (-2) * ⟪e, z⟫_ℝ := real_inner_smul_left e z (-2)
    _ = _ := by
      rw [hInner, E.form_B, Fin.sum_univ_three]
      change -2 * (3 * E.A u d z) =
        -3 * E.A (u + d) (u + d) z + 3 * E.A u u z + 3 * E.A d d z
      have hp : E.A (u + d) (u + d) z =
          E.A u u z + E.A d u z + (E.A u d z + E.A d d z) := by
        simp only [map_add, add_apply]
      rw [hp, E.swap₁ d u z]
      ring

private theorem wickShiftLabel_weighted {c : Constants} (E : Shear c) (u : realFrameSpace)
    {g : Amp} (m : ℕ) (hg : Amplitude (weightAmp (labelWeight m) g)) (t : ℝ) :
    Amplitude (weightAmp (labelWeight m) (wickShiftLabel (E.form u) g t)) := by
  unfold wickShiftLabel
  rw [weighted_amp_add]
  have hEq : weightAmp (labelWeight m) ((t : ℂ) • configuration (wickSlope (E.form u) g)) =
      (t : ℂ) • weightAmp (labelWeight m) (configuration (wickSlope (E.form u) g)) := by
    funext k
    exact smul_comm (labelWeight m k : ℂ) (t : ℂ) (configuration (wickSlope (E.form u) g) k)
  rw [hEq]
  exact amplitude_add hg (amplitude_smul _ (wickSlope_weighted E u g m))

end QG.Scalar.Integration
