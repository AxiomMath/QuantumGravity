import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount

/-! Dilation of the entire uncut Weyl and its realization in the comoving field. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

private theorem stationWickNative_poly {c : Constants} (A : Shear c) (b : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ((stationWickPull_uncut A hL).form (shift f)).poly b n =
      (A.form (shift (dilate L f))).poly (whiteBasisMove b (resetDilateIso hL)) n := by
  let P := (stationWickPull_uncut A hL).form (shift f)
  let Q := A.form (shift (dilate L f))
  let b₁ := whiteBasisMove b (resetDilateIso hL)
  have hMatrix : P.matrix b = Q.matrix b₁ := by
    funext i j
    simp only [P, Q, b₁, WickForm.matrix, FaceWickCubic.form_B, Shear.form_B,
      stationWickPull_uncut_eval, whiteBasisMove_apply, resetDilateIso_apply,
      resetDilate_shift hL hf]
  have hLinear : P.linear b = Q.linear b₁ := by
    funext i
    simp only [P, Q, b₁, WickForm.linear, FaceWickCubic.form_L, Shear.form_L,
      stationWickPull_uncut_eval, whiteBasisMove_apply, resetDilateIso_apply,
      resetDilate_shift hL hf]
  have hConstant : P.r = Q.r := by
    simp only [P, Q, FaceWickCubic.form_r, Shear.form_r, stationWickPull_uncut_eval,
      resetDilate_shift hL hf, resetDilateIso_apply]
  change P.poly b n = Q.poly b₁ n
  rw [WickForm.poly, WickForm.poly, hMatrix, hLinear, hConstant]

private theorem stationWickNative_cylinder_congr {H : Hilbert} (S : Sectors H)
    (b : WhiteBasis) {n : ℕ} {p q : (Fin n → ℝ) → ℝ} (hp : Measurable p)
    (hq : Measurable q) (h : p = q) (t : ℝ) (v : H.E) :
    S.cylinder b hp t v = S.cylinder b hq t v := by
  subst q
  rfl

private theorem stationWickNative_action {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (b b' : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (t : ℝ) (v : H.E) :
    S.scaling L (((stationWickPull_uncut A hL).form (shift f)).action S b t v) =
      (A.form (shift (dilate L f))).action S b' t (S.scaling L v) := by
  let P := (stationWickPull_uncut A hL).form (shift f)
  let Q := A.form (shift (dilate L f))
  let b₁ := whiteBasisMove b (resetDilateIso hL)
  change S.scaling L (P.action S b t v) = Q.action S b' t (S.scaling L v)
  rw [← WickForm.action_independent S b₁ b' Q]
  have h := ((S.scaling L).continuous.tendsto (P.action S b t v)).comp (P.tendsto S b t v)
  refine tendsto_nhds_unique (h.congr ?_) (Q.tendsto S b₁ t (S.scaling L v))
  intro n
  change S.scaling L (P.step S b t n v) = Q.step S b₁ t n (S.scaling L v)
  unfold WickForm.step
  rw [resetDilate_cylinder S b hL]
  exact stationWickNative_cylinder_congr S b₁ _ _ (stationWickNative_poly A b hL hf n) t _

/-- The uncut native Weyl is intertwined with the physical Weyl by Fock scaling. -/
theorem stationWickNative_scaling {H : Hilbert} {c : Constants} (S : Sectors H)
    (b b' : WhiteBasis) (A : Shear c) {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (v : H.E) :
    S.scaling L ((stationWickPull_uncut A hL).weyl c.hbar S b f v) =
      A.W S b' (dilate L f) (S.scaling L v) := by
  simp only [FaceWickCubic.weyl, FaceWickCubic.twist, LinearIsometryEquiv.trans_apply,
    Shear.W_apply, Shear.twist, S.scaling_displacement hL hf]
  rw [stationWickNative_action A S b b' hL hf]

/-- Every canonical field realizing the given boundary yields this same comoving Weyl. -/
theorem stationWickNative_comoving {c : Constants} (x : Realized c) (S : Sectors x.H)
    (b b' : WhiteBasis) (A : Shear c) (hx : x.θ.boundary = A.boundary S b')
    (w : Field x) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    comoving x L (pullOp x.J (unitaryOp (w.W (dilate L f)))) =
      unitaryOp ((stationWickPull_uncut A hL).weyl c.hbar (faceFockSectors x.F) b f) := by
  have hF : x.F = S.fock c.hbar := by
    unfold Realized.F
    rw [hx]
    rfl
  have hS : faceFockSectors x.F = S := by
    rw [hF]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  change (x.F.scaling L).symm (x.J.symm
    (w.W (dilate L f) (x.J (x.F.scaling L v)))) = _
  rw [QG.Scalar.Fields.field_action x A S b' hx w (dilate_valid hL hf),
    x.J.symm_apply_apply, hS, hF]
  change (S.scaling L).symm (A.W S b' (dilate L f) (S.scaling L v)) =
    (stationWickPull_uncut A hL).weyl c.hbar S b f v
  rw [← stationWickNative_scaling S b b' A hL hf, (S.scaling L).symm_apply_apply]

end QG.Scalar.Measurements.Stations
