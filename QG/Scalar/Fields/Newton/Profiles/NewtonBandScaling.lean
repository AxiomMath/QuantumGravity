import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Recognition.Operators

/-! Exact dilation covariance of the spectral bands of additive observables. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

set_option autoImplicit false

/-- Pulling the one-particle weight back along momentum dilation transports
every measurable spectral band by the Fock scaling unitary. -/
theorem newton_band_scaling {H : Hilbert} (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) {L : ℝ} (hL : 0 < L) {D : Set ℝ} (hD : MeasurableSet D)
    (v : H.E) :
    ((sharpAdditiveObservable (fun k => w (L • k)) (hw.comp (by fun_prop))).spectral S).P D
      (S.scaling L v) =
    S.scaling L (((sharpAdditiveObservable w hw).spectral S).P D v) := by
  let wL (k : Space3) := w (L • k)
  have hwL : Measurable wL :=
    hw.comp (show Measurable (fun k : Space3 => L • k) by fun_prop)
  let A := (sharpAdditiveObservable w hw).spectral S
  let B := (sharpAdditiveObservable wL hwL).spectral S
  have hPhase (t : ℝ) (u : H.E) :
      B.bounded (wave t) (S.scaling L u) = S.scaling L (A.bounded (wave t) u) := by
    have hIntertwine : B.bounded (wave t) * unitaryOp (S.scaling L) =
        unitaryOp (S.scaling L) * A.bounded (wave t) := by
      apply onTotal S.total
      rintro ⟨f, hf⟩
      change B.bounded (wave t) (S.scaling L (S.expVec f)) =
        S.scaling L (A.bounded (wave t) (S.expVec f))
      rw [S.scalingLaw L hL f hf, sharpMomentumPhase_wave S hwL t (dilate_valid hL hf),
        sharpMomentumPhase_wave S hw t hf,
        S.scalingLaw L hL _ (sharpMomentumPhase_valid hw t hf)]
      congr 1
      funext k i
      simp only [sharpMomentumPhase, Pi.smul_apply, smul_eq_mul, dilate, wL]
      rw [mul_left_comm]
    exact DFunLike.congr_fun hIntertwine u
  have hLaw (u : H.E) : B.law (S.scaling L u) = A.law u := by
    let := B.finite (S.scaling L u)
    let := A.finite u
    apply Measure.ext_of_charFun
    funext t
    rw [← waveChar, ← waveChar, ← boundedDiag _ (waveBB t), ← boundedDiag _ (waveBB t),
      hPhase, LinearIsometryEquiv.inner_map_map]
  change B.P D (S.scaling L v) = S.scaling L (A.P D v)
  rw [← boundedInd B hD, ← boundedInd A hD]
  exact transferBounded hLaw (indBB hD) v

end QG.Scalar.Fields
