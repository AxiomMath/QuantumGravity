import QG.Scalar.Measurements.Stations.Rays.StationCutRiesz
import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! Uniqueness and bounded real-linear synthesis from annular skew readings. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem stationCutUnique (c : Constants) {z w : amplitudeSpace}
    (h : ∀ f, Annular f →
      (pairAmp f (toAmp c (frameRep z.val))).im = (pairAmp f (toAmp c (frameRep w.val))).im) :
    z = w := by
  obtain ⟨hz, hzPoint⟩ := Fields.flight_frame_rep z
  obtain ⟨hw, hwPoint⟩ := Fields.flight_frame_rep w
  have hPair (f : Amp) (hf : Annular f) :
      (pairAmp f (frameRep z.val)).im = (pairAmp f (frameRep w.val)).im := by
    have he := h (toEnergy c f) (stationAnnularEnergy c hf)
    rwa [stationCutPair c hf hz, stationCutPair c hf hw] at he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [← hzPoint, ← hwPoint]
  change ‖ampLp (frameRep z.val) - ampLp (frameRep w.val)‖ ≤ 0
  rw [← ampLp_sub hz hw, ampLp_norm (amplitude_sub hz hw)]
  apply normAmp_le_of_annular_im_bound (amplitude_sub hz hw) le_rfl
  intro f hf
  have he :
      (pairAmp (frameRep z.val) f).im = (pairAmp (frameRep w.val) f).im := by
    rw [← pair_conj f (frameRep z.val), ← pair_conj f (frameRep w.val),
      Complex.conj_im, Complex.conj_im, hPair f hf]
  rw [Dirichlet.pair_sub_left hz hw hf.1, Complex.sub_im, he, sub_self, abs_zero, zero_mul]

private def cutSkewRead (c : Constants) {f : Amp} (hf : Annular f) :
    amplitudeSpace →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp
    ((innerSL ℂ (amplitudePoint (stationAnnularAmp c hf).1)).toLinearMap.restrictScalars ℝ)

private theorem cutSkewRead_eq (c : Constants) {f : Amp} (hf : Annular f) (z : amplitudeSpace) :
    cutSkewRead c hf z = (pairAmp f (toAmp c (frameRep z.val))).im := by
  obtain ⟨hz, hPoint⟩ := Fields.flight_frame_rep z
  change (⟪amplitudePoint (stationAnnularAmp c hf).1, z⟫_ℂ).im = _
  conv_lhs => rw [← hPoint]
  rw [amplitudePoint_inner (stationAnnularAmp c hf).1 hz, stationCutPairSwap c f (frameRep z.val)]

theorem stationCutSynthesis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) (F : E →ₗ[ℝ] amplitudeSpace →ₗ[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ z, ∀ (f : Amp) (hf : Annular f),
      |F z (amplitudePoint (stationAnnularEnergy c (stationAnnularEnergy c hf)).1)| ≤
        M * ‖z‖ * normAmp f) :
    ∃ U : E →L[ℝ] amplitudeSpace, (∀ z, ‖U z‖ ≤ M * ‖z‖) ∧
      ∀ z, ∀ (f : Amp) (hf : Annular f),
        F z (amplitudePoint (stationAnnularEnergy c hf).1) =
          (pairAmp f (toAmp c (frameRep (U z).val))).im := by
  classical
  have hRepresent (x : E) :=
    stationCutRiesz c (F x) (mul_nonneg hM (norm_nonneg x)) (h x)
  choose u hNorm hPair using hRepresent
  have hRead (x : E) (f : Amp) (hf : Annular f) :
      cutSkewRead c hf (u x) = F x (amplitudePoint (stationAnnularEnergy c hf).1) :=
    (cutSkewRead_eq c hf (u x)).trans (hPair x f hf).symm
  let A : E →ₗ[ℝ] amplitudeSpace :=
    { toFun := u
      map_add' := by
        intro x y
        apply stationCutUnique c
        intro f hf
        rw [← cutSkewRead_eq c hf (u (x + y)), ← cutSkewRead_eq c hf (u x + u y),
          map_add, hRead (x + y) f hf, hRead x f hf, hRead y f hf, map_add, LinearMap.add_apply]
      map_smul' := by
        intro r x
        change u (r • x) = r • u x
        apply stationCutUnique c
        intro f hf
        rw [← cutSkewRead_eq c hf (u (r • x)), ← cutSkewRead_eq c hf (r • u x),
          map_smul, hRead (r • x) f hf, hRead x f hf, map_smul, LinearMap.smul_apply] }
  let U : E →L[ℝ] amplitudeSpace := ⟨A, AddMonoidHomClass.continuous_of_bound A M hNorm⟩
  exact ⟨U, hNorm, hPair⟩

end QG.Scalar.Measurements.Stations
