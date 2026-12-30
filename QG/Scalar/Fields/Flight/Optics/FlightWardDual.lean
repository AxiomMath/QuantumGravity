import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Dual tests of the incident amplitude and its restored energy representative. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry (normAmp_le_of_annular_im_bound)
open QG.Scalar.Geometry.DifferenceProof (pairRealRight)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private annular_toEnergy pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

/-- Both amplitude bounds are equivalent to uniform tests of the physical Ward response. -/
theorem flight_ward_dual {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} {D : Canonical.Null.Diamond e b z} (W : StationEnergyFamily D true)
    (J : StationCompactSource D) {M : ℝ} (hM : 0 ≤ M) :
    (normAmp (W.incident J) ≤ M ↔
      ∀ f : Amp, Annular f → ∃ w : Label, amplitude c.hbar w = f ∧
        |sourcePair D.g J.val (faceWardVariation D w)| ≤ 2*c.hbar * (M * normAmp f)) ∧
    (normAmp (W.v J.slab) ≤ M ↔
      ∀ f : Amp, Annular f → ∃ w : Label, amplitude c.hbar w = toEnergy c f ∧
        |sourcePair D.g J.val (faceWardVariation D w)| ≤ 2*c.hbar * (M * normAmp f)) := by
  have hPos : 0 < 2*c.hbar := mul_pos (by norm_num) c.quantum
  have hWard (w : Label) : sourcePair D.g J.val (faceWardVariation D w) =
      2*c.hbar * (pairAmp (amplitude c.hbar w) (W.incident J)).im :=
    W.dual J.slab w
  have hRestore : toEnergy c (W.incident J) =ᵐ[volume] -W.v J.slab := by
    filter_upwards [toEnergy_toAmp c (W.v J.slab)] with k hk
    change Real.sqrt (c.hbar * ‖k‖) • (-toAmp c (W.v J.slab) k) = -W.v J.slab k
    rw [smul_neg]
    exact congrArg Neg.neg hk
  have hEnergyPair (f : Amp) :
      (pairAmp (toEnergy c f) (W.incident J)).im = (pairAmp (W.v J.slab) f).im := by
    rw [pair_toEnergy_left, realFrame_pair_congr EventuallyEq.rfl hRestore,
      ← neg_one_smul ℝ (W.v J.slab), pairRealRight, Complex.im_ofReal_mul, neg_one_mul,
      ← pair_conj (W.v J.slab) f, Complex.conj_im, neg_neg]
  have hTest (p : Amp) (hp : Amplitude p) (F : Amp → Amp)
      (hAnn : ∀ f, Annular f → Annular (F f))
      (hRead : ∀ (f : Amp) (w : Label), amplitude c.hbar w = F f →
        |sourcePair D.g J.val (faceWardVariation D w)| = 2*c.hbar * |(pairAmp p f).im|) :
      normAmp p ≤ M ↔
        ∀ f : Amp, Annular f → ∃ w : Label, amplitude c.hbar w = F f ∧
          |sourcePair D.g J.val (faceWardVariation D w)| ≤ 2*c.hbar * (M * normAmp f) := by
    constructor
    · intro hNorm f hf
      have hF := hAnn f hf
      obtain ⟨w, hw⟩ := annularAmplitude_exists_label c.quantum hF (score_screen hF)
      refine ⟨w, hw, ?_⟩
      rw [hRead f w hw]
      apply mul_le_mul_of_nonneg_left _ hPos.le
      calc
        _ ≤ ‖pairAmp p f‖ := Complex.abs_im_le_norm _
        _ ≤ normAmp p * normAmp f := pair_bound hp hf.1
        _ ≤ M * normAmp f := mul_le_mul_of_nonneg_right hNorm (Real.sqrt_nonneg _)
    · intro hBound
      apply normAmp_le_of_annular_im_bound hp hM
      intro f hf
      obtain ⟨w, hw, hPrice⟩ := hBound f hf
      rw [hRead f w hw] at hPrice
      exact le_of_mul_le_mul_left hPrice hPos
  refine ⟨hTest (W.incident J) (W.incident_valid J) id (fun _ hf => hf) ?_,
    hTest (W.v J.slab) (X_zero_iff.mp ((W.core J.slab).1 0)) (toEnergy c)
      (fun _ hf => annular_toEnergy c hf) ?_⟩
  · intro f w hw
    change amplitude c.hbar w = f at hw
    rw [hWard w, hw, abs_mul, abs_of_pos hPos, ← pair_conj (W.incident J) f,
      Complex.conj_im, abs_neg]
  · intro f w hw
    rw [hWard w, hw, hEnergyPair, abs_mul, abs_of_pos hPos]

end QG.Scalar.Fields
