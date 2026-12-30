import QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Fields.Operators.Restart
import QG.Canonical.CarrierLabels
import QG.Boson.Cyclic

/-! Sharp amplitude control for a symplectic transfer bounded in energy. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem choose_energy_lift (c : Constants) (A : amplitudeSpace → amplitudeSpace)
    {C : ℝ}
    (h : ∀ y : Amp, ∀ hy : AmpCore c y, ∃ z : Amp, ∃ hz : AmpCore c z,
      A (amplitudePoint hy.2) = amplitudePoint hz.2 ∧ normAmp z ≤ C * normAmp y) :
    ∃ F : Amp → Amp, ∃ hF : ∀ y, AmpCore c y →
      AmpCore c (F y) ∧ normAmp (F y) ≤ C * normAmp y,
      ∀ y hy, A (amplitudePoint (hy : AmpCore c y).2) = amplitudePoint (hF y hy).1.2 := by
  classical
  choose z hz he hb using h
  let F (y : Amp) := if hy : AmpCore c y then z y hy else 0
  have hF (y : Amp) (hy : AmpCore c y) : AmpCore c (F y) ∧ normAmp (F y) ≤ C * normAmp y := by
    simp only [F, dite_eq_left hy]
    exact ⟨hz y hy, hb y hy⟩
  refine ⟨F, hF, fun y hy => ?_⟩
  have heq : F y = z y hy := dite_eq_left hy
  exact (he y hy).trans (Subtype.ext (congrArg (fun r => ampLp (toAmp c r)) heq.symm))

/-- Energy bounds for a symplectic equivalence and its inverse give the same
operator norm bound on the full physical amplitude space. -/
theorem high_energy_transfer (c : Constants) {T : amplitudeSpace ≃L[ℝ] amplitudeSpace}
    {C : ℝ} (hC : 0 < C) (hSym : ∀ x y, (⟪T x,T y⟫_ℂ).im = (⟪x,y⟫_ℂ).im)
    (hT : ∀ y : Amp, ∀ hy : AmpCore c y, ∃ z : Amp, ∃ hz : AmpCore c z,
      T (amplitudePoint hy.2) = amplitudePoint hz.2 ∧ normAmp z ≤ C * normAmp y)
    (hU : ∀ y : Amp, ∀ hy : AmpCore c y, ∃ z : Amp, ∃ hz : AmpCore c z,
      T.symm (amplitudePoint hy.2) = amplitudePoint hz.2 ∧ normAmp z ≤ C * normAmp y) :
    ‖T.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨F, hF, hFT⟩ := choose_energy_lift c T hT
  obtain ⟨G, hG, hGU⟩ := choose_energy_lift c T.symm hU
  have hs (v w : Amp) (hv : AmpCore c v) (hw : AmpCore c w) :
      (pairAmp (toAmp c (F v)) (toAmp c w)).im =
        (pairAmp (toAmp c v) (toAmp c (G w))).im := by
    rw [← amplitudePoint_inner (hF v hv).1.2 hw.2,
      ← amplitudePoint_inner hv.2 (hG w hw).1.2, ← hFT v hv, ← hGU w hw]
    simpa only [T.apply_symm_apply] using hSym (amplitudePoint hv.2)
      (T.symm (amplitudePoint hw.2))
  have hCoreBound (y : Amp) (hy : AmpCore c y) :
      ‖T (amplitudePoint hy.2)‖ ≤ C * ‖amplitudePoint hy.2‖ := by
    rw [hFT y hy]
    change ‖ampLp (toAmp c (F y))‖ ≤ C * ‖ampLp (toAmp c y)‖
    rw [ampLp_norm (hF y hy).1.2, ampLp_norm hy.2]
    exact Geometry.amplitude_transfer_full c hC hF hG hs y hy
  apply ContinuousLinearMap.opNorm_le_bound _ hC.le
  intro v
  change ‖T v‖ ≤ C * ‖v‖
  obtain ⟨f, hf, rfl⟩ := point_repr v
  obtain ⟨z, hz⟩ := label_approx c.quantum hf
  let hy (n : ℕ) : AmpCore c (energyData c (z n)) :=
    ⟨Canonical.CarrierLabels.smoothLabels c (z n), energy_toAmp c (z n)⟩
  have hInput : Tendsto (fun n => amplitudePoint (hy n).2) atTop (𝓝 (amplitudePoint hf)) := by
    apply tendsto_subtype_rng.mpr
    exact hz.congr fun n =>
      (ampLp_congr (hy n).2 (amplitude_valid c.quantum (z n)) (energy_toAmp_ae c (z n))).symm
  have hOutput : Tendsto (fun n => T (amplitudePoint (hy n).2)) atTop (𝓝 (T (amplitudePoint hf))) :=
    T.continuous.continuousAt.tendsto.comp hInput
  exact le_of_tendsto_of_tendsto hOutput.norm (hInput.norm.const_mul C)
    (Eventually.of_forall fun n => hCoreBound (energyData c (z n)) (hy n))

end QG.Scalar.Fields
