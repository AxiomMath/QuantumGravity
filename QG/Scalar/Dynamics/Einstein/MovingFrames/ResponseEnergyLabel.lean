import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleScreen
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! The order-one label norm controls the order-zero energy coordinates. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.BH.RegularFlow (Phase coordinates)
open Canonical.SmallBranch (coordinates_congr)
open QG.Scalar.Geometry (coordinates_add coordinates_smul coordinates_norm_le_xNorm x_add x_smul)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

/-- Screen and decode an order-one label before converting to energy coordinates. -/
theorem response_energy_label (c : Constants) :
    ∃ A : RealFrameAmbient →L[ℝ] Phase, (∀ v, ‖A v‖ ≤ Real.sqrt c.hbar * ‖v‖) ∧
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
        A (responseLabel 1 f) = coordinates 0 (toEnergy c f) := by
  obtain ⟨D, hD, hWeight, hAdd, hSmul, hDecode⟩ := response_middle_screen 1
  let F (v : RealFrameAmbient) := coordinates 0 (toEnergy c (D v))
  have hX (v : RealFrameAmbient) : X 0 (toEnergy c (D v)) :=
    (newton_energy_label c 0 (hD v) (hWeight v).1).1
  have hNorm (v : RealFrameAmbient) : ‖F v‖ ≤ Real.sqrt c.hbar * ‖v‖ :=
    (coordinates_norm_le_xNorm (hX v)).trans
      ((newton_energy_label c 0 (hD v) (hWeight v).1).2.trans
        (mul_le_mul_of_nonneg_left (hWeight v).2 (Real.sqrt_nonneg _)))
  let A : RealFrameAmbient →ₗ[ℝ] Phase :=
    { toFun := F
      map_add' := fun v w => by
        have he : toEnergy c (D (v + w)) =ᵐ[volume] toEnergy c (D v) + toEnergy c (D w) :=
          (hAdd v w).mono fun k hk => by
            simp only [toEnergy, weightedAmp, hk, Pi.add_apply, smul_add]
        exact (coordinates_congr (hX (v + w)) (x_add (hX v) (hX w)) he).trans
          (coordinates_add (hX v) (hX w))
      map_smul' := fun a v => by
        have he : toEnergy c (D (a • v)) =ᵐ[volume] a • toEnergy c (D v) :=
          (hSmul a v).mono fun k hk => by
            simp only [toEnergy, weightedAmp, hk, Pi.smul_apply]
            exact smul_comm _ _ _
        exact (coordinates_congr (hX (a • v)) (x_smul a (hX v)) he).trans
          (coordinates_smul a (hX v)) }
  refine ⟨A.mkContinuous _ hNorm, hNorm, ?_⟩
  intro f hf hw
  change F (responseLabel 1 f) = _
  apply coordinates_congr (hX (responseLabel 1 f)) (newton_energy_label c 0 hf hw).1
  exact (hDecode hw).mono fun k hk => by simp only [toEnergy, weightedAmp, responseLabel, hk]

/-- The energy-coordinate distance is controlled by the order-one norm of the label difference. -/
theorem response_energy_sub (c : Constants) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v)
    (huW : Amplitude (weightAmp (labelWeight 1) u))
    (hvW : Amplitude (weightAmp (labelWeight 1) v)) :
    ‖coordinates 0 (toEnergy c u) - coordinates 0 (toEnergy c v)‖ ≤
      Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (u - v)) := by
  obtain ⟨A, hNorm, hApply⟩ := response_energy_label c
  have hSub : responseLabel 1 (u - v) = responseLabel 1 u - responseLabel 1 v := by
    unfold responseLabel
    rw [weightAmp_sub, ampLp_sub huW hvW]
  have hw : Amplitude (weightAmp (labelWeight 1) (u - v)) := by
    rw [weightAmp_sub]
    exact amplitude_sub huW hvW
  rw [← hApply hu huW, ← hApply hv hvW, ← map_sub, ← hSub, ← ampLp_norm hw]
  exact hNorm _

end QG.Scalar.Dynamics.Einstein
