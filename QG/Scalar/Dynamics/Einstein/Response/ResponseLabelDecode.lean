import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleScreen
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBounds
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! Decode a weighted curve derivative while retaining its unweighted representative. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem response_label_read_map (D : RealFrameAmbient → Amp)
    (hD : ∀ z, Amplitude (D z)) (hAdd : ∀ z w, D (z + w) =ᵐ[volume] D z + D w)
    (hSmul : ∀ (s : ℝ) z, D (s • z) =ᵐ[volume] s • D z)
    (hBound : ∀ z, normAmp (D z) ≤ ‖z‖) :
    ∃ A : RealFrameAmbient →L[ℝ] RealFrameAmbient, ∀ z, A z = ampLp (D z) := by
  let F : RealFrameAmbient →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun z => ampLp (D z)
      map_add' := fun z w => by
        rw [← ampLp_add (hD z) (hD w)]
        exact ampLp_congr (hD _) (amplitude_add (hD z) (hD w)) (hAdd z w)
      map_smul' := fun s z => by
        change ampLp (D (s • z)) = s • ampLp (D z)
        rw [← ampLp_real_smul (hD z) s]
        exact ampLp_congr (hD _) (line_valid (hD z) s) (hSmul s z) }
  have hF (z : RealFrameAmbient) : ‖F z‖ ≤ 1 * ‖z‖ := by
    change ‖ampLp (D z)‖ ≤ _
    rw [ampLp_norm (hD z), one_mul]
    exact hBound z
  exact ⟨F.mkContinuous 1 hF, fun _ => rfl⟩

/-- A derivative in one weighted norm has a screened representative whose
unweighted image is the derivative of the unweighted curve. -/
theorem response_label_decode (m : ℕ) {x : ℝ → Amp} {u : ℝ}
    (h : ∀ᶠ t in 𝓝 u, Amplitude (x t) ∧ Amplitude (weightAmp (labelWeight m) (x t)))
    (hs : ContDiffAt ℝ 3 (fun t => ampLp (weightAmp (labelWeight m) (x t))) u)
    {k : ℕ} (hk : k ≤ 3) :
    ∃ d : Amp, Amplitude d ∧ Amplitude (weightAmp (labelWeight m) d) ∧
      ampLp d = iteratedDeriv k (fun t => ampLp (x t)) u ∧
      ampLp (weightAmp (labelWeight m) d) =
        iteratedDeriv k (fun t => ampLp (weightAmp (labelWeight m) (x t))) u := by
  obtain ⟨D, hD, hWeight, hAdd, hSmul, hDecode⟩ := response_middle_screen m
  let weight := weightAmp (labelWeight m)
  have hWeightEq {a b : Amp} (he : a =ᵐ[volume] b) : weight a =ᵐ[volume] weight b :=
    he.mono fun q hq => by simp only [weight, weightAmp, hq]
  obtain ⟨A, hA⟩ := response_label_read_map D hD hAdd hSmul fun z =>
    (bare_norm_le_weighted (hD z) m (hWeight z).1).trans (hWeight z).2
  obtain ⟨W, hW⟩ := response_label_read_map (fun z => weight (D z)) (fun z => (hWeight z).1)
    (fun z w => by simpa only [weight, weighted_amp_add] using hWeightEq (hAdd z w))
    (fun s z => by simpa only [weight, weightAmp_real_smul] using hWeightEq (hSmul s z))
    (fun z => (hWeight z).2)
  let X (t : ℝ) := ampLp (weight (x t))
  have hACurve : (fun t => A (X t)) =ᶠ[𝓝 u] (fun t => ampLp (x t)) :=
    h.mono fun t ht => (hA (X t)).trans (ampLp_congr (hD (X t)) ht.1 (hDecode ht.2))
  have hWCurve : (fun t => W (X t)) =ᶠ[𝓝 u] X :=
    h.mono fun t ht => (hW (X t)).trans (ampLp_congr (hWeight (X t)).1 ht.2 (hWeightEq (hDecode ht.2)))
  let v := iteratedDeriv k X u
  refine ⟨D v, hD v, (hWeight v).1, ?_, ?_⟩
  · calc
      ampLp (D v) = A v := (hA v).symm
      _ = iteratedDeriv k (fun t => A (X t)) u := (response_linear_derivative A hs hk).symm
      _ = _ := (hACurve.iteratedDeriv k).eq_of_nhds
  · calc
      ampLp (weight (D v)) = W v := (hW v).symm
      _ = iteratedDeriv k (fun t => W (X t)) u := (response_linear_derivative W hs hk).symm
      _ = _ := (hWCurve.iteratedDeriv k).eq_of_nhds

end QG.Scalar.Dynamics.Einstein
