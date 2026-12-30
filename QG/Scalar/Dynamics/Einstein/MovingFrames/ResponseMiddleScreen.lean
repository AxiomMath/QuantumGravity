import QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode

/-! Decode screened representatives at a single weighted order. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private arcLabelWeight_ge_one from QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode
open private faceGreen_weight_bounded from QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local instance : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

/-- Screen an ambient vector and divide its representative by the fixed
label weight. Reweighting recovers the orthogonal projection. -/
theorem response_middle_screen (m : ℕ) :
    ∃ D : RealFrameAmbient → Amp, (∀ x, Amplitude (D x)) ∧
      (∀ x, Amplitude (weightAmp (labelWeight m) (D x)) ∧
        normAmp (weightAmp (labelWeight m) (D x)) ≤ ‖x‖) ∧
      (∀ x y, D (x + y) =ᵐ[volume] D x + D y) ∧
      (∀ (t : ℝ) x, D (t • x) =ᵐ[volume] t • D x) ∧
      ∀ {f : Amp}, Amplitude (weightAmp (labelWeight m) f) →
        D (ampLp (weightAmp (labelWeight m) f)) =ᵐ[volume] f := by
  let _ : CompleteSpace screenSpace := screenComplete
  let _ : screenSpace.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace screenSpace
  let P := screenSpace.orthogonalProjectionOnto
  let q (k : Space3) := (labelWeight m k)⁻¹
  let D (x : RealFrameAmbient) := weightAmp q (frameRep (P x))
  have hWeight (k : Space3) : 0 < labelWeight m k :=
    zero_lt_one.trans_le (arcLabelWeight_ge_one m k)
  have hBound (k : Space3) : |q k| ≤ 1 := by
    change |(labelWeight m k)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (hWeight k).le)]
    exact inv_le_one_of_one_le₀ (arcLabelWeight_ge_one m k)
  refine ⟨D, fun x => (faceGreen_weight_bounded (LabelBounds.measurable_labelWeight m).inv
    zero_le_one hBound (screen_valid (P x))).1, ?_, ?_, ?_, ?_⟩
  · intro x
    have hCancel : weightAmp (labelWeight m) (D x) = frameRep (P x) := by
      funext k
      change labelWeight m k • ((labelWeight m k)⁻¹ • frameRep (P x) k) = _
      exact smul_inv_smul₀ (hWeight k).ne' _
    rw [hCancel, ← ampLp_norm (screen_valid (P x)), screen_rep]
    exact ⟨screen_valid (P x), screenSpace.norm_orthogonalProjectionOnto_apply_le x⟩
  · intro x y
    change weightAmp q (frameRep (P (x + y))) =ᵐ[volume] D x + D y
    rw [map_add]
    filter_upwards [frameRep_add (P x : RealFrameAmbient) (P y : RealFrameAmbient)] with k hk
    change (q k : ℂ) • frameRep ((P x : RealFrameAmbient) + (P y : RealFrameAmbient)) k = _
    simp only [D, weightAmp, Pi.add_apply, hk, smul_add]
  · intro t x
    change weightAmp q (frameRep (P (t • x))) =ᵐ[volume] t • D x
    rw [map_smul]
    filter_upwards [frameRep_smul (t : ℂ) (P x : RealFrameAmbient)] with k hk
    change (q k : ℂ) • frameRep ((t : ℂ) • (P x : RealFrameAmbient)) k = _
    change (q k : ℂ) • frameRep ((t : ℂ) • (P x : RealFrameAmbient)) k =
      (t : ℂ) • ((q k : ℂ) • frameRep (P x) k)
    rw [hk, Pi.smul_apply, smul_comm]
  · intro f hf
    have hMem : ampLp (weightAmp (labelWeight m) f) ∈ screenSpace := by
      change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp (weightAmp (labelWeight m) f)) k)
      filter_upwards [frameRep_ampLp hf, hf.2] with k he hs
      rwa [he]
    have hP : P (ampLp (weightAmp (labelWeight m) f)) = ⟨_, hMem⟩ :=
      screenSpace.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hMem⟩
    change weightAmp q (frameRep (P (ampLp (weightAmp (labelWeight m) f)))) =ᵐ[volume] f
    rw [hP]
    change weightAmp q (frameRep (ampLp (weightAmp (labelWeight m) f))) =ᵐ[volume] f
    filter_upwards [frameRep_ampLp hf] with k hk
    change (labelWeight m k)⁻¹ • frameRep (ampLp (weightAmp (labelWeight m) f)) k = f k
    rw [hk]
    exact inv_smul_smul₀ (hWeight k).ne' _

end QG.Scalar.Dynamics.Einstein
