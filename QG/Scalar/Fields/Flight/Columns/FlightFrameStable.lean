import QG.Scalar.Fields.Flight.Columns.FlightFrameWeighted

/-! Componentwise residual bounds after orthogonal screen projection. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 600000

theorem flight_frame_stable {v : amplitudeSpace} {g : Amp} (hg : Amplitude g) {F : Amp}
    (hv : ∀ᵐ k ∂volume, frameRep v.val k = radialMeshFibreProjection k (F k))
    {r H : ℝ} (hH : 0 ≤ H)
    (h : ∀ a, let q := fun k => F k a - (r:ℂ) * g k a
      MemLp q 2 volume ∧ (∫ k, ‖q k‖^2) ≤ H^2) :
    ‖v - r • amplitudePoint hg‖ ≤ Real.sqrt (Fintype.card Component) * H := by

  have hReal : (r • amplitudePoint hg : amplitudeSpace) = (r : ℂ) • amplitudePoint hg := by
    apply Subtype.ext
    change r • ampLp g = (r : ℂ) • ampLp g
    exact (Complex.coe_smul r (ampLp g)).symm
  rw [hReal]
  have hV : Amplitude (frameRep v.val) := ⟨fun a =>
    (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp v.val,v.property⟩
  have hG := amplitude_smul (r:ℂ) hg
  have hEstimate := (flight_frame_weighted hV hG hv (w := fun _ => 1) measurable_const hH
    (fun a => by simpa only [one_smul,Pi.smul_apply,smul_eq_mul] using h a)).2
  have hOne (z : Amp) : weightedAmp z (fun _ => 1) = z := by
    funext k
    exact one_smul ℝ (z k)
  rw [hOne,← ampLp_norm (amplitude_sub hV hG),ampLp_sub hV hG,
    ampLp_smul _ hg,frameRep_ext (frameRep_ampLp hV)] at hEstimate
  exact hEstimate

end QG.Scalar.Fields
