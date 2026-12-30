import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceFilter
import QG.Boson.FreeFlight

/-! Free flight preserves the strength estimates in every weighted label norm. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Records.OldRegister (legMultiply legMultiply_ae)

set_option autoImplicit false

private def responseFlightPhase (s : ℝ) (k : Space3) : ℂ :=
  Complex.exp (-Complex.I * (s * ‖k‖ : ℝ))

private theorem responseFlightPhase_norm (s : ℝ) (k : Space3) :
    ‖responseFlightPhase s k‖ = 1 := by
  simp [responseFlightPhase, Complex.norm_exp, Complex.mul_re]

private theorem responseFlightPhase_memLp (s : ℝ) :
    MemLp (responseFlightPhase s) ∞ volume := by
  have h : Continuous (responseFlightPhase s) := by
    unfold responseFlightPhase
    fun_prop
  exact memLp_top_of_bound h.aestronglyMeasurable 1
    (ae_of_all _ fun k => (responseFlightPhase_norm s k).le)

private def responseFlightMap (s : ℝ) : RealFrameAmbient →L[ℝ] RealFrameAmbient :=
  (legMultiply (responseFlightPhase_memLp s)).restrictScalars ℝ

private theorem responseFlightMap_norm (s : ℝ) (v : RealFrameAmbient) :
    ‖responseFlightMap s v‖ = ‖v‖ := by
  have hNorm : ∀ᵐ k ∂volume, ‖responseFlightMap s v k‖ = ‖v k‖ := by
    filter_upwards [legMultiply_ae (responseFlightPhase_memLp s) v] with k hk
    change ‖legMultiply (responseFlightPhase_memLp s) v k‖ = _
    rw [hk, norm_smul, responseFlightPhase_norm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hk => hk.le))
    (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ hk => hk.ge))

private theorem responseFlightMap_apply (s : ℝ) {f : Amp} (hf : Amplitude f) :
    responseFlightMap s (ampLp f) = ampLp (freeFlight s f) := by
  apply frameRep_ext
  filter_upwards [legMultiply_ae (responseFlightPhase_memLp s) (ampLp f),
    frameRep_ampLp hf, frameRep_ampLp (freeFlight_valid s hf)] with k hMul hInput hOutput
  funext i
  change legMultiply (responseFlightPhase_memLp s) (ampLp f) k i =
    frameRep (ampLp (freeFlight s f)) k i
  rw [hMul, hOutput]
  change responseFlightPhase s k * frameRep (ampLp f) k i = freeFlight s f k i
  rw [hInput]
  rfl

private theorem response_weight_flight (m : ℕ) (s : ℝ) (f : Amp) :
    weightAmp (labelWeight m) (freeFlight s f) = freeFlight s (weightAmp (labelWeight m) f) := by
  funext k i
  simp only [weightAmp, freeFlight, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

variable {G : ℕ → ℝ} {x : ℕ → ℝ → Amp}

/-- Fixed free flight preserves the price constant at every label order. -/
theorem ResponseCurve.flight (h : ResponseCurve G x) (s : ℝ) :
    ResponseCurve G (fun n t => freeFlight s (x n t)) := by
  have hNear (m n : ℕ) (u : ℝ) (hu : |u| < responseWidth (G n))
      (hn : ∀ t, |t| < responseWidth (G n) →
        Amplitude (weightAmp (labelWeight m) (x n t))) :
      (fun t => responseFlightMap s (responseLabel m (x n t))) =ᶠ[𝓝 u]
        (fun t => responseLabel m (freeFlight s (x n t))) := by
    filter_upwards [response_near hu] with t ht
    change _ = ampLp (weightAmp (labelWeight m) (freeFlight s (x n t)))
    rw [response_weight_flight]
    exact responseFlightMap_apply s (hn t ht)
  constructor
  · filter_upwards [h.regular] with n hn u hu
    refine ⟨freeFlight_valid s (hn u hu).1, fun m => ⟨?_, ?_⟩⟩
    · rw [response_weight_flight]
      exact freeFlight_valid s ((hn u hu).2 m).1
    · exact ((responseFlightMap s).contDiff.contDiffAt.comp u ((hn u hu).2 m).2)
        |>.congr_of_eventuallyEq (hNear m n u hu (fun t ht => ((hn t ht).2 m).1)).symm
  · intro m
    obtain ⟨D, hD, hp⟩ := h.price m
    refine ⟨D, hD, ?_⟩
    filter_upwards [h.regular, hp] with n hn hb u hu
    have hNorm (v : RealFrameAmbient) : ‖responseFlightMap s v‖ ≤ 1 * ‖v‖ := by
      rw [responseFlightMap_norm, one_mul]
    simpa only [one_mul] using
      (((hb u hu).map (responseFlightMap s) hNorm zero_le_one).congr
        (hNear m n u hu (fun t ht => ((hn t ht).2 m).1)))

end QG.Scalar.Dynamics.Einstein
