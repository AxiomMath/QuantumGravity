import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArc
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleLift
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleOperator

/-! Remove the comoving dilation inside the time derivative. The
band-limited increment is a fixed linear image of its order-two
representative, simultaneously for all strengths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {I : ℕ → Finset ℕ} {L : ℕ → ℝ}
    {x : ℕ → ℝ → Amp} {f : ℕ → ℝ → ℝ → Amp}

private theorem response_unscale {l : ℝ} (hl : 1 ≤ l) {p : ℝ → Amp} (m : ℕ)
    (hp : ∀ s, Amplitude (weightAmp (labelWeight m) (p s))) {v : Amp} {s : ℝ}
    (hd : HasDerivAt (fun t => responseLabel m (l • p t)) (responseLabel m v) s) :
    HasDerivAt (fun t => responseLabel m (p t)) (l⁻¹ • responseLabel m v) s := by
  apply (hd.const_smul l⁻¹).congr_of_eventuallyEq
  exact .of_forall fun t => by
    change responseLabel m (p t) = l⁻¹ • responseLabel m (l • p t)
    simp only [responseLabel,weightAmp_real_smul,ampLp_real_smul (hp t),
      inv_smul_smul₀ (zero_lt_one.trans_le hl).ne']

theorem ResponseArc.equation (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ n in atTop, ∃ B : RealFrameAmbient →L[ℝ] RealFrameAmbient →L[ℝ] RealFrameAmbient,
      ‖B‖ ≤ responseRoot W (L n) ∧
      ∀ u, |u| < responseWidth (responseRoot W (L n)) →
        let y := fun t => responseLabel m (f n u t)
        y 0 = responseLabel m (x n u) ∧
        ∀ s ∈ Icc (-1:ℝ) 1, ‖y s‖ ≤ 2 * ‖responseLabel m (x n u)‖ ∧
          HasDerivAt y (B (y s) (y s)) s := by
  filter_upwards [h.motion,h.entry.regular,h.growth m,hL.eventually (response_middle_operator C hw hm)]
    with n ⟨hl,hn⟩ hReg hGrowth hop
  obtain ⟨B,hB,he⟩ := hop (I n) hl
  refine ⟨B,hB,fun u hu => ?_⟩
  obtain ⟨hf,h₀,hW,hd⟩ := hn u hu
  refine ⟨congrArg (responseLabel m) h₀,fun s hs => ?_⟩
  constructor
  · change ‖responseLabel m (f n u s)‖ ≤ _
    rw [responseLabel,responseLabel,ampLp_norm (hW s m),ampLp_norm ((hReg u hu).2 m).1]
    exact hGrowth u hu s hs
  · have hEq : B (responseLabel m (f n u s)) (responseLabel m (f n u s)) =
        (L n)⁻¹ • responseLabel m (middleSpeed C w (I n) hl (hf s)) := he (hf s) (hW s m)
    rw [hEq]
    exact response_unscale hl m (fun r => hW r m) (hd s hs m)

theorem ResponseArc.lift (h : ResponseArc C w W I L x f) :
    ∀ᶠ n in atTop, ∀ m, ∃ T : RealFrameAmbient →L[ℝ] RealFrameAmbient,
      ∀ u, |u| < responseWidth (responseRoot W (L n)) → ∀ s ∈ Icc (-1:ℝ) 1,
        responseLabel m (f n u s) = responseLabel m (x n u) +
          T (responseLabel 2 (f n u s) - responseLabel 2 (x n u)) := by
  filter_upwards [h.motion] with n ⟨hl,hn⟩ m
  obtain ⟨T,hT⟩ := response_middle_lift hl m
  refine ⟨T,fun u hu => ?_⟩
  obtain ⟨hf,h₀,hW,hd⟩ := hn u hu
  let v (s : ℝ) := middleSpeed C w (I n) hl (hf s)
  have hV := hT (f n u) (fun s => (L n)⁻¹ • v s) hW
  rw [← h₀]
  apply hV
  intro s hs
  obtain ⟨ha,hb,hc⟩ := middle_support C w (I n) hl (hf s)
  refine ⟨line_valid ha _,fun j => ?_,?_,fun j => ?_⟩
  · rw [weightAmp_real_smul]
    exact line_valid (hb j) _
  · filter_upwards [hc] with k hk hk'
    simp only [Pi.smul_apply,v,hk hk',smul_zero]
  · rw [weightAmp_real_smul,ampLp_real_smul (hb j)]
    exact response_unscale hl j (fun r => hW r j) (hd s hs j)

end QG.Scalar.Dynamics.Einstein
