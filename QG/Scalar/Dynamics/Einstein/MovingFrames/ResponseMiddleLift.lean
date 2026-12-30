import QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode
import Mathlib.Analysis.Calculus.MeanValue

/-! Lift the signed middle displacement from order two to every label order. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local instance responseLiftInner : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

/-- One bounded linear map recovers the order-`m` displacement of any arc
whose velocities are supported within the radius-`6 * L` momentum ball. -/
theorem response_middle_lift {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    ∃ T : RealFrameAmbient →L[ℝ] RealFrameAmbient, ∀ (f v : ℝ → Amp),
      (∀ s j, Amplitude (weightAmp (labelWeight j) (f s))) →
      (∀ s ∈ Icc (-1 : ℝ) 1, Amplitude (v s) ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) (v s))) ∧
        (∀ᵐ k ∂volume, 6 * L < ‖k‖ → v s k = 0) ∧
        ∀ j, HasDerivAt (fun r => ampLp (weightAmp (labelWeight j) (f r)))
          (ampLp (weightAmp (labelWeight j) (v s))) s) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ampLp (weightAmp (labelWeight m) (f s)) =
        ampLp (weightAmp (labelWeight m) (f 0)) +
          T (ampLp (weightAmp (labelWeight 2) (f s)) - ampLp (weightAmp (labelWeight 2) (f 0))) := by
  have hB : 0 < 6 * L := mul_pos (by norm_num) (zero_lt_one.trans_le hL)
  obtain ⟨_, D, _, _, _, _, hRecover⟩ := newton_arc_decode 2 hB
  let _ : screenSpace.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace screenSpace
  let P := screenSpace.orthogonalProjectionOnto
  let T := (D m).comp P
  refine ⟨T, ?_⟩
  intro f v _ hArc
  let W (j : ℕ) (g : Amp) := ampLp (weightAmp (labelWeight j) g)
  have hVelocity (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : T (W 2 (v s)) = W m (v s) := by
    obtain ⟨hv, hWeighted, hSupport, _⟩ := hArc s hs
    let u : screenSpace := ⟨W 2 (v s), by
      change ∀ᵐ k ∂volume, Screen k (frameRep (W 2 (v s)) k)
      filter_upwards [frameRep_ampLp (hWeighted 2), (hWeighted 2).2] with k he hk
      rwa [he]⟩
    have hProj : P (W 2 (v s)) = u :=
      screenSpace.orthogonalProjectionOnto_mem_subspace_eq_self u
    change D m (P (W 2 (v s))) = W m (v s)
    rw [hProj]
    exact hRecover u (v s) hv hWeighted hSupport rfl m
  let F (s : ℝ) := W m (f s) - T (W 2 (f s) - W 2 (f 0))
  have hDeriv (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : HasDerivAt F 0 s := by
    have hd := (hArc s hs).2.2.2
    have hTwo : HasDerivAt (fun r => W 2 (f r) - W 2 (f 0)) (W 2 (v s)) s :=
      (hd 2).sub_const (W 2 (f 0))
    have hDiff := (hd m).sub (T.hasFDerivAt.comp_hasDerivAt s hTwo)
    change HasDerivAt F (W m (v s) - T (W 2 (v s))) s at hDiff
    simpa only [hVelocity s hs, sub_self] using hDiff
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  intro s hs
  have hNorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (hDeriv t ht).hasDerivWithinAt) (fun _ _ => by rw [norm_zero])
    (convex_Icc (-1 : ℝ) 1) hZero hs
  rw [zero_mul] at hNorm
  have hEq : F s = F 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))
  have hInitial : F 0 = W m (f 0) := by simp only [F, sub_self, map_zero, sub_zero]
  exact sub_eq_iff_eq_add.mp (hEq.trans hInitial)

end QG.Scalar.Dynamics.Einstein
