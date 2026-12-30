import QG.Scalar.Dynamics.Einstein.Fluctuations.FirstSpin
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Reconstruction.ReconstructRank

/-! The comoving shear on arbitrary amplitude tests. The factor L in
the displaced centre cancels the inverse length in the kernel. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open private turnMajorant from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel
open private integral_firstLeg from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The two free legs are unweighted, uniformly in the physical
dilation. Only the incident centre pays the energy moment. -/
theorem kick_kernel {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (fun k : Space3 => poly 2 k * Real.sqrt ‖k‖) f) →
      ∀ u v : realFrameSpace, |(responseLargeKickQuadratic A hL f).B u v| ≤
        D * normAmp (weightAmp (fun k : Space3 => poly 2 k * Real.sqrt ‖k‖) f) * ‖u‖ * ‖v‖ := by
  obtain ⟨C,hC,hKernel⟩ := kernel A
  let w (k : Space3) := poly 2 k * Real.sqrt ‖k‖
  let P := Real.sqrt (∫ k, turnMajorant k ^ 2)
  let count : ℝ := Fintype.card (Spins 3)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  refine ⟨count * 6 * C * P, by positivity, ?_⟩
  intro L hL f hf hw u v
  obtain ⟨K,hK,hBound,_,hEval⟩ := hKernel hL
  let d := shift (dilate L (L • f))
  let g := dilate L⁻¹ (frameRep d)
  have hwL : Amplitude (weightAmp w (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hw L
  obtain ⟨hg,hgN⟩ := pullback_shift hL (line_valid hf L) (fun k => by simp [w, poly]) hwL
  rw [weightAmp_real_smul, normAmp_real_smul L hw, abs_of_pos hL] at hgN
  let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (K i) g (frameRep u) (frameRep v) p
  have hTerm (i : Spins 3) : |(I i).re| ≤
      6 * C * P * normAmp (weightAmp w f) * ‖u‖ * ‖v‖ := by
    refine (Complex.abs_re_le_norm _).trans ((energy_first_spin (i 0) (i 1) (i 2)
      (div_nonneg hC.le hL.le) (hK i) (hBound i) hg (frameRep_real u).1 (frameRep_real v).1).trans ?_)
    rw [frame_normAmp, frame_normAmp]
    calc
      _ ≤ 3 * (C/L) * P * (2 * (L * normAmp (weightAmp w f))) * ‖u‖ * ‖v‖ := by
        gcongr
      _ = _ := by field_simp; ring
  have he : (responseLargeKickQuadratic A hL f).B u v = ∑ i, (I i).re := by
    change (A.form d).B (dilationFrame hL u) (dilationFrame hL v) = _
    simpa only [integral_firstLeg, I, g] using hEval d u v
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hTerm i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count, w]
  ring

/-- The uniform impulse hypothesis of Radiation.broadImpulse_tangent. -/
theorem annular_kick_kernel {c : Constants} (A : Shear c) {f : Amp} (hf : Annular f) :
    ∃ K : ℝ, ∀ {l : ℝ} (hl : 0 < l) (u v : realFrameSpace),
      |(responseLargeKickQuadratic A hl f).B u v| ≤ K * ‖u‖ * ‖v‖ := by
  let w (k : Space3) := poly 2 k * Real.sqrt ‖k‖
  have hw : Amplitude (weightAmp w f) := (annular_weight_away (w := w) hf fun m k hk => by
    have hn : ContDiffAt ℝ m (fun z : Space3 => ‖z‖) k := contDiffAt_norm ℝ hk
    exact ((contDiffAt_const.add hn).pow 2).mul (hn.sqrt (norm_ne_zero_iff.mpr hk))).1
  obtain ⟨D,_,hD⟩ := kick_kernel A
  exact ⟨D * normAmp (weightAmp w f),fun hl => hD hl hf.1 hw⟩

end QG.Scalar.Dynamics.Einstein
