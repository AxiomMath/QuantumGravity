import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleWick
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickAction
import QG.Scalar.Integration.Calibration.SelectedCenteredGraph
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone

/-! The two ordinary graph estimates for the moving impulse in `sp:II:dy:ideal`. The
pulled-back Wick kernel costs one weighted norm with the logarithmic price computed on the
physical shear. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private thirdEnergyDifference from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {H : Hilbert} {f : ℕ → Amp} {s : ResponseScale}

/-- Total along a length sequence, with only the eventual positive
branch used in the graph and expansion tests. -/
def scaleKickForm (A : Shear c) (l : ℝ) (g : Amp) : WickForm :=
  if hl : 0 < l then responseLargeKickQuadratic A hl g
  else responseLargeKickQuadratic A one_pos g

theorem ScaleLabel.kick_control (hf : ScaleLabel s.L f) (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) :
    let E := (S.fock c.hbar).energy
    let P := fun n => scaleKickForm A (s.L n) (f n)
    ∃ K : ℕ → ℕ → ℝ,
      (∀ᶠ n in atTop, (P n).GraphControl S B E (K n)) ∧
      (∀ j ε, 0 < (ε : ℝ) → ∀ᶠ n in atTop, K n j ≤ (s.L n)^ε) ∧
      ∀ᶠ n in atTop, ∀ r t : ℝ, ∃ z : ℂ, ∀ v ∈ (E.power 1).domain,
        thirdEnergyDifference E ((P n).action S B) r t v = z • v := by
  intro E P
  obtain ⟨C,hC,hGraph⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_graphControl A S (S.energyScale c.quantum)
  let m (j : ℕ) := 2*(j+2)
  let K (n j : ℕ) := C j * scaleCost (s.L n)^(m j) * normAmp (weightAmp (labelWeight (m j)) (f n))
  have hK : ∀ᶠ n in atTop, (P n).GraphControl S B E (K n) := by
    filter_upwards [hf.valid,s.large.eventually_gt_atTop 0] with n hn hl
    dsimp only [P,scaleKickForm]
    rw [dite_eq_left hl]
    exact hGraph B hl hn.1 hn.2
  refine ⟨K,hK,?_,?_⟩
  · intro j ε hε
    have hLog : ∀ᶠ l : ℝ in atTop, scaleCost l ^ m j ≤ (C j)⁻¹ * l ^ (ε/2) := by
      simpa only [mul_one] using
        scaleCost_pow_eventually_le one_pos (half_pos hε) (inv_pos.mpr (hC j)) (m j)
    filter_upwards [s.large.eventually hLog, hf.size (m j) (ε/2) (half_pos hε),
      s.large.eventually_gt_atTop 0] with n hLog hSize hl
    have hBound : C j * scaleCost (s.L n)^(m j) ≤ (s.L n)^(ε/2) := by
      simpa only [← mul_assoc,mul_inv_cancel₀ (hC j).ne',one_mul] using
        mul_le_mul_of_nonneg_left hLog (hC j).le
    exact (mul_le_mul hBound hSize (Real.sqrt_nonneg _) (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [← Real.rpow_add hl,add_halves])
  · obtain ⟨_,_,hPhysical⟩ := A.quadratic_graphControl S B (S.energyScale c.quantum)
    filter_upwards [hf.valid,s.large.eventually_gt_atTop 0,hK] with n hn hl hControl
    let g := s.L n • f n
    have hg : Amplitude g := line_valid hn.1 _
    have hw : Amplitude (weightAmp (labelWeight 0) g) := by
      dsimp only [g]
      rw [weightAmp_real_smul]
      exact line_valid (hn.2 0) _
    have hPhysicalG := hPhysical _ (dilate_valid hl hg)
      (response_dilated_label_weight_positive hl hg 0 hw).1
    simp only [P,scaleKickForm,dite_eq_left hl] at hControl ⊢
    exact QG.Scalar.Integration.selected_pullback_thirdScalar A S B hl _ hPhysicalG hControl

end QG.Scalar.Fields
