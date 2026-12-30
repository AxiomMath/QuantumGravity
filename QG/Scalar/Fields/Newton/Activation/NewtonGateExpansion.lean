import QG.Scalar.Fields.Newton.Activation.NewtonGateColumn
import QG.Scalar.Fields.Newton.Activation.NewtonJetTaylor
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialBudget
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedExpansion

/-! The signed expansion of the ordered slack gate, in the physical order
of its two measured trigonometric factors and its two steps. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- A single price before the edge and radius suffices for the complete
ordered gate. The length and all three angle readings use the same centre. -/
theorem newton_gate_expansion (c : Constants) (a h : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) (C B : ℝ) :
    ∃ D ≥ (1 : ℝ), ∀ (F : Profiles) (j : ℕ) (q r : ℝ) (p : ℝ[X]) {L : ℝ} {f : Amp}
      {M : Op completedHilbert} {m : Amp → ℝ}, 4 ≤ j → 1 ≤ L →
      NewtonSignedJet completedSectors c L f M m C →
      let z := fun y => newtonOrderedCenter c F j q r h y L
      let T := trialOrderedPhysicalSlack (RadialRegistration.base c) F j q r h a M
      IsSelfAdjoint T → ‖T‖ ≤ C₀ → |m f + trialOrderedLengthSymbol a h (z f)| ≤ C₀ →
      (∀ t ∈ Icc (-C₀) C₀, p.eval t ∈ Icc (0:ℝ) 1) →
      (∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀, |iteratedDeriv k p.eval t -
        iteratedDeriv k (fun u => Real.smoothTransition (h*u/a^3-1)) t| ≤ Real.exp (-8*(j:ℝ)^4)) →
      let test := fun (g : ℝ × ℝ × ℝ → ℝ) (b : ℝ) =>
        NewtonSignedJet completedSectors c L f
          (trialOrderedRead (RadialRegistration.base c) F j q r h g b)
          (fun y => g (z y)) B
      test (trialOrderedSineSymbol a) 1 → test (trialOrderedCosineSymbol a) 1 →
      test (trialOrderedDefectSymbol a h) 1 →
      test (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) →
      NewtonSignedJet completedSectors c L f
        (trialOrderedPhysicalGate (RadialRegistration.base c) F j q r h a p M)
        (fun y => newtonGateValue a h p (z y) (m y)) D := by
  obtain ⟨N,hN,budget⟩ := newton_polynomial_budget _ (newton_slack_smooth a h) C₀
  obtain ⟨A,_,poly⟩ := newton_jet_taylor completedSectors c hC₀ (by linarith : 0 ≤ N) (C+B)
  let K := newtonJetFactor completedSectors c
  let price := K*B*B + K*(K*(K*(K*B*B)*A)*B)*B
  refine ⟨max 1 price, le_max_left _ _, ?_⟩
  intro F j q r p L f M m hj hL mass z T hT hNorm hValue hRange hJets test sine cosine step len
  have hEx : Real.exp (-8*(j:ℝ)^4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have slack := poly p hL (mass.add len) hT hNorm hValue (.inl le_rfl)
    (fun s hs => (abs_of_nonneg (hRange s hs).1).trans_le
      ((hRange s hs).2.trans (by linarith only [hN])))
    (budget p j hj fun k hk t ht => (hJets k hk t ht).trans hEx)
  have correction := (((cosine.mul step hL).mul slack hL).mul step hL).mul cosine hL
  have gate := (sine.mul sine hL).add correction
  simp only [trialOrderedPhysicalGate, trialOrderedPhysicalSlack, movingOrderedWait_slack,
    movingOrderedWait_slackGate, newtonGateValue, pow_two]
  exact gate.mono (le_max_right _ _)

end QG.Scalar.Fields
