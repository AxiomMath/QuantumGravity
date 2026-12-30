import QG.Scalar.Measurements.Survey.Estimation.PilotPlanTable

/-! The remaining physical calibration tests for the enabled pilot. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations.PilotPlanTable

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm domain)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {D : PilotPrediction w P N L C} (A : PilotPlanTable D)

/-- A common sample on the physical grid is the actual sample on every
installed branch, including the zero record. -/
theorem plan_sample {m : Fin 6 → ℝ → ℝ}
    (hSample : ∀ i (u : ↥D.grid), (D.arms i u.val).sample = m i) (i : Fin 6) (r : Record) :
    (A.plan.arms i r).sample = m i := hSample i (D.predictedGridPoint i r)

theorem plan_calibrated (hN : 0 < N) {ε : ℝ} {m : Fin 6 → ℝ → ℝ}
    (hFlight : ∀ i (u : ↥D.grid), Flight P A.disk (D.arms i u.val) N C u.val (A.sites i u))
    (hPaired : ∀ i r, pairedFlight D.S A.plan i r)
    (hBand : ∀ i r (β : P.box), returnedBand D.S A.plan i r β)
    (hSample : ∀ i (u : ↥D.grid), (D.arms i u.val).sample = m i)
    (hRim : ∀ i : Fin 6, i.val < 2 → ∀ (u : ↥D.grid) (β : P.box),
      QG.Canonical.Stations.rim D.S A.plan i (D.arms i u.val) β ε)
    (hRank : ∀ r ∈ A.plan.records, ∀ (l : Fin 3) (β : P.box), β.val ∈ domain A.plan l r →
      let a := fun γ => (QG.Canonical.Stations.phase D.S P (A.plan.arms (leftArm l) r) γ,
        QG.Canonical.Stations.phase D.S P (A.plan.arms (rightArm l) r) γ)
      DifferentiableAt ℝ a β.val ∧ (fderiv ℝ a β.val).ker = ⊥) : Calibrated D.S A.plan ε := by
  apply PilotPrediction.calibrated A.plan_matches hN _ hRank
  intro i r
  let u := D.predictedGridPoint i r
  exact ⟨fun _ => hFlight i u, hPaired i r, hBand i r,
    (A.plan_sample hSample i r).trans (A.plan_sample hSample i 0).symm,
    fun hi => hRim i hi u⟩

end QG.Scalar.Measurements.Stations.PilotPlanTable
