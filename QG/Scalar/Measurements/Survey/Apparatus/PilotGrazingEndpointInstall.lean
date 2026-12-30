import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingEndpointGeometry
import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

/-! Original finite-cut endpoint installation with a common compact bank. -/

noncomputable section
open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Canonical.PilotSettings

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C K ε : ℝ}

/-- The compact reciprocal envelope and the original frequency and angular
tests give the geometric clauses of the actual finite-cut window. The
operator and occupation tests are the literal ones of the same arm. -/
theorem literalGrazing_endpointWindow_of_compactBank
    (a : Arm w L) (prediction : P.box) (disk : Fin 5) (y p : ℝ → Space3)
    (u : ℝ → ℝ) (d : ℝ) (E : BumpFrame w) (band : Annulus)
    (hDate : d ∈ Icc a.start a.stop) (hDates : bumpDates u d ⊆ Icc a.start a.stop)
    (hSize : 0 < E.n ∧ (E.n : ℝ) ≤ C*(N:ℝ)^(3/4:ℝ))
    (hLabels : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (hDrive : ∀ t ∈ bumpDates u d, a.cut t = E.cut ∧
      a.axis t ∈ Submodule.span ℝ (range (E.q K) ∪ range (E.p K)) ∧
      a.axis t = synthesis (E.q K) (E.p K) (E.coefficients t) ∧
      linearCut E.frame (E.coefficients t) (C*a.P) E.cut (E.cut * a.generator t * E.cut))
    (hNumber : ∀ (n : Fin E.n → ℕ) v, E.cut (E.frame.V n v) =
      if (∑ j, (n j : ℝ)) ≤ C*a.P then E.frame.V n v else 0)
    {S : Set Space3} {ℓ R : ℝ} (hR : ∀ q ∈ S, ‖q‖ ≤ R) (hRadius : |ℓ| * R < C/N)
    (hTensor : ∀ j, tensorSite (E.tensor j) ⊆ grazingDilatedSupport S (y d) ℓ)
    (hFit : StationPlacement.fits (P.D prediction.val) (P.D prediction.val).domain
      (Ioc 0 (P.D prediction.val).rim) (P.disks disk) (C*b/N) (bumpDates u d)
      (fun _ => grazingDilatedSupport S (y d) ℓ))
    (hFrequency : ∀ j, frequencyTail ε (pairedCarriers (p d) (C*K/N)) (E.q K j) ∧
      frequencyTail ε (pairedCarriers (p d) (C*K/N)) (E.p K j))
    (hAngular : ∀ j, angularTail H ε band (E.q K j) ∧ angularTail H ε band (E.p K j)) :
    EndpointWindow P disk N C K ε a prediction y p u d E band := by
  apply literalGrazing_endpointWindow a prediction disk y p u d E band
    hDate hDates hSize hLabels hDrive hNumber
  intro j
  obtain ⟨δ,hδ,hLayer⟩ := hFit
  exact ⟨fun q hq => mem_ball.mpr
      ((pilotGrazing_scaledSupport_dist_le hR (hTensor j hq)).trans_lt hRadius),
    (hFrequency j).1,(hFrequency j).2,(hAngular j).1,(hAngular j).2,
    δ,hδ,fun t ht => ⟨(hLayer t ht).1,(hTensor j).trans (hLayer t ht).2⟩⟩

end QG.Scalar.Laboratory.NativePilotAdmission
