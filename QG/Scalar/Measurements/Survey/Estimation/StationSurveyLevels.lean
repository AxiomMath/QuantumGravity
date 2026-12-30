import QG.Scalar.Measurements.Survey.Estimation.StationSurveyOccupied
import QG.Scalar.Measurements.Stations.StationNetworkTail
import QG.Scalar.Measurements.Survey.Estimation.SeedSurvey

/-! Select a common first level before fixing the writer inputs, masks
and stops. The price and every survey estimate hold on the same states. -/

noncomputable section

open Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Geometry.Dirichlet
open ScalarModel.Stations (frequency)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {H : Harmonics}
    {b τ C : ℝ} {p : Param} {P : Prior e χ b H}

/-- All commands may use the same first index. Each interior constant
can depend on its compact set and jet order, even when that set is
chosen after the network. -/
structure StationSurveyLevels (U : Network w S P) : Prop where
  sound : ∀ n L l, Sound (U.system n L l) (U.δ n)
  approximations : ∀ n L l, let A := U.system n L l
    (∀ β, (A.write β).approximationError ≤ U.δ n) ∧
    ∀ d, (A.get d).approximationError ≤ U.δ n ∧ (A.pilot d).localizationError ≤ U.δ n
  calibrated : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ (h : ℝ → ℝ) (m : Fin 6 → ℝ → ℝ) (K : Fin 6 → ℝ) (design : Canonical.PilotSettings.Design),
      ∀ n L l d, let T := (U.system n L l).pilot d
        T.h₀ = h ∧ T.design = design ∧ Calibrated S T (ε n) ∧
          ∀ i, T.K i = K i * frequency (U.N n) i ∧ (T.arms i 0).sample = m i
  reached : ∀ n L l d β ρ σ, let A := U.system n L l
    let T := A.pilot d
    Reduced (atPilot T (A.write β)) ρ σ →
      PilotPrice T σ (stateMean (A.write β).field x.D.energy) ∧ Accuracy T β σ ∧
      ∀ M, T.disk ∈ M → (A.get d).placementLoss β M σ ≤ U.δ n
  interior : ∀ K, interiorCompact P K → ∀ j, ∃ D > (0:ℝ), ∀ n L l d β ρ σ,
    let A := U.system n L l
    let T := A.pilot d
    Reduced (atPilot T (A.write β)) ρ σ →
      fitsInterior T σ β K j (D * (U.N n : ℝ)^(-4 : ℤ))

/-- The seed tube gives the interior estimates directly from accuracy.
This avoids selecting a new tail for each requested geometric test. -/
theorem SeedBox.surveyLevels (B : SeedBox e hχ b τ p)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {hτ : 0 < τ}
    {V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C}
    {I : Band} {hI : I.B ≤ 7*b/8}
    {U : Network w S (B.prior hτ V I hI)} (survey : Survey U) :
    ∃ q, Survey (stationNetworkTail U q) ∧ StationSurveyLevels (stationNetworkTail U q) := by
  obtain ⟨ε,hε,h,m,K,design,tests⟩ := survey.1
  obtain ⟨q,hq⟩ := eventually_atTop.mp (U.delivery.and (U.approximations.and tests))
  have all (i : ℕ) := hq (i+q) (Nat.le_add_left ..)
  let W := stationNetworkTail U q
  have reached (n L l d β ρ) :
      let A := W.system n L l
      let T := A.pilot d
      ∀ σ, Reduced (atPilot T (A.write β)) ρ σ →
        PilotPrice T σ (stateMean (A.write β).field x.D.energy) ∧ Accuracy T β σ ∧
        ∀ M, T.disk ∈ M → (A.get d).placementLoss β M σ ≤ W.δ n := by
    obtain ⟨σ,hσ,accuracy,_⟩ := ((all n).2.2 L l d).2.2.2.2 β ρ
    exact stationSurveyOccupied (W.system n L l) ((all n).1 L l) d β ρ hσ accuracy
  refine ⟨q,stationNetworkTail_survey survey q,fun n => (all n).1,fun n => (all n).2.1,
    ⟨fun i => ε (i+q),hε.comp (tendsto_add_atTop_nat q),h,m,K,design,?_⟩,reached,?_⟩
  · intro n L l d
    obtain ⟨hh,hd,cal,arms,_⟩ := (all n).2.2 L l d
    exact ⟨hh,hd,cal,arms⟩
  intro region inside j
  obtain ⟨D,hD,fit⟩ := fitsInterior_of_seed_tube (w := w)
    (P := B.prior hτ V I hI) E hLift hRadius B.opened B.covers B.label
    B.spans B.tracks inside j W.C
  exact ⟨D,hD,fun n L l d β ρ σ hσ =>
    fit _ β σ le_rfl (reached n L l d β ρ σ hσ).2.1⟩

end QG.Scalar.Measurements.Stations
