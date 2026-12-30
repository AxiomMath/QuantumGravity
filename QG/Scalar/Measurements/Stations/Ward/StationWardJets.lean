import QG.Scalar.Measurements.Stations.Ward.StationWardLowModes
import QG.Scalar.Measurements.Stations.Ward.StationWardWindowColumn

/-! Time derivatives on a smooth physical mode control both the infrared
sum and the high Fourier indices on the same cutoff. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

namespace StationRankCone

variable (C : StationRankCone D B θ u v H) (ψ : QuotientPoint → ℝ)

/-- The single-mode energy estimate on the time jets of each actual
Green reading. The degree weight is taken before the finite mode sum. -/
def WardJets (n m : ℕ) (A : ℝ) : Prop :=
  ∀ w : Label, Annular (amplitude c.hbar w) →
    ∀ Z, C.MasterRead (amplitude c.hbar w) Z → ∀ i : ModeIndex,
    ∀ q ∈ tsupport ψ, 0 < q.2 →
      ContDiffAt ℝ ∞ (fun t => Z i (t,q.2)) q.1 ∧
      ∀ j ≤ n, |iteratedDeriv j (fun t => Z i (t,q.2)) q.1| ≤
        A * xNorm m (energyData c w) / (1+(i.degree:ℝ))^n

/-- Mixed decay in degree and time frequency at arbitrary momentum. -/
def WardIndex (T : ℝ) (n m : ℕ) (A : ℝ) : Prop :=
  ∀ w : Label, Annular (amplitude c.hbar w) →
    ∀ Z, C.MasterRead (amplitude c.hbar w) Z → ∀ i : ModeIndex,
    ∀ k : ℤ, ∀ r > (0:ℝ),
      (1+1+(i.degree:ℝ)+|(k:ℝ)|)^n *
        ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r‖ ≤
          A * xNorm m (energyData c w)

end StationRankCone

/-- The same energy order applies to every low-frequency truncation. -/
theorem stationWardJetsLow (A : ℝ) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {ψ : QuotientPoint → ℝ} {m : ℕ},
    C.WardJets ψ 2 m A → C.WardLow ψ m K := by
  obtain ⟨K,hK,price⟩ := stationWardLowModes (2*A)
  refine ⟨K,hK,?_⟩
  intro c x e χ hχ a τ b p θ D B H u v C ψ m jets
  apply price
  intro w hw _ Z hZ j q hq pos
  have bound := (jets w hw Z hZ j q hq pos).2
  have value := bound 0 (by decide)
  have speed := bound 1 (by decide)
  rw [iteratedDeriv_zero] at value
  rw [iteratedDeriv_one] at speed
  exact (add_le_add value speed).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
