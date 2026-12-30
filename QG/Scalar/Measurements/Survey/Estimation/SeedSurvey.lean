import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.Stations.IncomingFit

/-! Interior part of the survey on the selected installation. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations.SeedBox

open Canonical.Stations
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ C : ℝ} {center : Param} {H : Harmonics}

/-- The second conjunct of Survey follows on the same reduced states as
the parameter test. The constant is uniform in the system index, physical
scale, choice of disk, true parameter and input message. -/
theorem survey_interior (B : SeedBox e hχ b τ center)
    (A : StationaryEnergy c) (hLift : e.lift = A.lift) (hRadius : e.radius ≤ A.radius)
    {hτ : 0 < τ}
    {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C}
    {I : Band} {hI : I.B ≤ 7*b/8}
    (U : Network w S (B.prior hτ V I hI))
    (hAcc : ∀ᶠ n in atTop, ∀ L l d β ρ,
      let T := (U.system n L l).pilot d
      ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧ Accuracy T β σ) :
    ∀ K, interiorCompact (B.prior hτ V I hI) K → ∀ j, ∃ M > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ L l d β ρ,
        let T := (U.system n L l).pilot d
        ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧
          fitsInterior T σ β K j (M * (U.N n : ℝ)^(-4 : ℤ)) := by
  intro K hK j
  obtain ⟨M,hM,hFit⟩ := fitsInterior_of_seed_tube (w := w)
    (P := B.prior hτ V I hI) A hLift hRadius B.opened B.covers B.label
    B.spans B.tracks hK j U.C
  refine ⟨M,hM,?_⟩
  filter_upwards [hAcc] with n hn
  intro L l d β ρ
  obtain ⟨σ,hσ,ha⟩ := hn L l d β ρ
  exact ⟨σ,hσ,hFit _ _ _ le_rfl ha⟩

end QG.Scalar.Measurements.Stations.SeedBox
