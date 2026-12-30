import QG.Scalar.Measurements.Stations.SmoothMarks
import QG.Scalar.Measurements.Stations.SeedInteriorFits

/-! Interior RMS fitting from the smooth physical rim and registered incoming chart. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H}

theorem exists_fitsInterior_of_seed_smooth_marks (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {V : Set Param} (hV : IsOpen V) (hBox : P.box ⊆ V)
    (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ)
    {K : Set Four} (hK : interiorCompact P K) (j : ℕ) {τ : ℝ}
    (hSlab : ∀ θ ∈ P.box, (P.D θ).slab = Ioo (-τ) τ)
    {rim : Param → ℝ} {k : Param × ℝ → ℝ} {q : Param × ℝ → ℝ × ℝ}
    (hRim : ∀ θ ∈ P.box, ContDiffAt ℝ ∞ rim θ)
    (hClock : ∀ a ∈ priorRadiusPairs P, ContDiffAt ℝ ∞ k a)
    (hChart : ∀ a ∈ priorRadiusPairs P, ContDiffAt ℝ ∞ q a)
    (hRimEq : EqOn rim (fun θ => (P.D θ).rim) P.box)
    (hClockEq : EqOn k (fun a => (P.D a.1).k (0, a.2)) (priorRadiusPairs P))
    (hChartEq : EqOn q (fun a => (P.D a.1).q (0, a.2)) (priorRadiusPairs P))
    {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hLower : ∀ θ : P.box, ∀ r ∈ Ioc 0 (P.D θ.val).rim, k₀ ≤ (P.D θ.val).k (0, r))
    (C : ℝ) :
    ∃ B₀ > (0 : ℝ), ∀ {N : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (β : P.box)
      (ρ : State x.H), C' ≤ C → Accuracy T β ρ →
        fitsInterior T ρ β K j (B₀ * (N : ℝ)^(-4 : ℤ)) := by
  obtain ⟨R, _, _, _, hR, hLᵣ, hLₐ, hL_q⟩ :=
    smooth_mark_bounds hRim hClock hChart hRimEq hClockEq hChartEq
  exact exists_fitsInterior_of_seed_marked_radius B hLift hRadius hV hBox hLabel hK j hSlab
    (R := R) hR hLᵣ hk₀ hLower hLₐ hL_q C

end QG.Scalar.Measurements.Stations
