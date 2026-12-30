import QG.Scalar.Measurements.Survey.Rim.PilotUniformRay
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCone
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart

/-! Uniform grazing launch on the literal prior built from a single SeedBox. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

/-- The positive time and annulus are common to all five actual prior disks,
all predictions in the closed box, and every positive carrier. -/
theorem SeedBox.pilot_uniform_predictedRay (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) (D : PilotSettings.Design) :
    let P := B.prior hτ V I hI
    ∃ t₀ > 0, t₀ ≤ J.T/2 ∧ t₀ < P.time ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (θ : P.box) (i : Fin 5), ∀ K > 0, ∃ y p : ℝ → Space3,
        ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ y p ∧
        y 0 = (b - D.depth / N) • (P.disks i).center ∧
        b - ‖y 0‖ = D.depth / N ∧ ‖p 0‖ = K ∧
        1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
        StationPlacement.direction (y 0) = (P.disks i).center ∧
        ∀ t ∈ Icc 0 t₀,
          ‖y t‖ ∈ Ioo J.lo J.hi ∧ K / 2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K ∧
          D.depth / (2 * N) ≤ (B.F θ.val).radius t - ‖y t‖ ∧
          (B.F θ.val).radius t - ‖y t‖ ≤ 2 * D.depth / N ∧
          ⟪y t,p t⟫_ℝ < 0 ∧
          ball (StationPlacement.direction (y t)) ((P.disks i).radius / 2) ⊆ (P.disks i).region := by
  intro P
  obtain ⟨U,hU,hRim,hCone⟩ := B.pilot_cone_joint hτ V hI E hLift hRadius
  have hM : 0 ≤ J.M := by
    have hc : center ∈ closedBall center B.r := mem_closedBall_self B.positive.1.le
    rw [← (J.charts_eq center hc).2.2.2.2.1]
    exact (J.charts center hc).speed_nonneg
  obtain ⟨t₀,ht₀,ht₀T,hRay⟩ := pilotUniform_predictedRay B.D
    (isCompact_closedBall center B.r) D P.disks J.posRadius J.rim (half_pos J.posTime)
    hM (by norm_num : (0 : ℝ) < 1/4) (fun _ => le_rfl)
    (fun θ => (B.F θ).radius) J.charts (fun θ hθ => by
      obtain ⟨hT,hlo,hhi,hA,hM,hR,_,_⟩ := J.charts_eq θ hθ
      exact ⟨hT.symm ▸ (half_lt_self J.posTime).le,hlo,hhi,hA,hM,hR⟩)
    hU (fun θ hθ i => hRim θ hθ _ (P.disks i).unit) hCone
  have htPrior : t₀ < P.time :=
    ht₀T.trans_lt ((half_lt_self J.posTime).trans (J.cap.trans_le (min_le_right _ _)))
  exact ⟨t₀,ht₀,ht₀T,htPrior,hRay.mono (fun _ h θ i => h θ.val θ.property i)⟩

end QG.Scalar.Measurements.Stations
