import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalGram
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySeed

/-! Real reciprocal inputs at both endpoints of the actual uniform prediction. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Retain every launch and placement conclusion of the registered
prediction, together with the literal reciprocal inputs at any two dates
in the retained flight interval. -/
theorem SeedBox.pilot_uniform_predictedRay_reciprocalInput
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) (D : PilotSettings.Design)
    (cut : ContDiffBump (0 : Space3)) (hCut : cut.rOut < J.lo)
    (Cgram Agram : ℝ) {δ κ₀ radius : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hR : 0 < radius) :
    let P := B.prior hτ V I hI
    let α := (J.lo/J.hi*D.grazingSine)/2
    let U := J.hi/J.lo*D.grazingSine + α
    ∃ t₀ > 0, t₀ ≤ J.T/2 ∧ t₀ < P.time ∧ ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let K := κ₀*(ε^9)⁻¹
      ∀ (θ : P.box) (i : Fin 5), ∃ y p : ℝ → Space3,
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
          ball (StationPlacement.direction (y t)) ((P.disks i).radius / 2) ⊆ (P.disks i).region ∧
          PilotGrazingReciprocalInput cut N δ κ₀ radius J.lo J.hi α U Cgram Agram ε (y t) (p t) := by
  intro P α U
  obtain ⟨t₀,ht₀,hDate,hPrior,prediction⟩ := B.pilot_uniform_predictedRay hτ V hI E hLift hRadius J D
  refine ⟨t₀,ht₀,hDate,hPrior,?_⟩
  filter_upwards [prediction,J.eventually_grazingReciprocalInput cut hCut Cgram Agram hδ hκ₀ hR
    D.grazingSinePositive,eventually_gt_atTop (0 : ℕ)] with N predicted select hN
  intro ε K θ i
  have hK : 0 < K := by
    have hε : 0 < ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    dsimp only [K]
    positivity
  obtain ⟨y,p,ray,y₀,depth,launch,sine,direction,bounds⟩ := predicted θ i K hK
  refine ⟨y,p,ray,y₀,depth,launch,sine,direction,fun t ht => ?_⟩
  have hDate' := hDate.trans (half_lt_self J.posTime).le
  have hθ : θ.val ∈ closedBall center B.r := θ.property
  have hBasic (s : ℝ) (hs : s ∈ Icc 0 t₀) :
      ‖y s‖ ∈ Ioo J.lo J.hi ∧ K / 2 ≤ ‖p s‖ ∧ ‖p s‖ ≤ 2 * K := by
    obtain ⟨ha,hb,hc,_⟩ := bounds s hs
    exact ⟨ha,hb,hc⟩
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := bounds t ht
  exact ⟨ha,hb,hc,hd,he,hf,hg,select θ.val hθ ht₀.le hDate' ray launch sine hBasic t ht⟩

end QG.Scalar.Measurements.Stations
