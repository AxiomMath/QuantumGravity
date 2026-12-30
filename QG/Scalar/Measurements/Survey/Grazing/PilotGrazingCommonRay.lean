import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySeed

/-! One predicted position path for both grazing arms and every positive carrier. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

theorem SeedBox.pilot_commonGrazingRay (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) (D : PilotSettings.Design) :
    let P := B.prior hτ V I hI
    ∃ t₁ > 0, t₁ ≤ J.T/2 ∧ t₁ < P.time ∧ ∀ t₀ ∈ Ioc 0 t₁, ∀ᶠ N : ℕ in atTop,
      ∀ (θ : P.box) (i : Fin 5), ∃ y p : ℝ → Space3, ∀ K > (0:ℝ),
        let q := fun t => K • p t
        ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ y q ∧
        y 0 = (b - D.depth / N) • (P.disks i).center ∧
        b - ‖y 0‖ = D.depth / N ∧ ‖q 0‖ = K ∧
        1 - (⟪y 0,q 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
        StationPlacement.direction (y 0) = (P.disks i).center ∧
        ∀ t ∈ Icc 0 t₀,
          ‖y t‖ ∈ Ioo J.lo J.hi ∧ K / 2 ≤ ‖q t‖ ∧ ‖q t‖ ≤ 2 * K ∧
          D.depth / (2 * N) ≤ (B.F θ.val).radius t - ‖y t‖ ∧
          (B.F θ.val).radius t - ‖y t‖ ≤ 2 * D.depth / N ∧
          ⟪y t,q t⟫_ℝ < 0 ∧
          ball (StationPlacement.direction (y t)) ((P.disks i).radius / 2) ⊆ (P.disks i).region := by
  intro P
  obtain ⟨t₁,ht₁,hTime,hPrior,hPredicted⟩ :=
    B.pilot_uniform_predictedRay hτ V hI E hLift hRadius J D
  refine ⟨t₁,ht₁,hTime,hPrior,?_⟩
  intro t₀ ht₀
  have hSub : Icc 0 t₀ ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht₀.2
  apply hPredicted.mono
  intro N hN θ i
  obtain ⟨y,p,hRay,hStart,hDepth,hLaunch,hSine,hDirection,hBounds⟩ := hN θ i 1 zero_lt_one
  let A := J.charts θ.val θ.property
  obtain ⟨hT,hLo,hHi,_⟩ := J.charts_eq θ.val θ.property
  have hChartTime : t₀ ≤ A.T := by
    change t₀ ≤ (J.charts θ.val θ.property).T
    rw [hT]
    exact ht₀.2.trans (hTime.trans (half_lt_self J.posTime).le)
  have hAnn (t : ℝ) (ht : t ∈ Icc 0 t₀) : ‖y t‖ ∈ Ioo A.lo A.hi := by
    simpa only [A,hLo,hHi] using (hBounds t (hSub ht)).1
  have hRestricted : ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ y p :=
    fun t ht => hRay t (hSub ht)
  refine ⟨y,p,?_⟩
  intro K hK q
  have hNorm (t : ℝ) : ‖q t‖ = K * ‖p t‖ := by
    change ‖K • p t‖ = _
    rw [norm_smul,Real.norm_of_nonneg hK.le]
  refine ⟨pilotGrazing_ray_scale A hChartTime hK hRestricted hAnn,
    hStart,hDepth,?_,?_,hDirection,?_⟩
  · rw [hNorm,hLaunch,mul_one]
  · change 1 - (⟪y 0,K • p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = _
    rw [real_inner_smul_right,mul_comm K,mul_div_mul_right _ _ hK.ne']
    simpa only [mul_one] using hSine
  · intro t ht
    obtain ⟨hRad,hLower,hUpper,hDepthLo,hDepthHi,hIn,hDisk⟩ := hBounds t (hSub ht)
    refine ⟨hRad,?_,?_,hDepthLo,hDepthHi,?_,hDisk⟩
    · rw [hNorm,show K / 2 = K * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left hLower hK.le
    · rw [hNorm,mul_comm (2:ℝ) K]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hUpper) hK.le
    · change ⟪y t,K • p t⟫_ℝ < 0
      rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hK hIn

end QG.Scalar.Measurements.Stations
