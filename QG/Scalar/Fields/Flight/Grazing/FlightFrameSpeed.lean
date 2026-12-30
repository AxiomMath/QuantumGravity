import QG.Scalar.Fields.Flight.Grazing.FlightGrazingAnnulus

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open scoped InnerProductSpace ContDiff Topology

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

theorem flight_frame_speed (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) {K : Set Param} (hK : IsCompact K)
    (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1}) :
    ∃ M ≥ (1:ℝ), ∀ {β : Param} {y p : Space3} {t : ℝ},
      β ∈ K → t ∈ Icc 0 J.T → ‖y‖ ∈ Icc J.lo J.hi → ‖p‖ ≤ 2 →
      let v := ‖p‖ * (B.A β).lightSpeed (t,‖y‖)
      let σ := ⟪grazingUnitRadius y,p⟫_ℝ * (B.A β).shift (t,‖y‖)
      |ScalarModel.Stations.coneFrequency (B.D β).g t y p| ≤ M ∧
      ScalarModel.Stations.coneFrequency (B.D β).g t y p = v - σ ∧
      ScalarModel.Stations.coneFrequency (B.D β).g t y (-p) = v + σ := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let Q := K ×ˢ (Icc 0 J.T ×ˢ Icc J.lo J.hi)
  have hQ : IsCompact Q := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hDate {t : ℝ} (ht : t ∈ Icc 0 J.T) : t ∈ Ioo (-τ) τ :=
    ⟨(neg_lt_zero.mpr hτ).trans_le ht.1,
      ht.2.trans_lt ((J.cap.trans_le (min_le_right ..)).trans (half_lt_self hτ))⟩
  have hQU : Q ⊆ U := fun _ hq =>
    ⟨hIn hq.1,hDate hq.2.1,J.posRadius.trans_le hq.2.2.1⟩
  obtain ⟨hv,hσ⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  obtain ⟨A₀,hA₀⟩ := hQ.exists_bound_of_continuousOn (hv.continuousOn.mono hQU)
  obtain ⟨S₀,hS₀⟩ := hQ.exists_bound_of_continuousOn (hσ.continuousOn.mono hQU)
  refine ⟨max 1 (2 * |A₀| + 2 * |S₀|),le_max_left _ _,?_⟩
  intro β y p t hβ ht hy hp v σ
  let r := (t,‖y‖)
  have hq : (β,r) ∈ Q := ⟨hβ,ht,hy⟩
  have hr := J.posRadius.trans_le hy.1
  have hj : |⟪grazingUnitRadius y,p⟫_ℝ| ≤ 2 := by
    have h := abs_real_inner_le_norm (grazingUnitRadius y) p
    rw [grazingUnitRadius_norm (norm_pos_iff.mp hr),one_mul] at h
    exact h.trans hp
  have hA : |(B.A β).lightSpeed r| ≤ |A₀| := by
    simpa only [Real.norm_eq_abs] using (hA₀ (β,r) hq).trans (le_abs_self A₀)
  have hS : |(B.A β).shift r| ≤ |S₀| := by
    simpa only [Real.norm_eq_abs] using (hS₀ (β,r) hq).trans (le_abs_self S₀)
  have hvBound : |v| ≤ 2 * |A₀| := by
    change |‖p‖ * (B.A β).lightSpeed r| ≤ _
    rw [abs_mul,abs_of_nonneg (norm_nonneg p)]
    exact mul_le_mul hp hA (abs_nonneg _) (by norm_num)
  have hσBound : |σ| ≤ 2 * |S₀| := by
    change |⟪grazingUnitRadius y,p⟫_ℝ * (B.A β).shift r| ≤ _
    rw [abs_mul]
    exact mul_le_mul hj hS (abs_nonneg _) (by norm_num)
  have hreg : r ∈ (B.A β).region := by
    rw [B.pilot_region]
    exact ⟨hDate ht,mem_univ _⟩
  have hCone (q : Space3) : ScalarModel.Stations.coneFrequency (B.D β).g t y q =
      ‖q‖ * (B.A β).lightSpeed r - ⟪grazingUnitRadius y,q⟫_ℝ * (B.A β).shift r := by
    have hEq := pilotGrazing_coneFrequency_of_ADM (p := q)
      ((B.A β).ψ_pos _ hreg) ((B.A β).lapse_pos _ hreg) ((B.A β).metric _ _ hreg hr)
    exact hEq.trans (by dsimp only [PilotRadialADM.lightSpeed]; ring)
  have hPlus : ScalarModel.Stations.coneFrequency (B.D β).g t y p = v - σ := hCone p
  refine ⟨?_,hPlus,?_⟩
  · rw [hPlus]
    exact (abs_sub v σ).trans ((add_le_add hvBound hσBound).trans (le_max_right _ _))
  · rw [hCone,norm_neg,inner_neg_right]
    change v - (-⟪grazingUnitRadius y,p⟫_ℝ) * (B.A β).shift r = v + σ
    rw [neg_mul,sub_neg_eq_add]

end QG.Scalar.Fields
