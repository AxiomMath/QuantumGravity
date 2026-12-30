import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCone
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingHamilton

/-! The smooth signed Cartesian cone on a neighborhood of the closed pilot annulus. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- The Cartesian cone is smooth and satisfies the Euler identity on the signed annulus neighborhood. -/
theorem SeedPilotAnnulus.signedCone (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ U : Set PilotRayState, IsOpen U ∧
      (∀ θ ∈ closedBall center B.r, ∀ t ∈ Icc (-J.T) J.T, ∀ y p : Space3,
        ‖y‖ ∈ Icc J.lo J.hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → (θ,t,y,p) ∈ U) ∧
      (∀ a ∈ U, ‖a.2.2.1‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖a.2.2.2‖ ∈ Ioo (1/4:ℝ) 4) ∧
      ContDiffOn ℝ ∞ (fun a : PilotRayState =>
        ScalarModel.Stations.coneFrequency (B.D a.1).g a.2.1 a.2.2.1 a.2.2.2) U ∧
      ∀ a ∈ U, ScalarModel.Stations.coneFrequency (B.D a.1).g a.2.1 a.2.2.1 a.2.2.2 =
        ⟪a.2.2.2,(pilotConeVector (B.D a.1).g a.2.1 a.2.2.1 a.2.2.2).1⟫_ℝ := by
  let f (a : PilotRayState) : Param × Param := (a.1,a.2.1,‖a.2.2.1‖)
  let W := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let Y := (fun a : PilotRayState => ‖a.2.2.1‖) ⁻¹' Ioo (J.lo/2) (2*J.hi)
  let P := (fun a : PilotRayState => ‖a.2.2.2‖) ⁻¹' Ioo (1/4:ℝ) 4
  let U := f ⁻¹' W ∩ (Y ∩ P)
  have hW : IsOpen W :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hf : Continuous f := by unfold f; fun_prop
  have hY : IsOpen Y := isOpen_Ioo.preimage (by fun_prop)
  have hP : IsOpen P := isOpen_Ioo.preimage (by fun_prop)
  have hU : IsOpen U := (hW.preimage hf).inter (hY.inter hP)
  have hYn (a : PilotRayState) (ha : a ∈ U) : a.2.2.1 ≠ 0 :=
    norm_pos_iff.mp ha.1.2.2
  have hPn (a : PilotRayState) (ha : a ∈ U) : a.2.2.2 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/4).trans ha.2.2.1)
  let speed (θ : Param) (t r : ℝ) := (B.A θ).lightSpeed (t,r)
  let shift (θ : Param) (t r : ℝ) := (B.A θ).shift (t,r)
  have hRegion (θ : Param) (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (r : ℝ) :
      (t,r) ∈ (B.A θ).region := by
    rw [B.pilot_region]
    exact ⟨ht, mem_univ _⟩
  have hSymbol (θ : Param) (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (y : Space3)
      (hy : 0 < ‖y‖) (p : Space3) :
      ScalarModel.Stations.coneFrequency (B.D θ).g t y p = pilotRadialCone (speed θ) (shift θ) t y p := by
    have h := hRegion θ t ht ‖y‖
    exact pilotGrazing_coneFrequency_of_ADM ((B.A θ).ψ_pos _ h)
      ((B.A θ).lapse_pos _ h) ((B.A θ).metric _ _ h hy)
  refine ⟨U, hU, ?_, fun _ ha => ha.2, ?_, ?_⟩
  · intro θ hθ t ht y p hy hp₁ hp₂
    have hT : J.T < τ := (J.cap.trans_le (min_le_right _ _)).trans (half_lt_self hτ)
    have hhi : 0 < J.hi := J.posRadius.trans (J.rim.1.trans J.rim.2)
    have hUpper : J.hi < 2*J.hi := by linarith only [hhi]
    refine ⟨⟨⟨B.covers hθ, B.pilot_positive hθ⟩, ?_, J.posRadius.trans_le hy.1⟩, ?_, ?_⟩
    · exact ⟨(neg_lt_neg hT).trans_le ht.1, ht.2.trans_lt hT⟩
    · exact ⟨(half_lt_self J.posRadius).trans_le hy.1, hy.2.trans_lt hUpper⟩
    · exact ⟨(by norm_num : (1/4:ℝ) < 1/2).trans_le hp₁, hp₂.trans_lt (by norm_num)⟩
  · have hPosition : ContDiffOn ℝ ∞ (fun a : PilotRayState => a.2.2.1) U := by fun_prop
    have hMomentum : ContDiffOn ℝ ∞ (fun a : PilotRayState => a.2.2.2) U := by fun_prop
    have hR := hPosition.norm ℝ hYn
    have hM := hMomentum.norm ℝ hPn
    have hF : ContDiffOn ℝ ∞ f U := contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hR)
    have hN := (hR.inv (fun a ha => norm_ne_zero_iff.mpr (hYn a ha))).smul hPosition
    obtain ⟨hv,hShift⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
    have hMap : MapsTo f U W := fun _ ha => ha.1
    apply (((hv.comp hF hMap).mul hM).sub ((hShift.comp hF hMap).mul (hN.inner ℝ hMomentum))).congr
    intro a ha
    exact hSymbol a.1 a.2.1 ha.1.2.1 a.2.2.1 ha.1.2.2 a.2.2.2
  · rintro ⟨θ,t,y,p⟩ ha
    have ht : t ∈ Ioo (-τ) τ := ha.1.2.1
    have hNear := (B.A θ).open_region.mem_nhds (hRegion θ t ht ‖y‖)
    have hSlice : ContDiffAt ℝ 2 (fun r : ℝ => (t,r)) ‖y‖ := by fun_prop
    have hv : DifferentiableAt ℝ (speed θ t) ‖y‖ :=
      (((B.A θ).lightSpeed_smooth.contDiffAt hNear).comp ‖y‖ hSlice).differentiableAt (by norm_num)
    have hShift : DifferentiableAt ℝ (shift θ t) ‖y‖ :=
      (((B.A θ).shift_smooth.contDiffAt hNear).comp ‖y‖ hSlice).differentiableAt (by norm_num)
    have hAnn : ‖y‖ ∈ Ioo (0 : ℝ) (2*J.hi) := ⟨ha.1.2.2, ha.2.1.2⟩
    have hOnAnn (z : Space3) (hz : ‖z‖ ∈ Ioo (0 : ℝ) (2*J.hi)) (q : Space3) :
        ScalarModel.Stations.coneFrequency (B.D θ).g t z q = pilotRadialCone (speed θ) (shift θ) t z q :=
      hSymbol θ t ht z hz.1 q
    have hp : p ≠ 0 := hPn _ ha
    have hVelocity := pilotGrazing_cone_vector hOnAnn (hYn _ ha) hp hAnn hv hShift
    change ScalarModel.Stations.coneFrequency (B.D θ).g t y p = ⟪p,(pilotConeVector (B.D θ).g t y p).1⟫_ℝ
    rw [hOnAnn y hAnn p, hVelocity, pilotRadialCone,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show ⟪p,grazingUnitRadius y⟫_ℝ = ⟪grazingUnitRadius y,p⟫_ℝ from real_inner_comm _ _]
    field_simp [norm_ne_zero_iff.mpr hp]

end QG.Scalar.Measurements.Stations
