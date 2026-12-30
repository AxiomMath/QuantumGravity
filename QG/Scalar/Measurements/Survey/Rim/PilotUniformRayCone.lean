import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

/-! The signed seed family realizes a jointly smooth Cartesian cone symbol. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

theorem SeedBox.pilot_cone_joint (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ U : Set PilotRayState, IsOpen U ∧
      (∀ θ ∈ closedBall center B.r, ∀ n : Space3, ‖n‖ = 1 → (θ,0,b • n,-n) ∈ U) ∧
      ContDiffOn ℝ 2 (fun a : PilotRayState =>
        ScalarModel.Stations.coneFrequency (B.D a.1).g a.2.1 a.2.2.1 a.2.2.2) U := by
  let f (a : PilotRayState) : Param × Param := (a.1,a.2.1,‖a.2.2.1‖)
  let W := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let U := f ⁻¹' W ∩ {a : PilotRayState | 0 < ‖a.2.2.2‖}
  have hW : IsOpen W :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hf : Continuous f := by unfold f; fun_prop
  have hU : IsOpen U := (hW.preimage hf).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun a : PilotRayState => ‖a.2.2.2‖)))
  have hb := B.spans.1
  refine ⟨U,hU,?_,?_⟩
  · intro θ hθ n hn
    have hnorm : ‖b • n‖ = b := by rw [norm_smul, Real.norm_of_nonneg hb.le, hn, mul_one]
    refine ⟨⟨⟨B.covers hθ,B.pilot_positive hθ⟩,⟨neg_lt_zero.mpr hτ,hτ⟩,?_⟩,?_⟩
    · change 0 < ‖b • n‖
      rwa [hnorm]
    · change 0 < ‖-n‖
      rw [norm_neg,hn]
      exact zero_lt_one
  have hY : ContDiffOn ℝ 2 (fun a : PilotRayState => a.2.2.1) U := by fun_prop
  have hP : ContDiffOn ℝ 2 (fun a : PilotRayState => a.2.2.2) U := by fun_prop
  have hYn : ∀ a ∈ U, a.2.2.1 ≠ 0 := fun _ ha => norm_pos_iff.mp ha.1.2.2
  have hPn : ∀ a ∈ U, a.2.2.2 ≠ 0 := fun _ ha => norm_pos_iff.mp ha.2
  have hR := hY.norm ℝ hYn
  have hM := hP.norm ℝ hPn
  have hF : ContDiffOn ℝ 2 f U := contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hR)
  have hN := (hR.inv (fun a ha => norm_ne_zero_iff.mpr (hYn a ha))).smul hY
  obtain ⟨hv,hShift⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  have hMap : MapsTo f U W := fun _ ha => ha.1
  have hv' := (hv.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp hF hMap
  have hShift' := (hShift.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp hF hMap
  apply ((hv'.mul hM).sub (hShift'.mul (hN.inner ℝ hP))).congr
  intro a ha
  have hPos : 0 < ‖a.2.2.1‖ := ha.1.2.2
  have hRegion : (a.2.1,‖a.2.2.1‖) ∈ (B.A a.1).region := by
    rw [B.pilot_region]
    exact ⟨ha.1.2.1,mem_univ _⟩
  exact pilotGrazing_coneFrequency_of_ADM ((B.A a.1).ψ_pos _ hRegion)
    ((B.A a.1).lapse_pos _ hRegion) ((B.A a.1).metric _ _ hRegion hPos)

end QG.Scalar.Measurements.Stations
