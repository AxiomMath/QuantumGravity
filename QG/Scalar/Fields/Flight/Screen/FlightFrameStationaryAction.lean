import QG.Scalar.Fields.Flight.Columns.FlightFrameLagrangian
import QG.Scalar.Fields.Flight.Screen.FlightFrameIntegrated
import QG.Scalar.Fields.Flight.Screen.FlightFrameMonomial

/-! The full weak Hessian on the actual stationary graph. No support
restriction is imposed on either smooth free direction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private rimHessian_sum from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private jetField jetDirection jetPhysical jetTerm jetTerm_sum
  from QG.Scalar.Fields.Flight.Columns.FlightFrameLagrangian

private theorem frame_double_integral (f : RateIndex → RateIndex → Function3)
    (h : ∀ i j, Integrable (f i j)) :
    Integrable (fun x => ∑ i, ∑ j, f i j x) ∧
    (∑ i, ∑ j, ∫ x, f i j x) = ∫ x, ∑ i, ∑ j, f i j x := by
  have h₁ i : Integrable (fun x => ∑ j, f i j x) :=
    integrable_finsetSum _ fun j _ => h i j
  refine ⟨integrable_finsetSum _ fun i _ => h₁ i,?_⟩
  rw [integral_finsetSum _ (fun i _ => h₁ i)]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => h i j)).symm

private def frameTerm (c : Constants) (i j : RateIndex) (z : FieldInput) (x : Space3) : ℝ :=
  rateEntry c (fieldValues c z x) i j * rateValue (fieldRate c i z) x * rateValue (fieldRate c j z) x

private def frameDensityAction (c : Constants) (z : FieldInput) : ℝ :=
  ∑ i, ∑ j, ∫ x, frameTerm c i j z x

private theorem frame_integrals (c : Constants) :
    ∀ᶠ z in 𝓝 (0 : FieldInput),
      (AnalyticAt ℝ (frameDensityAction c) z ∧
        ∀ (y : Amp) (a : Auxiliary 2), SmoothEnergy y → z = (coordinates 2 y,a) →
          frameDensityAction c z = ∫ x, densityRatePair c (baseDensityValues c y (realizeAux a) x)
            (baseDensityRates c y (realizeAux a) x) (baseDensityRates c y (realizeAux a) x)) ∧
      ∀ u v : FieldInput,
        Integrable (fun x => ∑ i, ∑ j, jetTerm c i j z u v x) ∧
        fderiv ℝ (fderiv ℝ (frameDensityAction c)) z u v =
          ∫ x, ∑ i, ∑ j, jetTerm c i j z u v x := by
  let M (i j : RateIndex) (z : FieldInput) := ∫ x, frameTerm c i j z x
  have hAll : ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ i j,
      AnalyticAt ℝ (M i j) z ∧ Integrable (frameTerm c i j z) ∧
      ∀ u v : FieldInput, Integrable (jetTerm c i j z u v) ∧
        fderiv ℝ (fderiv ℝ (M i j)) z u v = ∫ x, jetTerm c i j z u v x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      flight_frame_monomial (fieldRate c i) (fieldRate c j) _ (fieldRateCoefficient c i j)
  filter_upwards [hAll] with z hz
  have hM i : AnalyticAt ℝ (fun p => ∑ j, M i j p) z :=
    Finset.analyticAt_fun_sum _ fun j _ => (hz i j).1
  refine ⟨⟨Finset.analyticAt_fun_sum _ fun i _ => hM i,?_⟩,?_⟩
  · intro y a hy heq
    subst z
    refine (frame_double_integral _ (fun i j => (hz i j).2.1)).2.trans (integral_congr_ae ?_)
    filter_upwards [ae_all_iff.mpr (fun i => fieldRate_ae c hy a i)] with x hx
    simp only [frameTerm,densityRatePair_expand,fieldValues_eq_baseDensityValues c hy a,hx]
  intro u v
  obtain ⟨hint,hsum⟩ := frame_double_integral _ (fun i j => ((hz i j).2.2 u v).1)
  refine ⟨hint,Eq.trans ?_ hsum⟩
  change fderiv ℝ (fderiv ℝ (fun p => ∑ i, ∑ j, M i j p)) z u v = _
  rw [rimHessian_sum _ _ (fun i _ => (hM i).contDiffAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rimHessian_sum _ _ (fun j _ => (hz i j).1.contDiffAt)]
  exact Finset.sum_congr rfl fun j _ => ((hz i j).2.2 u v).2

/-- The same small ball works for the two free tests and all strong
auxiliary directions, including the compact weak tests. -/
theorem flight_frame_stationary_action {c : Constants} (B : StationaryEnergy c) :
    ∃ δ > (0:ℝ), ∀ {y : Amp}, inBall B.radius y → SmoothEnergy y → xNorm 2 y ≤ δ →
    ∀ {v w : Amp}, SmoothEnergy v → SmoothEnergy w → ∀ a b : Auxiliary 2,
    let H := fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
    let h := fun x => fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      (flightFrameBase c y (B.lift y) x)
      (flightFrameVariation c v (realizeAux a) x) (flightFrameVariation c w (realizeAux b) x)
    Integrable h ∧ H (coordinates 2 v,a) (coordinates 2 w,b) = ∫ x, h x := by
  have hInt := frame_integrals c
  have hEq := flight_frame_integrated B _ (hInt.mono fun _ hp => hp.1)
  have hGraph : Tendsto (fun z : Phase => (z,B.w z)) (𝓝 0) (𝓝 (0 : FieldInput)) := by
    simpa only [id_eq, B.graph_zero, Prod.mk_zero_zero] using
      (tendsto_id.prodMk_nhds (B.graph_analytic 0 (Metric.mem_ball_self B.positive)).continuousAt.tendsto)
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp (hGraph.eventually (hInt.and hEq))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro y hy hs hSmall v w hv hw a b H h
  let z := (coordinates 2 y,B.w (coordinates 2 y))
  let u := (coordinates 2 v,a)
  let t := (coordinates 2 w,b)
  have hNear := near (y := coordinates 2 y) (by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hSmall.trans_lt (half_lt_self hδ)))
  have hTerms : (fun x => ∑ i, ∑ j, jetTerm c i j z u t x) =ᵐ[volume] h := by
    filter_upwards [jetPhysical c hs (B.w (coordinates 2 y)),jetPhysical c hv a,jetPhysical c hw b]
      with x hx hvx hwx
    have hDet : 0 < (fieldValues c z x).metric.det := by
      dsimp only [z]
      rw [fieldValues_eq_baseDensityValues c hs]
      exact ((B.constrained y hy hs).1.margins x).1.det_pos
    rw [jetTerm_sum c _ _ _ _ hDet]
    dsimp only [z,u,t]
    rw [hx.1,hvx.2,hwx.2]
    rfl
  obtain ⟨hint,heq⟩ := hNear.1.2 u t
  exact ⟨hint.congr hTerms, (hNear.2 y _ hs rfl (B.graph_in_action y hy) hv hw a b).trans
    (heq.trans (integral_congr_ae hTerms))⟩

end QG.Scalar.Fields
