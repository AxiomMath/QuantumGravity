import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialVertex

/-! Square-summed control of the original modal functions and their radial derivatives. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFlux_angle_continuousOn stationFlux_radial_continuousOn stationFlux_line_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularRadial
open private stationFluxScalar stationFluxShear stationFluxScaledScalar stationFluxScaledShear
  stationFluxMode_eq_angularRead stationFluxRadii stationFluxRadii_open
  stationFluxCut_regular stationFluxCut_scaled_regular
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut
open private stationFluxMode_hasDerivAt stationFlux_cut_pair_integrable
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngular
open private stationFlux_vertex_scaled_bound
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialVertex
open private FocusingTensorFiber.of_hasDerivAt from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialVariation
open private matrixEntryCLM from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

set_option autoImplicit false
set_option maxHeartbeats 1200000

local instance stationFluxRadialSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}

private theorem stationFlux_dot3_self (A : Mat3) : dot3 A A = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]
  simp only [dot3,pow_two]

private theorem stationFlux_square_sum_le {s : Space3 → ℝ} {T : Space3 → Mat3}
    (hs : Continuous (fun n : Angle => s n.val))
    (hT : ∀ i j, Continuous (fun n : Angle => T n.val i j))
    (hTf : ∀ n : Angle, FocusingTensorFiber n (T n.val))
    {M : ℝ}
    (hsB : ∀ n : Angle, ‖s n.val‖ ≤ M) (hTB : ∀ n : Angle, ‖T n.val‖ ≤ M)
    (J : Finset ModeIndex) :
    ∑ j ∈ J, (stationFluxAngularRead s T j)^2 ≤ (solid.real univ) * (2*M^2) := by
  have h := stationFluxAngularRead_hasSum s s T T hs hs hT hT hTf hTf
  simp_rw [← pow_two] at h
  refine (h.summable.sum_le_tsum J (fun j _ => sq_nonneg _)).trans (h.tsum_eq.trans_le ?_)
  rw [← smul_eq_mul (solid.real univ) (2 * M^2), ← integral_const]
  refine integral_mono (by simpa only [pow_two] using stationFlux_cut_pair_integrable hs hs hT hT) (integrable_const _) fun n => ?_
  rw [stationFlux_dot3_self]
  have hs' := pow_le_pow_left₀ (norm_nonneg (s n.val)) (hsB n) 2
  rw [Real.norm_eq_abs, sq_abs] at hs'
  have hT' := pow_le_pow_left₀ (norm_nonneg (T n.val)) (hTB n) 2
  nlinarith only [hs',hT']

private theorem stationFlux_radial_modes_bound (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      (∀ j, ContinuousOn (stationFluxMode D v j) (Ioc 0 D.rim)) ∧
      ∃ C ≥ (0 : ℝ), ∀ (S : Finset ModeIndex) t, t ∈ Ioc 0 D.rim →
        (∑ j ∈ S, (stationFluxMode D v j t)^2) ≤ C ∧
          (∑ j ∈ S, (deriv (stationFluxMode D v j) t)^2) ≤ C := by
  intro D J R A hR hA ξ v hGauge hBondi
  let I := stationFluxRadii D
  let s := stationFluxScaledScalar D v
  let T := stationFluxScaledShear D v
  have h (t : ℝ) (ht : t ∈ I) (n : Angle) :=
    stationFluxCut_scaled_regular D v ht n (stationFluxCut_regular P hχ hz hR hA hGauge hBondi t ht n)
  have hs (t : ℝ) (ht : t ∈ I) (n : Angle) : ContDiffAt ℝ 2 s (t,n.val) := (h t ht n).1
  have hT (t : ℝ) (ht : t ∈ I) (n : Angle) : ContDiffAt ℝ 2 T (t,n.val) := (h t ht n).2.1
  have hF (t : ℝ) (ht : t ∈ I) (n : Angle) : FocusingTensorFiber n (T (t,n.val)) := (h t ht n).2.2
  obtain ⟨M,_,hB⟩ := stationFlux_vertex_scaled_bound D v hGauge
    (fun t ht => hs t (D.chart.2.1 ht)) (fun t ht => hT t (D.chart.2.1 ht))
  refine ⟨fun j t ht => (stationFluxMode_hasDerivAt D v (D.chart.2.1 ht) hs hT j).continuousAt.continuousWithinAt,
    solid.real univ * (2*M^2),by positivity,fun S t ht => ?_⟩
  have htI : t ∈ I := D.chart.2.1 ht
  let ds (n : Space3) := deriv (fun a => s (a,n)) t
  let dT (n : Space3) := deriv (fun a => T (a,n)) t
  have hCont {E : Type} [TopologicalSpace E] {K : Angle × ℝ → E}
      (hK : ContinuousOn K (univ ×ˢ I)) : Continuous (fun n : Angle => K (n,t)) :=
    hK.comp_continuous (continuous_id.prodMk continuous_const) fun n => ⟨mem_univ n,htI⟩
  have hs0 : Continuous (fun n : Angle => s (t,n.val)) :=
    hCont (stationFlux_angle_continuousOn fun a ha n => (hs a ha n).continuousAt)
  have hT0 : ∀ i j, Continuous (fun n : Angle => T (t,n.val) i j) := fun i j =>
    (matrixEntryCLM i j).continuous.comp
      (hCont (stationFlux_angle_continuousOn fun a ha n => (hT a ha n).continuousAt))
  have hds : Continuous (fun n : Angle => ds n.val) :=
    hCont (stationFlux_radial_continuousOn hs)
  have hdT : ∀ i j, Continuous (fun n : Angle => dT n.val i j) := fun i j =>
    (matrixEntryCLM i j).continuous.comp (hCont (stationFlux_radial_continuousOn hT))
  have hdF (n : Angle) : FocusingTensorFiber n (dT n.val) := by
    have hd := (stationFlux_line_hasDerivAt ((hT t htI n).differentiableAt (by norm_num))).differentiableAt
    exact FocusingTensorFiber.of_hasDerivAt n hd.hasDerivAt
      (Filter.mem_of_superset ((stationFluxRadii_open D).mem_nhds htI) fun a ha => hF a ha n)
  constructor
  · simp_rw [stationFluxMode_eq_angularRead]
    exact stationFlux_square_sum_le (s := fun n => s (t,n)) (T := fun n => T (t,n))
      hs0 hT0 (hF t htI) (fun n => (hB t ht n).1) (fun n => (hB t ht n).2.2.1) S
  · simp_rw [fun j => (stationFluxMode_hasDerivAt D v htI hs hT j).deriv]
    exact stationFlux_square_sum_le (s := ds) (T := dT) hds hdT hdF
      (fun n => (hB t ht n).2.1) (fun n => (hB t ht n).2.2.2) S

end QG.Scalar.Laboratory
