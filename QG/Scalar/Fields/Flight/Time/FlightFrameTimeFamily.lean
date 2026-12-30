import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRead
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet Canonical
open Canonical.BH.RegularFlow Canonical.TangentBuffer Canonical.Null Set
open scoped ContDiff Matrix.Norms.Frobenius

open Filter
open scoped Topology
open private wardEnergy_ray from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

private theorem timeFamily_parameterRate_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ × E → ℝ} {p : E} (hF : ContDiffAt ℝ ∞ F (0,p)) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun a => F (a,q)) 0) p := by
  have hPair : ContDiff ℝ ∞ (fun q : E => ((0 : ℝ),q)) :=
    contDiff_const.prodMk contDiff_id
  have h₁ : ContDiffAt ℝ 1 F (0,p) := hF.of_le (by simp)
  have hNear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 F (0,q) :=
    hPair.continuous.continuousAt.eventually (h₁.eventually (by simp))
  have hD := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × E)))).comp p hPair.contDiffAt
  apply hD.congr_of_eventuallyEq
  filter_upwards [hNear] with q hq
  exact (((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 q))).deriv)

/-- The metric variation is smooth jointly in the label parameter and the spacetime point. -/
theorem flight_frame_time_family {c : Constants} {x : Realized c} {e : Canonical.Background x}
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {z w : P → Label} {O : Set P} (hO : IsOpen O)
    (hz : SmoothFamily (fun q => energyData c (z q)) O)
    (hw : SmoothFamily (fun q => energyData c (w q)) O) {q : P} (hq : q ∈ O)
    {p : Four} {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (hsmall : xNorm 6 (energyData c (z q)) ≤ δ)
    (ht : |p.1| ≤ e.time/δ) (i j : Index) :
    ContDiffAt ℝ ∞ (fun r : P × Four => flightFrameTimeMetric e (z r.1) (w r.1) r.2 i j) (q,p) := by
  let start (u : ℝ × P) := energyData c (z u.2 + u.1 • w u.2)
  have hFamily : SmoothFamily start (univ ×ˢ O) := by
    refine ⟨?_, fun m => ?_⟩
    · intro u hu m
      simpa only [start, wardEnergy_ray] using
        x_add (hz.1 u.2 hu.2 m) (x_smul u.1 (hw.1 u.2 hu.2 m))
    · have hZ := (hz.2 m).comp contDiff_snd.contDiffOn
        (show MapsTo Prod.snd ((univ : Set ℝ) ×ˢ O) O from fun _ hu => hu.2)
      have hW := (hw.2 m).comp contDiff_snd.contDiffOn
        (show MapsTo Prod.snd ((univ : Set ℝ) ×ˢ O) O from fun _ hu => hu.2)
      apply (hZ.add (contDiff_fst.contDiffOn.smul hW)).congr
      intro u hu
      simp only [Function.comp_apply, Pi.smul_apply', start, wardEnergy_ray, coordinates_add
        (hz.1 u.2 hu.2 m) (x_smul u.1 (hw.1 u.2 hu.2 m)), coordinates_smul u.1 (hw.1 u.2 hu.2 m)]
  have hStart : xNorm 6 (start (0,q)) ≤ δ := by
    simpa only [start, zero_smul, add_zero] using hsmall
  have hCentre : ((0 : ℝ),q) ∈ univ ×ˢ O := ⟨mem_univ _,hq⟩
  obtain ⟨N⟩ := familyBuffer e (isOpen_univ.prod hO) hCentre hFamily hStart hδ
  let U := N.domain ×ˢ Ioo (-N.horizon) N.horizon
  let y (u : (ℝ × P) × ℝ) := e.flow (start u.1) u.2
  have hY (u : (ℝ × P) × ℝ) (hu : u ∈ U) : inBall B.radius (y u) ∧ SmoothEnergy (y u) := by
    have hSlice := (N.equation u.1 hu.1).2.2.1.2 u.2 (Ioo_subset_Icc_self hu.2)
    exact ⟨⟨hSlice.1.1,hSlice.1.2.trans_le hRadius⟩,hSlice.2.1⟩
  let rearrange (r : ℝ × (P × Four)) : ((ℝ × P) × ℝ) × Space3 :=
    (((r.1,r.2.1),r.2.2.1),r.2.2.2)
  have hRearrange : ContDiff ℝ ∞ rearrange := by
    dsimp only [rearrange]
    fun_prop
  let S := rearrange ⁻¹' (U ×ˢ (univ : Set Space3))
  have hS : IsOpen S :=
    ((N.openDomain.prod isOpen_Ioo).prod isOpen_univ).preimage hRearrange.continuous
  have hpS : ((0 : ℝ),(q,p)) ∈ S := ⟨⟨N.centre, N.publicTime ht⟩,mem_univ _⟩
  let M (r : ℝ × (P × Four)) := metricPath c e.lift (e.flow (start (r.1,r.2.1))) r.2.2
  have hM (k l : Index) : ContDiffOn ℝ ∞ (fun r => M r k l) S := by
    simpa only [Function.comp_def, rearrange, y, M, metricPath, hLift] using
      ((stationarySlice_family_contDiffOn B hY N.planes).1 k l).comp
        hRearrange.contDiffOn (mapsTo_preimage _ _)
  have hEntry := timeFamily_parameterRate_contDiffAt ((hM i j).contDiffAt (hS.mem_nhds hpS))
  apply hEntry.congr_of_eventuallyEq
  have hNear : ∀ᶠ r : P × Four in 𝓝 (q,p), ((0 : ℝ),r) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hS.mem_nhds hpS)
  filter_upwards [hNear] with r hr
  have hD : HasDerivAt (fun a : ℝ => M (a,r))
      (Matrix.of fun k l => deriv (fun a : ℝ => M (a,r) k l) 0) 0 := by
    apply tensor_hasDerivAt_of_entries
    intro k l
    exact (((hM k l).contDiffAt (hS.mem_nhds hr)).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
  exact congrArg (fun T : Tensor => T i j) hD.deriv

end QG.Scalar.Fields
