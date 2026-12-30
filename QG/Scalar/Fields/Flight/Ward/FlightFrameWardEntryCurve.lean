import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRayFamily
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHomogeneous
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEntry

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Matrix.Norms.Frobenius
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow Canonical.TangentBuffer
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private wardEnergy_ray from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
open private timeFamily_parameterRate_contDiffAt from QG.Scalar.Fields.Flight.Time.FlightFrameTimeFamily
open private timeMetric_scale from QG.Scalar.Fields.Flight.Time.FlightFrameTimeHomogeneous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem flight_frame_ward_entry_curve (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {w : ℝ → Label} (hw : SmoothFamily (fun s => energyData c (w s)) univ)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {p : Four} (ht : p.1 ∈ Ioo (-τ) τ) (v : ℝ)
    (l : Option (Index × Index)) (u : Option Four) :
    ContDiffAt ℝ ∞ (fun z : (Param × ℝ) × Four =>
      flightFrameWardEntry (faceWardVariation (B.D z.1.1) (w z.1.2)) l u z.2) ((θ,v),p) := by
  let U := B.V ∩ {θ : Param | 0 < θ.1}
  let O := U ×ˢ (univ : Set ℝ)
  let z := fun q : Param × ℝ => B.z q.1
  let direction := fun q : Param × ℝ => w q.2
  have hU : IsOpen U := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hO : IsOpen O := hU.prod isOpen_univ
  have hq : (θ,v) ∈ O := ⟨⟨B.covers hθ,B.pilot_positive hθ⟩,mem_univ _⟩
  have hSeed := QG.Scalar.Laboratory.PilotGrazingSecantExtension.seed_smooth_on c χ U (fun _ h => h.2)
  have hz : SmoothFamily (fun q => energyData c (z q)) O := by
    refine ⟨fun q _ => CarrierLabels.smoothLabels c (z q),fun j => ?_⟩
    apply ((hSeed.2 j).comp contDiffOn_fst (fun _ hq => hq.1)).congr
    intro q hq
    simp only [Function.comp_apply,z,B.label _ hq.1.1]
  have hDirection : SmoothFamily (fun q => energyData c (direction q)) O :=
    ⟨fun q _ => hw.1 _ (mem_univ _),
      fun j => (hw.2 j).comp contDiffOn_snd (fun _ _ => mem_univ _)⟩
  have hSlab : p.1 ∈ (B.D θ).slab := by rw [B.slab]; exact ht
  obtain ⟨δ,hδ,_,hsmall,hdate⟩ := diamond_regular_date hSlab
  have init : Canonical.restart e [(B.z θ,0)] 0 = energyData c (B.z θ) := by
    simp [Canonical.restart,Canonical.follow]
  have hSize : xNorm 6 (energyData c (z (θ,v))) ≤ δ := init ▸ hsmall
  have hCoordinate : ContDiffAt ℝ ∞ (fun q : (Param × ℝ) × Four =>
      flightFrameWardCoordinate (faceWardVariation (B.D q.1.1) (w q.1.2)) l q.2) ((θ,v),p) := by
    cases l with
    | some ij =>
      exact flight_frame_time_family E hLift hRadius hO hz hDirection hq hδ hSize hdate ij.1 ij.2
    | none =>
      let start (a : ℝ × (Param × ℝ)) := energyData c (z a.2 + a.1 • direction a.2)
      have hFamily : SmoothFamily start (univ ×ˢ O) := by
        refine ⟨?_, fun m => ?_⟩
        · intro a ha m
          simpa only [start, wardEnergy_ray] using
            x_add (hz.1 a.2 ha.2 m) (x_smul a.1 (hDirection.1 a.2 ha.2 m))
        · have hZ := (hz.2 m).comp contDiff_snd.contDiffOn
            (show MapsTo Prod.snd ((univ : Set ℝ) ×ˢ O) O from fun _ ha => ha.2)
          have hW := (hDirection.2 m).comp contDiff_snd.contDiffOn
            (show MapsTo Prod.snd ((univ : Set ℝ) ×ˢ O) O from fun _ ha => ha.2)
          apply (hZ.add (contDiff_fst.contDiffOn.smul hW)).congr
          intro a ha
          simp only [Function.comp_apply, Pi.smul_apply', start, wardEnergy_ray, coordinates_add
            (hz.1 a.2 ha.2 m) (x_smul a.1 (hDirection.1 a.2 ha.2 m)),
            coordinates_smul a.1 (hDirection.1 a.2 ha.2 m)]
      have hStart : xNorm 6 (start (0,(θ,v))) ≤ δ := by
        simpa only [start, zero_smul, add_zero] using hSize
      obtain ⟨N⟩ := familyBuffer e (isOpen_univ.prod hO)
        (show ((0 : ℝ),(θ,v)) ∈ univ ×ˢ O from ⟨mem_univ _,hq⟩) hFamily hStart hδ
      let I := N.domain ×ˢ Ioo (-N.horizon) N.horizon
      let y (a : (ℝ × (Param × ℝ)) × ℝ) := e.flow (start a.1) a.2
      have hY (a : (ℝ × (Param × ℝ)) × ℝ) (ha : a ∈ I) :
          inBall E.radius (y a) ∧ SmoothEnergy (y a) := by
        have hSlice := (N.equation a.1 ha.1).2.2.1.2 a.2 (Ioo_subset_Icc_self ha.2)
        exact ⟨⟨hSlice.1.1,hSlice.1.2.trans_le hRadius⟩,hSlice.2.1⟩
      let rearrange (a : ℝ × ((Param × ℝ) × Four)) :
          ((ℝ × (Param × ℝ)) × ℝ) × Space3 := (((a.1,a.2.1),a.2.2.1),a.2.2.2)
      have hRearrange : ContDiff ℝ ∞ rearrange := by
        dsimp only [rearrange]
        fun_prop
      have hp : I ×ˢ (univ : Set Space3) ∈ 𝓝 (rearrange (0,((θ,v),p))) :=
        ((N.openDomain.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
          ⟨⟨N.centre,N.publicTime hdate⟩,mem_univ _⟩
      exact timeFamily_parameterRate_contDiffAt
        (((stationarySlice_family_contDiffOn E hY N.planes).2.contDiffAt hp).comp _
          hRearrange.contDiffAt)
  cases u with
  | none => exact hCoordinate
  | some d =>
    let F (q : Param × ℝ) : Four → ℝ :=
      flightFrameWardCoordinate (faceWardVariation (B.D q.1) (w q.2)) l
    change ContDiffAt ℝ ∞ (Function.uncurry F) ((θ,v),p) at hCoordinate
    have hFiber := flight_frame_time_fiber (f := F) (p := ((θ,v),p)) hCoordinate
    change ContDiffAt ℝ ∞ (fun q : (Param × ℝ) × Four => fderiv ℝ (F q.1) q.2 d) ((θ,v),p)
    exact hFiber.clm_apply (contDiffAt_const (c := d))

theorem flight_frame_ward_entry_smul {z : Label} (D : Canonical.Null.Diamond e b z)
    (w : Label) (l : Option (Index × Index)) (u : Option Four) (r : ℝ) (p : Four) :
    flightFrameWardEntry (faceWardVariation D (r • w)) l u p =
      r * flightFrameWardEntry (faceWardVariation D w) l u p := by
  have hCoordinate : flightFrameWardCoordinate (faceWardVariation D (r • w)) l =
      r • flightFrameWardCoordinate (faceWardVariation D w) l := by
    funext q
    cases l with
    | none =>
      let f := fun a : ℝ => scalarPath (e.flow (energyData c (z + a • w))) q
      have h := deriv_comp_mul_left r f 0
      rw [mul_zero] at h
      simpa only [f, flightFrameWardCoordinate, faceWardVariation, Pi.smul_apply,
        smul_smul, mul_comm r] using h
    | some ij =>
      change flightFrameTimeMetric e z (r • w) q ij.1 ij.2 =
        (r • flightFrameTimeMetric e z w q) ij.1 ij.2
      rw [timeMetric_scale]
  cases u with
  | none =>
    change flightFrameWardCoordinate (faceWardVariation D (r • w)) l p = _
    rw [hCoordinate]
    rfl
  | some d =>
    change fderiv ℝ (flightFrameWardCoordinate (faceWardVariation D (r • w)) l) p d = _
    rw [hCoordinate,fderiv_const_smul_field]
    rfl

end QG.Scalar.Fields
