import QG.Scalar.Fields.Flight.Time.FlightFrameTimeProjection

/-! The odd angular projection of the time vector on an open time strip. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private QG.Scalar.Laboratory.oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

def flightFrameTimeVector (h : Metric4) (p : QuotientPoint) (a b d : ℝ)
    (j : Axis) (x : Space3) : ℝ :=
  let y := (p.1,p.2 • x)
  a * h y 0 j.succ - b * (∑ i : Axis, h y i.succ j.succ * x i) +
    d * ((∑ i : Axis, fderiv ℝ (fun z => h z i.succ j.succ) y (1,0) * x i) -
      fderiv ℝ (fun z => h z 0 j.succ) y (0,x))

theorem flight_frame_time_vector (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (h : Metric4) {O : Set ℝ} (hO : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun z => h z i j) (Prod.fst ⁻¹' O))
    {p : QuotientPoint} (ht : p.1 ∈ O) (a b d : ℝ) :
    a * stationMomentumTemporal H m h p - b * stationMomentumRadial H m h p +
      d * (fderiv ℝ (stationMomentumRadial H m h) p (1,0) -
        fderiv ℝ (stationMomentumTemporal H m h) p (0,1)) =
    (∫ n : Angle, ∑ j : Axis, flightFrameTimeVector h p a b d j n.val *
      oddCurl (H.atMode m) n.val j ∂solid) / angular m := by
  let y (x : Space3) : Four := (p.1,p.2 • x)
  let T (j : Axis) (x : Space3) := h (y x) 0 j.succ
  let R (j : Axis) (x : Space3) := ∑ i : Axis, h (y x) i.succ j.succ * x i
  let DT (j : Axis) (x : Space3) := fderiv ℝ (fun z => h z 0 j.succ) (y x) (0,x)
  let DR (j : Axis) (x : Space3) :=
    ∑ i : Axis, fderiv ℝ (fun z => h z i.succ j.succ) (y x) (1,0) * x i
  let W (A : Axis → Space3 → ℝ) (x : Space3) :=
    ∑ j : Axis, A j x * oddCurl (H.atMode m) x j
  have hy : Continuous y := continuous_const.prodMk (continuous_const_smul p.2)
  have hEntry (n : Angle) (i j : Index) :
      ContDiffAt ℝ 1 (fun z => h z i j) (y n.val) :=
    (hs i j).contDiffAt ((hO.preimage continuous_fst).mem_nhds ht)
  have hValue (n : Angle) (i j : Index) :
      ContinuousAt (fun x => h (y x) i j) n.val :=
    (hEntry n i j).continuousAt.comp hy.continuousAt
  have hDeriv (n : Angle) (i j : Index) :
      ContinuousAt (fun x => fderiv ℝ (fun z => h z i j) (y x)) n.val :=
    ((hEntry n i j).continuousAt_fderiv one_ne_zero).comp hy.continuousAt
  have hCoord (n : Angle) (i : Axis) :
      ContinuousAt (fun x : Space3 => x i) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
  have hInt {A : Axis → Space3 → ℝ}
      (hA : ∀ (n : Angle) (j : Axis), ContinuousAt (A j) n.val) :
      Integrable (fun n : Angle => W A n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      continuousAt_finsetSum _ fun j _ =>
        (hA n j).mul ((QG.Scalar.Laboratory.oddEnergy_weight_smooth H hm n j).continuousAt)
  have hTI := hInt (A := T) fun n j => hValue n 0 j.succ
  have hRI := hInt (A := R) fun n j =>
    continuousAt_finsetSum _ fun i _ => (hValue n i.succ j.succ).mul (hCoord n i)
  have hDTI := hInt (A := DT) fun n j =>
    (hDeriv n 0 j.succ).clm_apply (continuousAt_const.prodMk continuousAt_id)
  have hDRI := hInt (A := DR) fun n j =>
    continuousAt_finsetSum _ fun i _ =>
      ((hDeriv n i.succ j.succ).clm_apply continuousAt_const).mul (hCoord n i)
  obtain ⟨_, _, hDT, hDR⟩ := flight_frame_time_projection H m hm h hO hs ht
  rw [hDT, hDR]
  change a * ((∫ n : Angle, W T n.val ∂solid) / angular m) -
    b * ((∫ n : Angle, W R n.val ∂solid) / angular m) +
    d * (((∫ n : Angle, W DR n.val ∂solid) / angular m) -
      ((∫ n : Angle, W DT n.val ∂solid) / angular m)) = _
  have hPointwise (n : Angle) :
      (∑ j : Axis, flightFrameTimeVector h p a b d j n.val * oddCurl (H.atMode m) n.val j) =
      a * W T n.val - b * W R n.val + d * (W DR n.val - W DT n.val) := by
    change (∑ j : Axis, (a * T j n.val - b * R j n.val + d * (DR j n.val - DT j n.val)) *
      oddCurl (H.atMode m) n.val j) = _
    simp only [W, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [integral_congr_ae (.of_forall hPointwise),
    integral_add ((hTI.const_mul a).sub' (hRI.const_mul b)) ((hDRI.sub' hDTI).const_mul d),
    integral_sub (hTI.const_mul a) (hRI.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub hDRI hDTI]
  simp only [div_eq_mul_inv]
  ring

end QG.Scalar.Fields
