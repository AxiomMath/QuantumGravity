import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSymbol
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOpticalInverse
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointImage
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointFamily

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000

theorem flight_frame_ward_joint {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {a τ : ℝ} (D : StationLowDomain e χ τ a) (ha : 0 < a)
    {Ω : Set StationJointPoint} (ho : IsOpen Ω) (h₀ : (((0,a),0),0,0) ∈ Ω) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      let K := closedBall p r
      let y := rimStrengthToAmplitude c
      let W := fun (θ : Param) (q : QuotientPoint) => ((y θ,D.K (y θ,b)),D.bondi θ b q)
      ∀ {U : Set QuotientPoint}, (∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2) →
        K ⊆ D.O →
        (∀ θ ∈ K, 0 < (y θ).1 ∧ ∀ q ∈ U, W θ q ∈ Ω) ∧
        ∀ (f : ℝ × StationJointPoint → ℝ),
          (∀ t ∈ Icc 0 (1/6:ℝ), ∀ w ∈ Ω, w.1.1.1 ≠ 0 → ContDiffAt ℝ ∞ f (t,w)) →
          ∀ («λ₀» : ModeIndex → ℝ), (∀ j, «λ₀» j ∈ Icc 0 (1/6:ℝ)) →
            FlightFrameWardSymbol (↥K) U (fun i j q => f («λ₀» j, W i.val q)) := by
  have hClock₁ : ContDiffAt ℝ 1 D.K ((0,a),0) := D.clock.of_le (by simp)
  obtain ⟨S, hS, hClockS⟩ := hClock₁.contDiffOn le_rfl (by simp)
  obtain ⟨ρ, hρ, hSub⟩ := Metric.mem_nhds_iff.mp hS
  let δ := min ρ D.ε
  have hδ : 0 < δ := lt_min hρ D.patch.width
  have hClock : ContinuousOn D.K (ball ((0,a) : Param) δ ×ˢ Ioo 0 δ) := by
    refine hClockS.continuousOn.mono ?_
    intro w hw
    apply hSub
    rw [← ball_prod_same ((0,a) : Param) (0:ℝ) ρ]
    refine ⟨ball_subset_ball (min_le_left _ _) hw.1, ?_⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨(neg_lt_zero.mpr hρ).trans hw.2.1, hw.2.2.trans_le (min_le_left _ _)⟩
  filter_upwards [D.jointImage ha ho h₀ hδ, Ioo_mem_nhdsGT hδ] with b hImage hb
  filter_upwards [hImage] with η hη
  filter_upwards [hη] with r hr
  intro p K y W U hU hKO
  obtain ⟨T, _, hTΩ, hTNe, hCone⟩ := hr
  have hbMark : b ∈ Icc b (2*b) := ⟨le_rfl, by linarith only [hb.1]⟩
  have hRead (θ : Param) (hθ : θ ∈ K) :
      y θ ∈ ball ((0,a) : Param) δ ∧ 0 < (y θ).1 ∧ ∀ q ∈ U, W θ q ∈ T := by
    obtain ⟨hy, hpos, hW⟩ := hCone b hbMark hb θ hθ
    refine ⟨hy, hpos, ?_⟩
    intro q hq
    obtain ⟨ht, hs, hrad⟩ := hU q hq
    exact hW q ht hs hrad
  refine ⟨fun θ hθ => ⟨(hRead θ hθ).2.1, fun q hq => hTΩ ((hRead θ hθ).2.2 q hq)⟩, ?_⟩
  intro f hf lambda0 hLambda
  let chart (θ : Param) : Param × (Param × ℝ) := (θ,y θ,D.K (y θ,b))
  have hy : Continuous y := by unfold y rimStrengthToAmplitude; fun_prop
  have hParam : ContinuousOn (fun θ : Param => (y θ,b)) K :=
    hy.continuousOn.prodMk continuousOn_const
  have hChart : ContinuousOn chart K :=
    continuousOn_id.prodMk (hy.continuousOn.prodMk
      (hClock.comp hParam (fun θ hθ => ⟨(hRead θ hθ).1,hb⟩)))
  let B := Icc (0:ℝ) (1/6) ×ˢ (chart '' K)
  have hB : IsCompact B :=
    isCompact_Icc.prod ((isCompact_closedBall p r).image_of_continuousOn hChart)
  have hNeg : -D.ε < 0 := neg_lt_zero.mpr D.patch.width
  have hbOpt : b ∈ stationOpticalInterval D.ε :=
    ⟨hNeg.trans hb.1, hb.2.trans_le (min_le_right _ _)⟩
  let O := stationOpticalSquare D.ε ∩
    {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε}
  have hOpen : IsOpen (D.O ×ˢ O) := D.patch.opened.prod
    ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.preimage (continuous_fst.add continuous_snd)))
  have hUO : U ⊆ O := by
    intro q hq
    obtain ⟨ht, hSum, hrad⟩ := hU q hq
    have hs : q.1 + q.2 < D.ε := hSum.trans_lt hbOpt.2
    exact ⟨⟨⟨hNeg.trans_le ht,(le_add_of_nonneg_right hrad).trans_lt hs⟩,
      ⟨hNeg.trans_le hrad,(le_add_of_nonneg_left ht).trans_lt hs⟩⟩,
      ⟨hNeg.trans_le (add_nonneg ht hrad),hs⟩⟩
  have hBondi : ContDiffOn ℝ ∞ (fun z : Param × QuotientPoint => D.bondi z.1 b z.2)
      (D.O ×ˢ O) := (flight_frame_ward_optical_inverse D hbOpt).1
  let select (z : (ℝ × (Param × (Param × ℝ))) × QuotientPoint) : Param × QuotientPoint :=
    (z.1.2.1,z.2)
  have hSelect : ContDiff ℝ ∞ select := contDiff_fst.snd.fst.prodMk contDiff_snd
  let eval (z : (ℝ × (Param × (Param × ℝ))) × QuotientPoint) : ℝ × StationJointPoint :=
    (z.1.1,z.1.2.2,D.bondi (select z).1 b (select z).2)
  let sample (i : ↥K) (j : ModeIndex) := (lambda0 j, chart i.val)
  change FlightFrameWardSymbol (↥K) U (fun i j q => (f ∘ eval) (sample i j,q))
  refine .smooth hB sample (fun i j => ⟨hLambda j,⟨i.val,i.property,rfl⟩⟩) (f ∘ eval) ?_
  rintro ⟨t,z⟩ ⟨ht, θ, hθ, rfl⟩ q hq
  have hBondiAt : ContDiffAt ℝ ∞ (fun z : Param × QuotientPoint => D.bondi z.1 b z.2) (θ,q) :=
    hBondi.contDiffAt (hOpen.mem_nhds ⟨hKO hθ,hUO hq⟩)
  have hBondiSelected := hBondiAt.comp ((t,chart θ),q) hSelect.contDiffAt
  have hEval : ContDiffAt ℝ ∞ eval ((t,chart θ),q) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.snd.prodMk hBondiSelected)
  have hW := (hRead θ hθ).2.2 q hq
  exact (hf t ht (W θ q) (hTΩ hW) (hTNe _ hW)).comp ((t,chart θ),q) hEval

end QG.Scalar.Fields
