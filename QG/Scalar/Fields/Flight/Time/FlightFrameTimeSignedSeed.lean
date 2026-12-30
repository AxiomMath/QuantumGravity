import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCone

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open Canonical Canonical.BH.RegularFlow Canonical.TangentBuffer
open private rimSignedSeedLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private family_xNorm_continuousOn from QG.Scalar.Geometry.Flow.AffineBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem flight_frame_time_signed_seed {c : Constants} (F : EinsteinFlow c) (χ : Test) :
    ∃ I : Set (Param × ℝ), IsOpen I ∧ 0 ∈ I ∧
      let y := fun q : Param × ℝ => F.flow (energyData c (rimSignedSeedLabel χ q.1)) q.2
      let H := fun q z => baseDensityValues c (y q) (F.base.lift (y q)) z
      FlightFrameDegree I 1 (fun q z => flightFrameCone (H q z)) (fun k => (‖k‖:ℂ)) ∧
      ∀ q ∈ I, ∀ z : Space3, 0 < (1+(H q z).lapseCorrection)/(flightFrameRoot (H q z))^2 := by
  let seed (p : Param) := energyData c (rimSignedSeedLabel χ p)
  let y (q : Param × ℝ) := F.flow (seed q.1) q.2
  let H (q : Param × ℝ) (z : Space3) := baseDensityValues c (y q) (F.base.lift (y q)) z
  have hSeedZero : seed 0 = 0 := by simp [seed, rimSignedSeedLabel]
  obtain ⟨d, hd, _, τ, hτ, _, hRegular⟩ := F.family_smooth
  obtain ⟨ρ, hρ, _, T, hT, _, _, hData, hCoordinates, _⟩ :=
    hRegular (x := seed) (O := univ) (p := (0 : Param)) (δ := d)
      isOpen_univ (mem_univ _) (rimSignedSeed_smoothFamily c χ)
      (by rw [hSeedZero, xNorm_zero]; exact hd.le) ⟨hd, le_rfl⟩
  let O := Metric.ball (0 : Param) ρ ×ˢ Ioo (-T) T
  have hOpen : IsOpen O := Metric.isOpen_ball.prod isOpen_Ioo
  have hTPos : 0 < T := (div_pos hτ hd).trans hT
  have hCenter : (0 : Param × ℝ) ∈ O :=
    ⟨Metric.mem_ball_self hρ, ⟨neg_lt_zero.mpr hTPos, hTPos⟩⟩
  have hDomain (q : Param × ℝ) (hq : q ∈ O) : inBall F.radius (y q) ∧ SmoothEnergy (y q) := by
    obtain ⟨hb, hs, _⟩ := (hData q.1 hq.1).2.2.2 q.2 (Ioo_subset_Icc_self hq.2)
    exact ⟨hb, hs⟩
  have hSmooth : SmoothFamily y O := ⟨fun q hq => (hDomain q hq).2, hCoordinates⟩
  have hNorm : ContinuousOn (fun q => xNorm 2 (y q)) O := family_xNorm_continuousOn hSmooth 2
  have hInitial : y 0 =ᵐ[volume] (0 : Amp) :=
    ((hData 0 hCenter.1).2.2.1).trans (EventuallyEq.of_eq hSeedZero)
  have hNormZero : xNorm 2 (y 0) = 0 := (xNorm_eq_of_ae 2 hInitial).trans (xNorm_zero 2)
  have hPositive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hCone, hr⟩ := ((flight_frame_graph_cone (E := Param × ℝ) F.base).and hPositive).exists
  let I := O ∩ {q | xNorm 2 (y q) < r}
  have hIOpen : IsOpen I := hNorm.isOpen_inter_preimage hOpen isOpen_Iio
  have hIOrigin : 0 ∈ I := ⟨hCenter, by simpa only [mem_ofPred_eq, hNormZero] using hr⟩
  have hDegree : FlightFrameDegree I 1 (fun q z => flightFrameCone (H q z))
      (fun k => (‖k‖ : ℂ)) :=
    hCone (I := I) (y := y) (fun q hq => ⟨(hDomain q hq.1).2, hq.2.le⟩)
      (fun m => (hSmooth.2 m).mono inter_subset_left)
  refine ⟨I, hIOpen, hIOrigin, hDegree, ?_⟩
  intro q hq z
  obtain ⟨hb, hs⟩ := hDomain q hq.1
  have hBase : inBall F.base.radius (y q) := ⟨hb.1, hb.2.trans_le (F.subset.trans F.gradient.subset)⟩
  have hMargins := (F.base.constrained (y q) hBase hs).1.margins z
  have hLapse : 0 < 1 + (H q z).lapseCorrection := hMargins.2.1
  have hDiagonal : 0 < (H q z).metric 0 0 := hMargins.1.diag_pos
  exact div_pos hLapse (pow_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hDiagonal)) _)

end QG.Scalar.Fields
