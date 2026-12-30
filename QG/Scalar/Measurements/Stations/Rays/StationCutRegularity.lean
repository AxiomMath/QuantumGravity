import QG.Scalar.Measurements.Stations.Rays.StationMatchedCap
import QG.Scalar.Measurements.Stations.Optics.StationRankPatch

/-! Regularity and linearity of the equatorial Cauchy data. -/

noncomputable section

open Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private angularSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem cut_time_one {Y : QuotientPoint → ℝ} {p : QuotientPoint}
    (hY : DifferentiableAt ℝ Y p) : stationWaveTime Y 1 p = fderiv ℝ Y p (1,0) := by
  rw [stationWaveTime, iteratedDeriv_one]
  exact angularSliceDeriv_eq hY

private theorem cut_velocity_continuousOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {F : QuotientPoint → E}
    (hF : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 F (0,r)) :
    ContinuousOn (fun r : ℝ => fderiv ℝ F (0,r) (1,0)) (Icc 0 b) := by
  intro r hr
  have h := ((hF r hr).fderiv_right (m := 0) (by decide)).clm_apply
    (contDiffAt_const (c := ((1,0) : QuotientPoint)))
  exact (h.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {G W : Profile}

theorem StationWaveField.equator {d : ℝ} (hd : 0 < d) {V Y : QuotientPoint → ℝ}
    (hY : StationWaveField d 0 0 V Y (fun _ r => Y (d-r,r))) :
    (∀ x ∈ Icc 0 d, ContDiffAt ℝ 1 (fun r => Y (0,r)) x) ∧ Y (0,0) = 0 ∧
      ContinuousOn (fun r => stationWaveTime Y 1 (0,r)) (Icc 0 d) := by
  have hAxis := hY.axis 0 ⟨le_rfl, hd.le⟩ 0 le_rfl
  rw [stationWaveTime_zero] at hAxis
  have hReg (r : ℝ) (hr : r ∈ Icc 0 d) : ContDiffAt ℝ 1 Y (0,r) := by
    rcases hr.1.eq_or_lt with h | h
    · simpa only [← h] using hAxis.1
    · exact (hY.regular (0,r) le_rfl (by simpa only [zero_add] using hr.2) h).of_le (by decide)
  refine ⟨fun r hr => (hReg r hr).comp r (contDiffAt_const.prodMk contDiffAt_id), hAxis.2, ?_⟩
  exact (cut_velocity_continuousOn hReg).congr fun r hr =>
    cut_time_one (hReg r hr).differentiableAt_one

theorem StationRankBox.polarEquator (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {G : Profile} (Y : StationCapField C G) (m : StationPolarIndex) (i : Fin 2) :
    (∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 (fun r => Y.polar m (0,r) i) x) ∧
      Y.polar m (0,0) i = 0 ∧ ContinuousOn (fun r => Y.polarMomentum m r i) (Icc 0 b) := by
  have hb := C.P.radius_pos
  have hY := (Y.coupled m).1
  obtain ⟨hAxis, hZero⟩ := hY.axis 0 ⟨le_rfl, hb.le⟩
  have hReg (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (Y.polar m) (0,r) := by
    rcases hr.1.eq_or_lt with h | h
    · simpa only [← h] using hAxis
    · exact (hY.wave (0,r) le_rfl (by simpa only [zero_add] using hr.2) h).1.of_le (by decide)
  have hCut (j : Fin 2) (r : ℝ) (hr : r ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (fun s => Y.polar m (0,s) j) r :=
    (contDiffAt_pi.mp (hReg r hr) j).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hVelocity : ContinuousOn (fun r => fderiv ℝ (Y.polar m) (0,r) (1,0) i) (Icc 0 b) :=
    (continuous_apply i).comp_continuousOn (cut_velocity_continuousOn hReg)
  obtain ⟨Ω, ho, hΩ, hQ, hu, _⟩ := R.patch hb hθ
  obtain ⟨O, _, hOpen, A, _, hA, _, hEq⟩ := C.chart.polarSmooth hχ C.hz ho hΩ hQ hu m.six
  have hMap : MapsTo (fun r : ℝ => ((0,r) : QuotientPoint)) (Icc 0 b) O := by
    intro r hr
    exact hOpen (0,r) le_rfl (by simpa only [zero_add] using hr.2) hr.1
  have hProduct : ContinuousOn (fun r : ℝ => (A (0,r) *ᵥ Y.polar m (0,r)) i) (Icc 0 b) := by
    simp only [Matrix.mulVec_apply, dotProduct]
    apply continuousOn_finsetSum _
    intro j _
    have hEntry : ContinuousOn (fun r : ℝ => A (0,r) i j) (Icc 0 b) :=
      (hA i j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hMap
    exact hEntry.mul (fun r hr => (hCut j r hr).continuousAt.continuousWithinAt)
  refine ⟨hCut i, congrFun hZero i, (hVelocity.sub hProduct).congr ?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp only [StationCapField.polarMomentum, facePolarMomentum, hZero, mulVec_zero,
      Pi.sub_apply, Pi.zero_apply, sub_zero]
  · have hConnection := (hEq (0,r) le_rfl (by simpa only [zero_add] using hr.2) h).1
    simp only [StationCapField.polarMomentum, facePolarMomentum, hConnection, Pi.sub_apply]

theorem StationWaveField.equator_sub {d : ℝ} {V Y T : QuotientPoint → ℝ}
    (hY : StationWaveField d 0 0 V Y (fun _ r => Y (d-r,r)))
    (hT : StationWaveField d 0 0 V T (fun _ r => T (d-r,r))) (x : ℝ) (hx : x ∈ Ioo 0 d) :
    stationWaveTime (Y-T) 1 (0,x) = stationWaveTime Y 1 (0,x) - stationWaveTime T 1 (0,x) := by
  have hCut : (0 : ℝ) + x ≤ d := by simpa only [zero_add] using hx.2.le
  have hy := (hY.regular (0,x) le_rfl hCut hx.1).differentiableAt (by decide)
  have ht := (hT.regular (0,x) le_rfl hCut hx.1).differentiableAt (by decide)
  rw [cut_time_one (hy.sub ht), cut_time_one hy, cut_time_one ht, fderiv_sub hy ht, _root_.sub_apply]

theorem StationWaveField.equator_scale {d : ℝ} {V Y : QuotientPoint → ℝ}
    (hY : StationWaveField d 0 0 V Y (fun _ r => Y (d-r,r))) (c x : ℝ) (hx : x ∈ Ioo 0 d) :
    stationWaveTime (c • Y) 1 (0,x) = c * stationWaveTime Y 1 (0,x) := by
  have hCut : (0 : ℝ) + x ≤ d := by simpa only [zero_add] using hx.2.le
  have hy := (hY.regular (0,x) le_rfl hCut hx.1).differentiableAt (by decide)
  rw [cut_time_one (hy.const_smul c), cut_time_one hy, fderiv_const_smul hy, _root_.smul_apply]
  rfl

end QG.Scalar.Measurements.Stations
