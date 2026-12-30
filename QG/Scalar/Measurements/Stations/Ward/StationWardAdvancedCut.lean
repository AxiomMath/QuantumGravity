import QG.Scalar.Measurements.Stations.Ward.StationWardAdvanced
import QG.Scalar.Measurements.Stations.Rays.StationCutRegularity
import QG.Scalar.Measurements.Stations.Rays.StationCutCurved
import QG.Scalar.Measurements.Stations.Rays.StationCutProjections
import QG.Scalar.Measurements.Stations.Ward.StationWardForm

/-! Equatorial Cauchy cuts of the forced advanced tests. -/

noncomputable section

open Metric MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private cut_time_one cut_velocity_continuousOn
  from QG.Scalar.Measurements.Stations.Rays.StationCutRegularity
open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

namespace StationWardAdvanced

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H}
  {h : ℝ} {f : ModeIndex → QuotientPoint → ℝ}

def momentum (Y : StationWardAdvanced C h f) (m : StationPolarIndex) (r : ℝ) : Duo :=
  facePolarMomentum (stationPolarConnection C.P (D.bondi θ b) m.eigen (0,r))
    (Y.polar m (0,r)) (fderiv ℝ (Y.polar m) (0,r) (1,0))

def cut (Y : StationWardAdvanced C h f) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    StationCutList b S P :=
  stationCutJoin S P
    (fun j => stationCutMode b (order true j) (fun x => Y.scalar j (0,x))
      (fun x => stationWaveTime (Y.scalar j) 1 (0,x)))
    (fun m i => stationCutMode b m.1.val (fun x => Y.polar m (0,x) i)
      (fun x => Y.momentum m x i))

theorem scalarCut (Y : StationWardAdvanced C h f) (j : ModeIndex)
    (hj : j.type = .odd ∨ j.degree < 2) :
    StationCutRegular b (fun x => Y.scalar j (0,x))
      (fun x => stationWaveTime (Y.scalar j) 1 (0,x)) := by
  have hb := C.P.radius_pos
  obtain ⟨hAxis, hZero⟩ := (Y.ordinary j hj).2.1 0 ⟨le_rfl, hb.le⟩
  have hReg (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (Y.scalar j) (0,r) := by
    rcases hr.1.eq_or_lt with hZeroRadius | hPos
    · simpa only [← hZeroRadius] using hAxis
    · have hCone : (0:ℝ) + r ≤ b := by simpa only [zero_add] using hr.2
      exact ((Y.ordinary j hj).1 (0,r) le_rfl hCone hPos).1.of_le (by decide)
  refine ⟨fun r hr => (hReg r hr).comp r (contDiffAt_const.prodMk contDiffAt_id), hZero, ?_⟩
  exact (cut_velocity_continuousOn hReg).congr fun r hr =>
    cut_time_one (hReg r hr).differentiableAt_one

end StationWardAdvanced

namespace StationRankBox

variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {h : ℝ} {f : ModeIndex → QuotientPoint → ℝ} (Y : StationWardAdvanced C h f)

include hθ

theorem advancedPolarCut (m : StationPolarIndex) (i : Fin 2) :
    StationCutRegular b (fun x => Y.polar m (0,x) i) (fun x => Y.momentum m x i) := by
  have hb := C.P.radius_pos
  obtain ⟨hAxis, hZero⟩ := (Y.coupled m).2.1 0 ⟨le_rfl, hb.le⟩
  have hReg (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (Y.polar m) (0,r) := by
    rcases hr.1.eq_or_lt with hZeroRadius | hPos
    · simpa only [← hZeroRadius] using hAxis
    · have hCone : (0:ℝ) + r ≤ b := by simpa only [zero_add] using hr.2
      exact ((Y.coupled m).1 (0,r) le_rfl hCone hPos).1.of_le (by decide)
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
  rcases hr.1.eq_or_lt with hZeroRadius | hPos
  · subst r
    simp only [StationWardAdvanced.momentum, facePolarMomentum, hZero, mulVec_zero,
      Pi.sub_apply, Pi.zero_apply, sub_zero]
  · have hConnection := (hEq (0,r) le_rfl (by simpa only [zero_add] using hr.2) hPos).1
    simp only [StationWardAdvanced.momentum, facePolarMomentum, hConnection, Pi.sub_apply]

theorem advancedClosure (hh : h < b) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    Y.cut S P ∈ closure {z : StationCutList b S P | StationCauchyTest true z} := by
  classical
  have hb := C.P.radius_pos
  let Z := Y.cut S P
  have hSlots (i : StationCutSlot S P) :
      Z i ∈ stationCutSpace b hb (order true (stationCutIndex i)) ∧
        stationCutRim b (Z i) = 0 := by
    rcases i with j | ⟨m, i⟩
    · have hj := ho j.val j.property
      have hReg := Y.scalarCut j.val hj
      have hZero := (Y.ordinary j.val hj).2.2 (0,b) (neg_nonpos.mpr hb.le)
        (by simpa only [zero_add] using hh.le) hb.le
      exact ⟨stationCutSpace_mem hb (order true j.val) hReg,
        (stationCutRim_apply hb (order true j.val) hReg).trans hZero⟩
    · simp only [stationCutIndex, Sum.elim_inr, polarOrder]
      have hReg := R.advancedPolarCut hθ C Y m.val i
      have hZero := (Y.coupled m.val).2.2 (0,b) (neg_nonpos.mpr hb.le)
        (by simpa only [zero_add] using hh.le) hb.le
      exact ⟨stationCutSpace_mem hb m.val.1.val hReg,
        (stationCutRim_apply hb m.val.1.val hReg).trans (congrFun hZero i)⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let n : ℝ := Fintype.card (StationCutSlot S P)
  have hn : 0 < n + 1 := by dsimp only [n]; positivity
  let δ := ε / Real.sqrt (n+1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hn)
  choose z hTest hNear using fun i : StationCutSlot S P =>
    (Metric.mem_closure_iff.mp (stationCutCompact hb _ (hSlots i).1 (hSlots i).2)) δ hδ
  let X : StationCutList b S P := WithLp.toLp 2 z
  refine ⟨X, fun i => hTest i, (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
  change dist Z X ^ 2 < ε^2
  calc
    dist Z X ^ 2 = ∑ i, dist (Z i) (z i) ^ 2 := PiLp.dist_sq_eq_of_L2 Z X
    _ ≤ n * δ^2 := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          (sq_le_sq₀ dist_nonneg hδ.le).mpr (hNear i).le)
    _ < (n+1) * δ^2 := mul_lt_mul_of_pos_right (lt_add_one n) (sq_pos_of_pos hδ)
    _ = ε^2 := by
      rw [show δ = ε / Real.sqrt (n+1) from rfl, div_pow, Real.sq_sqrt hn.le]
      field_simp

end StationRankBox

end QG.Scalar.Measurements.Stations
