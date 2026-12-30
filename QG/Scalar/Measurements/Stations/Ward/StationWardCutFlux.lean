import QG.Scalar.Measurements.Stations.Ward.StationWardAdvancedCut
import QG.Scalar.Measurements.Stations.Ward.StationWardColumnFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux
import QG.Scalar.Measurements.Stations.Rays.StationCutCurved

/-! The signed flux of the complete finite Ward Cauchy cut. -/

noncomputable section

open Metric MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.advancedFlux (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {T h : ℝ} (ht : 0 < T) (htb : T < b) (hh : h < b)
    {f g : ModeIndex → QuotientPoint → ℝ} (Y : StationWardAdvanced C h f)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (Z : ModeIndex → QuotientPoint → ℝ) (U : StationPolarIndex → QuotientPoint → Duo)
    (π : StationPolarIndex → ℝ → Duo)
    (hπ : ∀ m r, π m r =
      facePolarMomentum (stationPolarConnection C.P (D.bondi θ b) m.eigen (0,r))
        (U m (0,r)) (fderiv ℝ (U m) (0,r) (1,0)))
    (hz : ∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
        ContDiffAt ℝ 2 (Z j) q ∧
        stationWaveResidual (stationScalarPotential C.P (D.bondi θ b)
          (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) j) (Z j) q = g j q) ∧
      (∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 (Z j) (t,0) ∧ Z j (t,0) = 0) ∧
      StationCutRegular b (fun r => Z j (0,r)) (fun r => stationWaveTime (Z j) 1 (0,r)))
    (hu : ∀ m : StationPolarIndex,
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
        ContDiffAt ℝ 2 (U m) q ∧
        stationPolarOperator (stationPolarConnection C.P (D.bondi θ b) m.eigen)
          (stationPolarPotential C.P (D.bondi θ b) m.eigen) (U m) q =
          fun i => g (seedMasterHighPair m.1.property m.2 i) q) ∧
      (∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 (U m) (t,0) ∧ U m (t,0) = 0) ∧
      ∀ i, StationCutRegular b (fun r => U m (0,r) i) (fun r => π m r i))
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (hs : ∀ j, ∀ q ∈ tsupport (f j) ∪ tsupport (g j),
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b) :
    (Y.cut S P).form (stationCutJoin S P
      (fun j => stationCutMode b (order true j) (fun r => Z j (0,r))
        (fun r => stationWaveTime (Z j) 1 (0,r)))
      (fun m i => stationCutMode b m.1.val (fun r => U m (0,r) i) (fun r => π m r i))) =
      (∑ j ∈ S, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Y.scalar j (t,r) * g j (t,r) - Z j (t,r) * f j (t,r)) +
      ∑ m ∈ P, ∑ i, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Y.polar m (t,r) i * g (seedMasterHighPair m.1.property m.2 i) (t,r) -
          U m (t,r) i * f (seedMasterHighPair m.1.property m.2 i) (t,r) := by
  have hb := C.P.radius_pos
  unfold StationWardAdvanced.cut
  rw [stationCutJoin_form]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hMode := ho j hj
    obtain ⟨hEquation, hAxis, hFuture⟩ := Y.ordinary j hMode
    have hAdvanced : StationWaveAdvancedField 0 b
        (stationScalarPotential C.P (D.bondi θ b) (fun q => R.u (θ,q))
          (fun q => R.v (θ,q)) j) (Y.scalar j) (f j) := by
      refine ⟨hEquation, hAxis, ?_⟩
      intro r hr
      have hrb : r ≤ b := by simpa only [sub_zero] using hr.2
      exact hFuture (b-r,r) ((neg_nonpos.mpr hb.le).trans (sub_nonneg.mpr hrb))
        (by simpa only [sub_add_cancel] using hh.le) hr.1.le
    calc
      _ = stationWaveAdvancedForm 0 b (Y.scalar j) (Z j) := by
        simpa only [stationWaveAdvancedForm, sub_zero] using
          stationCutMode_form hb (order true j) (Y.scalarCut j hMode) (hz j hMode).2.2
      _ = _ := by
        simpa only [sub_zero] using stationWaveMixedFlux ht htb hAdvanced (hz j hMode).1
          (hz j hMode).2.1 (hf j) (hg j) (hs j)
  · apply Finset.sum_congr rfl
    intro m _
    let wronskian (i : Fin 2) (r : ℝ) :=
      U m (0,r) i * Y.momentum m r i - π m r i * Y.polar m (0,r) i
    have hY (i : Fin 2) := R.advancedPolarCut hθ C Y m i
    have hInt (i : Fin 2) : IntervalIntegrable (wronskian i) volume 0 b := by
      obtain ⟨hYVal, _, hYMom⟩ := hY i
      obtain ⟨hUVal, _, hUMom⟩ := (hu m).2.2 i
      have hYContinuous : ContinuousOn (fun r => Y.polar m (0,r) i) (Icc 0 b) :=
        fun r hr => (hYVal r hr).continuousAt.continuousWithinAt
      have hUContinuous : ContinuousOn (fun r => U m (0,r) i) (Icc 0 b) :=
        fun r hr => (hUVal r hr).continuousAt.continuousWithinAt
      exact ((hUContinuous.mul hYMom).sub
        (hUMom.mul hYContinuous)).intervalIntegrable_of_Icc hb.le
    calc
      _ = ∑ i, ∫ r in (0:ℝ)..b, wronskian i r := by
        apply Finset.sum_congr rfl
        intro i _
        exact stationCutMode_form hb m.1.val (hY i) ((hu m).2.2 i)
      _ = ∫ r in (0:ℝ)..b, ∑ i, wronskian i r :=
        (intervalIntegral.integral_finsetSum (fun i _ => hInt i)).symm
      _ = stationPolarAdvancedForm b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
          (Y.polar m) (U m) := by
        simp only [wronskian, stationPolarAdvancedForm, StationWardAdvanced.momentum,
          hπ, dotProduct, Finset.sum_sub_distrib]
      _ = _ := Y.columnFlux ht htb hh m (hu m).1 (hu m).2.1 hf hg hs

end QG.Scalar.Measurements.Stations
