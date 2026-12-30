import QG.Scalar.Measurements.Stations.Rays.StationCutList
import QG.Scalar.Measurements.Stations.Rays.StationCapScale
import QG.Scalar.Measurements.Stations.Rays.StationCutRegularity

/-! The equatorial Cauchy cut of a curved station cap. -/

noncomputable section

open Metric MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

def StationCapField.cut {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H}
    {W : Profile} (Y : StationCapField C W) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    StationCutList b S P :=
  stationCutJoin S P
    (fun j => stationCutMode b (order true j) (fun x => Y.scalar j (0,x))
      (fun x => stationWaveTime (Y.scalar j) 1 (0,x)))
    (fun m i => stationCutMode b m.1.val (fun x => Y.polar m (0,x) i)
      (fun x => Y.polarMomentum m x i))

namespace StationRankBox

variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {W G : Profile} (Y : StationCapField C W) (T : StationCapField C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)

include hθ ho

theorem cut_bound :
    Y.canonicalEnergy S P ≤ ‖Y.cut S P‖^2 ∧ ‖Y.cut S P‖^2 ≤ 5 * Y.canonicalEnergy S P := by
  unfold StationCapField.cut StationCapField.canonicalEnergy
  refine stationCutJoin_bound S P _ _ _ _ ?_ ?_
  · intro j hj
    exact stationCutMode_bound C.P.radius_pos (order true j)
      ((Y.ordinary j (ho j hj)).1.equator C.P.radius_pos)
  · intro m _ i
    exact stationCutMode_bound C.P.radius_pos m.1.val (R.polarEquator hθ C Y m i)

theorem cut_form : (Y.cut S P).form (T.cut S P) = Y.form T S P := by
  have hb := C.P.radius_pos
  unfold StationCapField.cut StationCapField.form
  rw [stationCutJoin_form]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simpa only [stationWaveAdvancedForm, sub_zero] using
      stationCutMode_form hb (order true j) ((Y.ordinary j (ho j hj)).1.equator hb)
        ((T.ordinary j (ho j hj)).1.equator hb)
  · apply Finset.sum_congr rfl
    intro m _
    let wronskian (i : Fin 2) (x : ℝ) :=
      T.polar m (0,x) i * Y.polarMomentum m x i -
        T.polarMomentum m x i * Y.polar m (0,x) i
    have hInt (i : Fin 2) : IntervalIntegrable (wronskian i) volume 0 b := by
      obtain ⟨hY, _, hpY⟩ := R.polarEquator hθ C Y m i
      obtain ⟨hT, _, hpT⟩ := R.polarEquator hθ C T m i
      have hY' : ContinuousOn (fun x => Y.polar m (0,x) i) (Icc 0 b) :=
        fun x hx => (hY x hx).continuousAt.continuousWithinAt
      have hT' : ContinuousOn (fun x => T.polar m (0,x) i) (Icc 0 b) :=
        fun x hx => (hT x hx).continuousAt.continuousWithinAt
      exact ((hT'.mul hpY).sub (hpT.mul hY')).intervalIntegrable_of_Icc hb.le
    calc
      _ = ∑ i, ∫ x in (0:ℝ)..b, wronskian i x := by
        apply Finset.sum_congr rfl
        intro i _
        exact stationCutMode_form hb m.1.val (R.polarEquator hθ C Y m i)
          (R.polarEquator hθ C T m i)
      _ = ∫ x in (0:ℝ)..b, ∑ i, wronskian i x :=
        (intervalIntegral.integral_finsetSum (fun i _ => hInt i)).symm
      _ = _ := by
        simp only [wronskian, stationPolarAdvancedForm, StationCapField.polarMomentum,
          dotProduct, Finset.sum_sub_distrib]

theorem cut_sub : (Y.diff T).cut S P = Y.cut S P - T.cut S P := by
  have hb := C.P.radius_pos
  apply PiLp.ext
  intro slot
  rcases slot with j | ⟨m, i⟩
  · simp only [StationCapField.cut, stationCutJoin, PiLp.toLp_apply, PiLp.sub_apply, Sum.elim_inl]
    have hj := ho j.val j.property
    refine stationCutMode_sub hb (order true j.val) ((Y.ordinary j.val hj).1.equator hb)
      ((T.ordinary j.val hj).1.equator hb) (((Y.diff T).ordinary j.val hj).1.equator hb) ?_
    intro x hx
    exact ⟨rfl, (Y.ordinary j.val hj).1.equator_sub (T.ordinary j.val hj).1 x hx⟩
  · simp only [StationCapField.cut, stationCutJoin, PiLp.toLp_apply, PiLp.sub_apply, Sum.elim_inr]
    refine stationCutMode_sub hb m.val.1.val (R.polarEquator hθ C Y m.val i)
      (R.polarEquator hθ C T m.val i) (R.polarEquator hθ C (Y.diff T) m.val i) ?_
    intro x hx
    exact ⟨rfl, congrFun (Y.momentum_diff T m.val x hx) i⟩

theorem cut_scale (r : ℝ) : (Y.scale r).cut S P = r • Y.cut S P := by
  have hb := C.P.radius_pos
  apply PiLp.ext
  intro slot
  rcases slot with j | ⟨m, i⟩
  · simp only [StationCapField.cut, stationCutJoin, PiLp.toLp_apply, PiLp.smul_apply, Sum.elim_inl]
    have hj := ho j.val j.property
    refine stationCutMode_scale hb (order true j.val) r ((Y.ordinary j.val hj).1.equator hb)
      (((Y.scale r).ordinary j.val hj).1.equator hb) ?_
    intro x hx
    exact ⟨rfl, (Y.ordinary j.val hj).1.equator_scale r x hx⟩
  · simp only [StationCapField.cut, stationCutJoin, PiLp.toLp_apply, PiLp.smul_apply, Sum.elim_inr]
    refine stationCutMode_scale hb m.val.1.val r (R.polarEquator hθ C Y m.val i)
      (R.polarEquator hθ C (Y.scale r) m.val i) ?_
    intro x hx
    exact ⟨rfl, congrFun (Y.momentum_scale r m.val x hx) i⟩

end StationRankBox
end QG.Scalar.Measurements.Stations
