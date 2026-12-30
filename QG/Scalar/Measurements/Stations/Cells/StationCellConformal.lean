import Mathlib.Analysis.Calculus.Deriv.MeanValue
import QG.Scalar.Measurements.Stations.Cells.StationCellCore
import QG.Scalar.Measurements.Stations.Cells.StationCellPatch

/-! Compare affine and conformal lengths on the full station band. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The physical conformal radius as a function of physical affine distance. -/
def StationCellCore.conformal (C : StationCellCore) (G b : ℝ) (θ : ℝ × ℝ) (s : ℝ) : ℝ :=
  C.X ((θ.2,b,Real.sqrt (θ.1/(Real.pi*G))),s/b)

variable {C : StationCellCore} {U : Set StationCellPoint}
  {G b y r : ℝ} {u : ℝ × ℝ} {I : Band}

/-- The zero-width site at every point of the entire affine band is regular. -/
theorem StationCellCore.Analytic.conformal_regular (h : C.Analytic U)
    (hT : Set.MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I)
    {θ : ℝ × ℝ} (hθ : θ ∈ Metric.closedBall u r) :
    ∀ s ∈ Icc I.A I.B, C.Regular ((θ.2,b,Real.sqrt (θ.1/(Real.pi*G))),s/b) := by
  have hWidth : I.width ≤ b*r := by linarith only [hI.narrow, I.inside.1]
  have hr : 0 ≤ r := (mul_nonneg_iff_of_pos_left hI.positive).mp
    (I.inside.1.le.trans hWidth)
  intro s hs
  have hAffine : I.center - I.width ≤ s ∧ s ≤ I.center + I.width := hs
  rw [hI.centre] at hAffine
  have hRegion : (θ, s/b, (0:ℝ)) ∈ stationCellRegion u y r := by
    refine ⟨hθ, ⟨(le_div_iff₀ hI.positive).mpr ?_, (div_le_iff₀ hI.positive).mpr ?_⟩,
      neg_nonpos.mpr hr, hr⟩
    · linarith only [hAffine.1, hWidth]
    · linarith only [hAffine.2, hWidth]
  have hZero : (0:ℝ) ∈ StationCellInterval := by norm_num [StationCellInterval]
  simpa [stationCellSite, stationCellParam] using h _ (hT hRegion) 0 hZero

/-- The conformal map is strictly increasing on the closed band and
has a uniform upper bound on its secant slopes. -/
theorem StationCellCore.Analytic.conformal_bound (h : C.Analytic U)
    (hT : Set.MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I) :
    ∃ K > (0:ℝ), ∀ θ ∈ Metric.closedBall u r, ∀ x ∈ Set.Icc I.A I.B, ∀ z ∈ Set.Icc I.A I.B,
      x < z → 0 < C.conformal G b θ z - C.conformal G b θ x ∧
        C.conformal G b θ z - C.conformal G b θ x ≤ K*(z-x) := by
  let P := Metric.closedBall u r ×ˢ Icc I.A I.B
  let site (q : (ℝ × ℝ) × ℝ) : StationCellAxis :=
    ((q.1.2,b,Real.sqrt (q.1.1/(Real.pi*G))),q.2/b)
  let D (q : (ℝ × ℝ) × ℝ) := C.jacobian (site q) / b
  have hRegular (q : (ℝ × ℝ) × ℝ) (hq : q ∈ P) : C.Regular (site q) :=
    h.conformal_regular hT hI hq.1 q.2 hq.2
  have hSite : Continuous site := by unfold site; fun_prop
  have hDContinuous : ContinuousOn D P := fun q hq =>
    (((hRegular q hq).jacobian.continuousAt.comp hSite.continuousAt).div_const b).continuousWithinAt
  have hDPos (q : (ℝ × ℝ) × ℝ) (hq : q ∈ P) : 0 < D q :=
    div_pos (hRegular q hq).positive hI.positive
  have hDerivative (q : (ℝ × ℝ) × ℝ) (hq : q ∈ P) :
      HasDerivAt (C.conformal G b q.1) (D q) q.2 := by
    have hLine : DifferentiableAt ℝ (fun t : ℝ => C.X ((site q).1,t)) (site q).2 :=
      ((hRegular q hq).radius.fun_comp (f := fun t : ℝ => ((site q).1,t))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hInput : HasDerivAt (fun s : ℝ => s/b) (1/b) q.2 := by
      simpa using (hasDerivAt_id' q.2).div_const b
    change HasDerivAt (fun s : ℝ => C.X ((site q).1, s/b))
      (deriv (fun t : ℝ => C.X ((site q).1,t)) (site q).2 / b) q.2
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
      hLine.hasDerivAt.comp q.2 hInput
  have hP : IsCompact P := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hP.bddAbove_image hDContinuous
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro θ hθ x hx z hz hxz
  have hSub : Icc x z ⊆ Icc I.A I.B := Icc_subset_Icc hx.1 hz.2
  have hLocal (s : ℝ) (hs : s ∈ Icc x z) :
      HasDerivAt (C.conformal G b θ) (D (θ,s)) s :=
    hDerivative (θ,s) ⟨hθ,hSub hs⟩
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope
    (C.conformal G b θ) (fun s => D (θ,s)) hxz
    (fun s hs => (hLocal s hs).continuousAt.continuousWithinAt)
    (fun s hs => hLocal s (Ioo_subset_Icc_self hs))
  have hsP : (θ,s) ∈ P := ⟨hθ, hSub (Ioo_subset_Icc_self hs)⟩
  have hSecant : C.conformal G b θ z - C.conformal G b θ x = D (θ,s) * (z-x) :=
    (eq_div_iff (sub_ne_zero.mpr hxz.ne')).mp hSlope |>.symm
  have hBound : D (θ,s) ≤ M := hM ⟨(θ,s), hsP, rfl⟩
  rw [hSecant]
  exact ⟨mul_pos (hDPos _ hsP) (sub_pos.mpr hxz),
    mul_le_mul_of_nonneg_right (by linarith only [hBound, le_max_left M 0]) (sub_nonneg.mpr hxz.le)⟩

theorem StationCellCore.coordinate_conformal (C : StationCellCore) (G : ℝ)
    {b : ℝ} (hb : 0 < b) (θ : ℝ × ℝ) (J : Cell) (ξ : ℝ) :
    C.coordinate (stationCellParam G b (stationCellCoord b θ J)) ξ =
      C.conformal G b θ (J.center+(J.upper-J.lower)*ξ) := by
  unfold StationCellCore.coordinate StationCellCore.conformal stationCellSite
    stationCellParam stationCellCoord
  congr 2
  field_simp [hb.ne']

end QG.Scalar.Measurements.Stations
