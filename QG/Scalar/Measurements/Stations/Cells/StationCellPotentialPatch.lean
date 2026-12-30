import QG.Scalar.Measurements.Stations.Cells.StationCellConformal

/-! The odd potential on an open neighborhood of the conformal face. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Write the two potential coefficients in the chart `τ = t + x`. -/
def StationCellCore.chartPotential (C : StationCellCore) (p : StationCellPoint) (a : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  C.part false ((p.1.2,z.2),z.1-z.2) + a*C.part true ((p.1.2,z.2),z.1-z.2)

/-- At the physical face, time translation in the chart preserves the
potential derivatives defining the row jets. -/
theorem StationCellCore.chartPotential_jet (C : StationCellCore)
    (p : StationCellPoint) (a : ℝ) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t => C.chartPotential p a (t,x)) p.1.2.2.1 =
      C.potential p a i x := by
  let V (t : ℝ) := C.part false ((p.1.2,x),t) + a*C.part true ((p.1.2,x),t)
  change iteratedDeriv i (fun t => V (t-x)) p.1.2.2.1 =
    iteratedDeriv i V (p.1.2.2.1-x)
  rw [iteratedDeriv_comp_sub_const]

variable {C : StationCellCore} {U : Set StationCellPoint}
  {G b y r : ℝ} {u : ℝ × ℝ} {I : Band}

/-- A single open patch contains the full conformal face of the closed
band and works simultaneously for every angular parameter. -/
theorem StationCellCore.Analytic.conformal_open (h : C.Analytic U)
    (hT : Set.MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I)
    {θ : ℝ × ℝ} (hθ : θ ∈ Metric.closedBall u r) :
    let X := C.conformal G b θ
    let p := stationCellParam G b (θ,0,0)
    ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧
      (∀ x ∈ Icc (X I.A) (X I.B), (b,x) ∈ Ω) ∧
      ∀ z ∈ Ω, ∀ a, ContDiffAt ℝ ∞ (C.chartPotential p a) z := by
  intro X p
  let site (s : ℝ) : StationCellAxis := (p.1.2,s/b)
  have hRegular (s : ℝ) (hs : s ∈ Icc I.A I.B) : C.Regular (site s) :=
    h.conformal_regular hT hI hθ s hs
  have hContinuous : ContinuousOn X (Icc I.A I.B) := by
    intro s hs
    have hSite : AnalyticAt ℝ site s := analyticAt_const.prod analyticAt_id.div_const
    exact ((hRegular s hs).radius.fun_comp hSite).continuousAt.continuousWithinAt
  have hEndpoints : I.A ≤ I.B := by
    change I.center - I.width ≤ I.center + I.width
    linarith only [I.inside.1]
  let toFace (z : ℝ × ℝ) : StationCellAxis × ℝ := ((p.1.2,z.2), z.1-z.2)
  let W (e : Bool) (z : ℝ × ℝ) := C.part e (toFace z)
  refine ⟨{z | AnalyticAt ℝ (W false) z} ∩ {z | AnalyticAt ℝ (W true) z},
    (isOpen_analyticAt ℝ (W false)).inter (isOpen_analyticAt ℝ (W true)), ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hEndpoints hContinuous hx
    have hFace : AnalyticAt ℝ toFace (b,X s) :=
      (analyticAt_const.prod analyticAt_snd).prod (analyticAt_fst.sub analyticAt_snd)
    have hParts (e : Bool) : AnalyticAt ℝ (W e) (b,X s) := by
      have hPart : AnalyticAt ℝ (C.part e) (toFace (b,X s)) := (hRegular s hs).part e
      exact hPart.fun_comp hFace
    exact ⟨hParts false, hParts true⟩
  · intro z hz a
    have hFalse : AnalyticAt ℝ (W false) z := hz.1
    have hTrue : AnalyticAt ℝ (W true) z := hz.2
    exact (hFalse.add (analyticAt_const.mul hTrue)).contDiffAt

end QG.Scalar.Measurements.Stations
