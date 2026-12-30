import QG.Scalar.Measurements.Stations.Cells.StationCellMatrix

/-! The rescaled coefficients on an analytic conformal annulus. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 700000

/-- Shape, isotropic radius and signed amplitude, followed by
a radial argument. -/
abbrev StationCellAxis := (ℝ × ℝ × ℝ) × ℝ

/-- The radial argument of X is the affine distance divided by b.
For the metric factor, area radius and mass it is conformal radius,
followed by conformal time. -/
structure StationCellCore where
  X : StationCellAxis → ℝ
  factor : StationCellAxis × ℝ → ℝ
  area : StationCellAxis × ℝ → ℝ
  mass : StationCellAxis × ℝ → ℝ

/-- On the actual grid the affine argument is (centre + width * ξ) / b. -/
def stationCellSite (p : StationCellPoint) (ξ : ℝ) : StationCellAxis :=
  (p.1.2, p.1.1 + p.2 * ξ)

namespace StationCellCore

variable (C : StationCellCore)

def face (z : StationCellAxis) : StationCellAxis × ℝ :=
  ((z.1,C.X z),z.1.2.1 - C.X z)

def jacobian (z : StationCellAxis) : ℝ :=
  deriv (fun y => C.X (z.1,y)) z.2

/-- The two coefficients of the odd potential, in physical conformal coordinates. -/
def part (s : Bool) (z : StationCellAxis × ℝ) : ℝ :=
  if s then C.factor z / C.area z ^ 2 else -6 * C.factor z * C.mass z / C.area z ^ 3

def timePart (i : ℕ) (s : Bool) (z : StationCellAxis × ℝ) : ℝ :=
  iteratedDeriv i (fun t => C.part s (z.1,t)) z.2

/-- Time derivatives at the upper face, before any differentiation along the face. -/
def potential (p : StationCellPoint) (a : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv i (fun t => C.part false ((p.1.2,x),t) + a * C.part true ((p.1.2,x),t))
    (p.1.2.2.1 - x)

def coordinate (p : StationCellPoint) (ξ : ℝ) : ℝ := C.X (stationCellSite p ξ)

def wave (p : StationCellPoint) : StationCellWave where
  width := p.2
  jac ξ := C.jacobian (stationCellSite p ξ)
  rate ξ := (C.jacobian (stationCellSite p ξ))⁻¹
  potential i s ξ := C.timePart i s (C.face (stationCellSite p ξ))

/-- Local input from the analytic development. Only germs at face
points are used in forming the moments. -/
structure Regular (z : StationCellAxis) : Prop where
  radius : AnalyticAt ℝ C.X z
  positive : 0 < C.jacobian z
  factor : AnalyticAt ℝ C.factor (C.face z)
  area : AnalyticAt ℝ C.area (C.face z)
  nonzero : C.area (C.face z) ≠ 0
  mass : AnalyticAt ℝ C.mass (C.face z)

def Analytic (U : Set StationCellPoint) : Prop :=
  ∀ p ∈ U, ∀ ξ ∈ StationCellInterval, C.Regular (stationCellSite p ξ)

variable {C} {z : StationCellAxis} {U : Set StationCellPoint}

theorem Regular.part (h : C.Regular z) (s : Bool) :
    AnalyticAt ℝ (C.part s) (C.face z) := by
  cases s
  · exact ((analyticAt_const.mul h.factor).mul h.mass).div (h.area.pow _)
      (pow_ne_zero _ h.nonzero)
  · exact h.factor.div (h.area.pow _) (pow_ne_zero _ h.nonzero)

theorem Regular.timePart (h : C.Regular z) (i : ℕ) (s : Bool) :
    AnalyticAt ℝ (C.timePart i s) (C.face z) :=
  stationCellSpatial (h.part s) i

theorem Regular.face (h : C.Regular z) : AnalyticAt ℝ C.face z := by
  have hb : AnalyticAt ℝ (fun u : StationCellAxis => u.1.2.1) z :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  exact (analyticAt_fst.prod h.radius).prod (hb.sub h.radius)

theorem Regular.jacobian (h : C.Regular z) : AnalyticAt ℝ C.jacobian z := by
  have hD := stationCellSpatial h.radius 1
  simp only [iteratedDeriv_one] at hD
  exact hD

private theorem site_analytic (p : StationCellPoint × ℝ) :
    AnalyticAt ℝ (fun q : StationCellPoint × ℝ => stationCellSite q.1 q.2) p := by
  have hu : AnalyticAt ℝ (fun q : StationCellPoint × ℝ => q.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun q : StationCellPoint × ℝ => q.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  exact (analyticAt_snd.comp hu).prod ((analyticAt_fst.comp hu).add (ht.mul analyticAt_snd))

/-- The width factors and both parts of every load meet the analytic
input to the matrix construction, through zero width. -/
theorem Analytic.wave (h : C.Analytic U) (d : ℕ) : StationCellWave.Analytic C.wave U d := by
  refine ⟨fun _ _ => analyticAt_snd,?_,?_,?_⟩
  · intro q hq
    exact (h _ hq.1 _ hq.2).jacobian.fun_comp_of_eq (site_analytic q) rfl
  · intro q hq
    have hr := h _ hq.1 _ hq.2
    exact (hr.jacobian.inv hr.positive.ne').fun_comp_of_eq (site_analytic q) rfl
  · intro i _ s q hq
    have hr := h _ hq.1 _ hq.2
    exact (hr.timePart i s).fun_comp_of_eq (hr.face.fun_comp_of_eq (site_analytic q) rfl) rfl

/-- The physical map always uses the same affine parametrization. -/
theorem Analytic.coordinate (h : C.Analytic U) {p : StationCellPoint} (hp : p ∈ U)
    (ξ : ℝ) (hξ : ξ ∈ StationCellInterval) :
    ContDiffAt ℝ ∞ (C.coordinate p) ξ ∧
      HasDerivAt (C.coordinate p) (p.2 * (C.wave p).jac ξ) ξ := by
  have hX := (h p hp ξ hξ).radius
  have hLine : AnalyticAt ℝ (fun y => C.X (p.1.2,y)) (p.1.1 + p.2 * ξ) :=
    hX.fun_comp (f := fun y : ℝ => (p.1.2,y)) (analyticAt_const.prod analyticAt_id)
  have hAff : AnalyticAt ℝ (fun x => p.1.1 + p.2 * x) ξ :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine ⟨(hLine.fun_comp_of_eq hAff rfl).contDiffAt,?_⟩
  have hD : HasDerivAt (fun x => p.1.1 + p.2 * x) p.2 ξ := by
    simpa using ((hasDerivAt_id' ξ).const_mul p.2).const_add p.1.1
  rw [mul_comm]
  exact hLine.differentiableAt.hasDerivAt.comp ξ hD

end StationCellCore

end QG.Scalar.Measurements.Stations
