import QG.ScalarModel.BlackHoles.Exposures

/-! Classical derivatives and outward work integrals for the old material reading,
evaluated on its own branch through the join. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Canonical.LapseDomain

open ScalarModel.BH

/-- The derivatives in the lapse equation and curvature refer to the
same functions that supply the metric. The shift is locally constant
at a zero of the horizon sign so that the zero quotients are smooth. -/
structure Fields (N F B : Radial) (p : Plane) : Prop where
  lapse : DifferentiableAt ℝ N p
  sign : DifferentiableAt ℝ F p
  shift : DifferentiableAt ℝ B p
  metric : ContDiffAt ℝ 2 (baseMetric N F B) p
  zero : F p = 0 → B =ᶠ[𝓝 p] (1 : Radial)

/-- Both integrals use the actual length factor and the measured time
work. The angular flux is the quantity differentiated in the work law. -/
structure Transfer (N F B work angularFlux : Radial) (p : Plane) : Prop where
  lengthIntegral : ∀ y ≥ p.2,
    IntervalIntegrable (fun a => dv B (p.1,a)/(N (p.1,a)*F (p.1,a))) volume p.2 y
  lengthLimit : ∃ L : ℝ, Tendsto (fun y => lengthFactor N F B p.2 y p.1) atTop (𝓝 L)
  weightedWork : IntegrableOn
    (fun y => work (p.1,y)*lengthFactor N F B p.2 y p.1) (Set.Ioi p.2)
  angular : DifferentiableAt ℝ angularFlux p

theorem Transfer.lengthTendsto {N F B work angularFlux : Radial} {p : Plane}
    (H : Transfer N F B work angularFlux p) :
    let L := fun y => lengthFactor N F B p.2 y p.1
    Tendsto L atTop (𝓝 (limUnder atTop L)) :=
  tendsto_nhds_limUnder H.lengthLimit

theorem hasRadialDerivative {Q : Radial} {p : Plane} (h : DifferentiableAt ℝ Q p) :
    HasDerivAt (fun a => Q (p.1,a)) (dr Q p) p.2 := by
  have chart := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  simpa [dr, Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt p.2 chart

theorem hasTimeDerivative {Q : Radial} {p : Plane} (h : DifferentiableAt ℝ Q p) :
    HasDerivAt (fun w => Q (w,p.2)) (dv Q p) p.1 := by
  have chart := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  simpa [dv, Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt p.1 chart

theorem Fields.quotientAtZero {N F B : Radial} {p : Plane} (H : Fields N F B p)
    (hz : F p = 0) : (fun q => (1-B q^2)/F q) =ᶠ[𝓝 p] (0 : Radial) := by
  filter_upwards [H.zero hz] with q hq
  simp [hq]

theorem Fields.timeShiftAtZero {N F B : Radial} {p : Plane} (H : Fields N F B p)
    (hz : F p = 0) : dv B p = 0 := by
  unfold dv
  rw [(H.zero hz).fderiv_eq]
  simp

theorem Fields.metricDet {N F B : Radial} {p : Plane} (H : Fields N F B p) :
    (baseMetric N F B p).det = -(N p)^2 := by
  rw [baseMetric, Matrix.det_fin_two]
  change -(N p)^2*F p*((1-B p^2)/F p) - (N p*B p)*(N p*B p) = -(N p)^2
  by_cases hz : F p = 0
  · have hb : B p = 1 := (H.zero hz).eq_of_nhds
    simp [hz, hb]
    ring
  · field_simp
    ring

end QG.Canonical.LapseDomain
