import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRays
import QG.Scalar.Measurements.Stations.Optics.StationOpticalAssembly

/-! The raw Bondi chart on the full optical square at a positive cut. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- The translated raw chart realizes the chosen cut and recovers the physical
points of the optical square. -/
theorem StationOpticalSlice.wide {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    {d : ℝ} (hd : d ∈ Ioo 0 ε) :
    let Q := fun p : QuotientPoint => (A.K (p.1+p.2)-A.K d,singletonPsi e z (F p)^2*(F p).2)
    ∃ P : SeedDiamondRawInputs e z τ d, P.q = A.raw d ∧
      ∀ p ∈ stationOpticalSquare ε, Q p ∈ P.U ×ˢ P.S ∧ P.q (Q p) = F p := by
  intro Q
  let I := stationOpticalInterval A.δ
  let rim := singletonPsi e z (0,d)^2*d
  have hI : IsOpen I := isOpen_Ioo
  have hZero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr A.large,A.large⟩
  have hd' : d ∈ stationOpticalInterval ε := ⟨(neg_lt_zero.mpr A.width).trans hd.1,hd.2⟩
  have hEquator : (0,d) ∈ stationOpticalSquare ε :=
    ⟨⟨neg_lt_zero.mpr A.width,A.width⟩,hd'⟩
  have hRim : rim ∈ I := by
    simpa only [A.equator d hd'] using (A.inside d hd' (0,d) hEquator).2
  have hArc : Icc 0 rim ⊆ I := fun _ ha =>
    ⟨hZero.1.trans_le ha.1,ha.2.trans_lt hRim.2⟩
  have hRawEquator : A.raw d (0,rim) = (0,d) := by
    simpa only [A.initial hd', sub_self] using A.recover (A.original (0,d) hEquator) d
  obtain ⟨hSmooth,hInj,hAxis,hRays⟩ := stationOpticalRays (θ := A.y) (H := A.H)
    A.inverse hI hI hZero (d := A.K d) (A.target d hd') A.chart A.first A.axis A.pos A.slope
  obtain ⟨P,hq,hU,hS⟩ := stationOpticalAssembly hχ hz hReg hd.1 hI hZero hI
    (convex_Ioo _ _) (q := A.raw d) hSmooth hInj hArc hRawEquator hAxis (by
      intro a ha
      obtain ⟨hSource,_,hRadius,hPositive,hRay⟩ := hRays a ha
      exact ⟨A.date _ hSource,(A.pos _ hSource).2.2,hRadius,hPositive,hRay⟩)
  refine ⟨P,hq,?_⟩
  intro p hp
  refine ⟨?_,?_⟩
  · rw [hU,hS]
    exact A.inside d hd' p hp
  · rw [hq]
    change A.raw d (A.K (p.1+p.2)-A.K d,singletonPsi e z (F p)^2*(F p).2) = F p
    rw [← A.clock p hp]
    exact A.recover (A.image p hp) d

end QG.Scalar.Measurements.Stations
