import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Cells.StationCellCore

/-! The optical wave coefficients agree with the analytic cell potential. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- The face potential agrees with the optical equation on a time germ at each
positive conformal radius of the cut. -/
theorem StationOpticalSlice.matchFace {c : Constants} {X₀ : Realized c} {e : Canonical.Background X₀}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {b : ℝ} (hb : b ∈ Ioo 0 ε) {u v : QuotientPoint → ℝ}
    (hUV : stationOpticalEquation e z ε F u v)
    {Z : StationCellCore} {p : StationCellPoint} {x : ℝ} (hx : x ∈ Ioo 0 b)
    (hZ : ∀ᶠ s in 𝓝 (b-x), let a := ((p.1.2,x),s)
      Z.factor a = stationOpticalFactor e z F (s,x) ∧
      Z.area a = stationOpticalRadius e z F (s,x) ∧
      Z.mass a = stationOpticalMass e z F (s,x)) :
    ∀ᶠ s in 𝓝 (b-x), v (s,x) = Z.part false ((p.1.2,x),s) ∧
      (1+x^2*u (s,x))/x^2 = Z.part true ((p.1.2,x),s) := by
  have hx' : x ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans hx.1,hx.2.trans hb.2⟩
  have hTime : b-x ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans (sub_pos.mpr hx.2),(sub_lt_self b hx.1).trans hb.2⟩
  have hTimeOpen : IsOpen (stationOpticalInterval ε) := isOpen_Ioo
  filter_upwards [hTimeOpen.mem_nhds hTime,hZ] with s hs hSite
  have hSquare : (s,x) ∈ stationOpticalSquare ε := ⟨hs,hx'⟩
  obtain ⟨hFactor,hArea,hMass⟩ := hSite
  obtain ⟨hPsi,hAlpha,_⟩ := A.pos _ (A.image _ hSquare)
  obtain ⟨hPlus,hMinus,_⟩ := A.jets _ hSquare
  have hRadiusPos : 0 < stationOpticalRadius e z F (s,x) :=
    mul_pos (pow_pos hPsi 2) (A.radius _ hSquare hx.1)
  have hFactorPos : 0 < stationOpticalFactor e z F (s,x) :=
    mul_pos (mul_pos (pow_pos hAlpha 2) hPlus) hMinus
  obtain ⟨hU,hV⟩ := hUV (s,x) hSquare hx.1
  refine ⟨?_,?_⟩
  · rw [hV]
    simp only [StationCellCore.part, Bool.false_eq_true, ite_false, hFactor, hArea, hMass,
      stationOpticalMass]
    field_simp [hRadiusPos.ne', hFactorPos.ne']
    ring
  · rw [hU]
    simp only [StationCellCore.part, ite_true, hFactor, hArea]

end QG.Scalar.Measurements.Stations
