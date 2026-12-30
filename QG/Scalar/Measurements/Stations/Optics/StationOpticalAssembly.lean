import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

/-! Assembly of the registered Bondi fields on a supplied signed optical chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.BH.FractionSymbol QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius Topology

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry

/-- The signed optical identities supply the raw diamond data on the original regular slab. -/
theorem stationOpticalAssembly {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)]) (hb : 0 < b)
    {U S : Set ℝ} (hu : IsOpen U) (hu₀ : 0 ∈ U) (hs : IsOpen S) (hc : Convex ℝ S)
    {q : QuotientPoint → QuotientPoint} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    (hj : InjOn q (U ×ˢ S)) :
    let rim := singletonPsi e z (0,b)^2*b
    let T := fun u => (q (u,0)).1
    let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
    Icc 0 rim ⊆ S → q (0,rim) = (0,b) →
    (∀ u ∈ U, q (u,0) = (T u,0) ∧ HasDerivAt T (-(singletonLapse e z (T u,0))⁻¹) u) →
    (∀ a ∈ U ×ˢ S, (q a).1 ∈ Ioo (-τ) τ ∧ 0 < v (q a) ∧
      singletonPsi e z (q a)^2*(q a).2 = a.2 ∧ (0 < a.2 → 0 < (q a).2) ∧
      ∃ m > 0, HasDerivAt (fun r => q (a.1,r)) (-m,v (q a)*m) a.2) →
    ∃ P : SeedDiamondRawInputs e z τ b, P.q = q ∧ P.U = U ∧ P.S = S := by
  intro rim T v hArc hEquator hAxis hRayData
  let J := Ioo (-τ) τ
  let A := J ×ˢ (univ : Set Space3)
  let O := J ×ˢ (univ : Set ℝ)
  let ψ := singletonPsi e z
  let α := singletonLapse e z
  let β := singletonShift e z
  let g := Canonical.waitMetric e [(z,0)] 0
  let f := Canonical.waitScalar e [(z,0)] 0
  let fAxis (a : QuotientPoint) := f (a.1,radialPoint a.2)
  obtain ⟨hψ,hα,hβ,hFAxis,hG,hF,hPos,hSpher,hCentre,hField⟩ :=
    seedRaw_regularFields (e := e) hχ hz hReg
  have hRimNonneg : 0 ≤ rim := mul_nonneg (sq_nonneg (ψ (0,b))) hb.le
  have hZero : 0 ∈ S := hArc ⟨le_rfl,hRimNonneg⟩
  have hRimMem : rim ∈ S := hArc ⟨hRimNonneg,le_rfl⟩
  have hDates (a : QuotientPoint) (ha : a ∈ U ×ˢ S) : (q a).1 ∈ J := (hRayData a ha).1
  have hEquatorDate : (0 : ℝ) ∈ J := by
    simpa only [hEquator] using hDates (0,rim) ⟨hu₀,hRimMem⟩
  have hRim : 0 < rim := mul_pos (pow_pos (hPos (0,b) ⟨hEquatorDate,mem_univ _⟩).1 2) hb
  have hAnti : StrictAntiOn (fun r : ℝ => (q (0,r)).1) S := by
    apply strictAntiOn_of_deriv_neg hc
    · exact hq.fst.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr => ⟨hu₀,hr⟩)
    · intro r hr
      obtain ⟨m,hm,hRay⟩ := (hRayData (0,r) ⟨hu₀,interior_subset hr⟩).2.2.2.2
      have hDate : HasDerivAt (fun s => (q (0,s)).1) (-m) r := by
        simpa using hRay.hasFDerivAt.fst.hasDerivAt
      rw [hDate.deriv]
      exact neg_lt_zero.mpr hm
  have hTipMem : T 0 ∈ Ioo 0 τ := by
    refine ⟨?_,(hDates (0,0) ⟨hu₀,hZero⟩).2⟩
    simpa only [hEquator] using hAnti hZero hRimMem hRim
  have hA : IsOpen A := isOpen_Ioo.prod isOpen_univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hG₂ : ContDiffOn ℝ 2 g A :=
    contDiffOn_metric_of_entries hA (fun i j => (hG i j).of_le (by simp))
  obtain ⟨F⟩ := seedUpper_bondiFields (c := c) (g := g) (f := f)
    hu hs hc hZero hq hO (fun a ha => ⟨hDates a ha,mem_univ _⟩)
    (ψ := ψ) (α := α) (β := β) (fAxis := fAxis) hψ hα hβ hFAxis
    (fun a ha => (hPos a ha).1) (fun a ha => (hPos a ha).2)
    (fun a ha => (hRayData a ha).2.2.1) (fun a ha => (hRayData a ha).2.2.2.1)
    (fun a ha => (hRayData a ha).2.1) (fun a ha => (hRayData a ha).2.2.2.2)
    (fun u hu' => (hAxis u hu').1) (fun u hu' => (hAxis u hu').2)
    (fun t ht => hCentre t ht.1) hA hG₂ (fun a ha => (hField a ha).1)
    (fun a ha => (hF.contDiffAt (hA.mem_nhds ha)).differentiableAt (by simp))
    (fun a ha => (hField a ha).2)
    (fun a ha hr n hn => ⟨⟨ha.1,mem_univ _⟩,hSpher a ha hr n hn⟩)
  refine ⟨{
    future := T 0
    rim := rim
    U := U
    S := S
    q := q
    future_mem := hTipMem
    radius_pos := hb
    rim_pos := hRim
    areal_rim := rfl
    regular := hReg
    centre := ?_
    open_u := hu
    zero_u := hu₀
    open_s := hs
    convex_s := hc
    arc := hArc
    smooth := hq
    injective := hj
    date := hDates
    tip := (hAxis 0 hu₀).1
    equator := hEquator
    ray := fun a ha => ⟨(hRayData a ha).2.1,(hRayData a ha).2.2.2.2⟩
    fields := F },rfl,rfl,rfl⟩
  intro t ht
  rw [(hCentre t ht).2]
  exact neg_lt_zero.mpr (sq_pos_of_pos (hPos (t,0) ⟨ht,mem_univ _⟩).2)

end QG.Scalar.Measurements.Stations
