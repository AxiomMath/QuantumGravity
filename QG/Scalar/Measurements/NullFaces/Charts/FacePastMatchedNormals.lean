import QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedCuts
import QG.Scalar.Fields.Reconstruction.CausalNormal
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-! Reflection of the normalized transverse first jet on the matched
positive-radius cuts of the original diamond. -/

noncomputable section
open Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory
open PilotGrazingNewtonMargin
open private seed_metric_reflection from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private metricPair_add_left metricPair_add_right from QG.Scalar.Fields.Reconstruction.CausalNormal
open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private def matchedRadialLinear (n : Space3) : QuotientPoint →L[ℝ] Four :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n)

private theorem matchedPolar_radial {q : QuotientPoint → QuotientPoint} {a : QuotientPoint}
    (hq : DifferentiableAt ℝ q a) (n : Space3) (v : QuotientPoint) :
    polarFrame q a n v 0 = matchedRadialLinear n (fderiv ℝ q a v) := by
  have h := (matchedRadialLinear n).hasFDerivAt.comp a hq.hasFDerivAt
  change HasFDerivAt (fun b => radialMap q b n) _ a at h
  simp only [polarFrame, h.fderiv, ContinuousLinearMap.comp_apply, inner_zero_right,
    zero_smul, sub_zero, smul_zero, Prod.mk_zero_zero, add_zero]

private theorem matchedRadialTangent {q : QuotientPoint → QuotientPoint} {r : ℝ}
    (hq : DifferentiableAt ℝ q (0,r)) (n : Space3) :
    HasDerivAt (fun s => radialMap q (0,s) n) (polarFrame q (0,r) n (0,1) 0) r := by
  rw [matchedPolar_radial hq]
  have h := (matchedRadialLinear n).hasFDerivAt.comp (0,r) hq.hasFDerivAt
  change HasFDerivAt (fun b => radialMap q b n) _ (0,r) at h
  exact h.comp_hasDerivAt r ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r))

private theorem matchedMetric_reflection {χ : Test} {p : Param} (hz : Seed c χ p z)
    (y : Four) (hy : y.1 ∈ D.slab) (hflip : -y.1 ∈ D.slab) (v w : Four) :
    metricPair (D.g (reflectADML y)) (reflectADML v) (reflectADML w) =
      metricPair (D.g y) v w := by
  let g := D.g y
  let h := D.g (reflectADML y)
  have hg : g.IsSymm := original_symm y hy
  have hh : h.IsSymm := original_symm (reflectADML y) hflip
  have hSq (u : Four) : metricPair h (reflectADML u) (reflectADML u) = metricPair g u u := by
    have ht := seed_metric_reflection (D := D) hz y hy u
    have hNeg (m : Tensor) (q : Four) : metricPair m (-q) (-q) = metricPair m q q := by
      simp only [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply, map_neg,
        mul_neg, neg_mul, neg_neg]
    exact (hNeg h _).symm.trans ht
  have hSum := hSq (v+w)
  rw [map_add] at hSum
  simp only [metricPair_add_left, metricPair_add_right] at hSum
  rw [metricPair_comm_of_symmetric hh (reflectADML w) (reflectADML v),
    metricPair_comm_of_symmetric hg w v] at hSum
  linarith only [hSum,hSq v,hSq w]

private theorem matchedPast_radial_surj (G : FaceCanonicalPastArealChart D)
    {r : ℝ} (hr : r ∈ Ioc 0 G.rim) {n : Space3} (hn : ‖n‖ = 1) :
    Function.Surjective (fderiv ℝ G.q (0,r)) := by
  let X := polarFrame G.q (0,r) n
  let g := D.g (radialMap G.q (0,r) n)
  have hPull (v w : QuotientPoint) :
      metricPair g (X v 0) (X w 0) =
        -G.k r * (G.V r/r*v.1*w.1 - v.1*w.2 - v.2*w.1) := by
    simpa using G.pullback r hr n hn v w 0 0
  have hk := G.k_nonzero r (G.radial_subset ⟨hr.1.le,hr.2⟩)
  have hq := (G.q_smooth r hr).differentiableAt (by decide)
  apply (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ G.q (0,r)).toLinearMap)).mp
  intro v w he
  have hvw : X v 0 = X w 0 := by
    simp only [X, matchedPolar_radial hq]
    exact congrArg (matchedRadialLinear n) he
  have hRow (u : QuotientPoint) : metricPair g (X v 0) (X u 0) = metricPair g (X w 0) (X u 0) :=
    congrArg (fun W => metricPair g W (X u 0)) hvw
  have h₁ := hRow (0,1)
  have h₂ := hRow (1,0)
  rw [hPull,hPull] at h₁ h₂
  have hf : v.1 = w.1 := by
    apply mul_left_cancel₀ hk
    dsimp only at h₁
    linear_combination h₁
  rw [hf] at h₂
  have hs : v.2 = w.2 := by
    apply mul_left_cancel₀ hk
    dsimp only at h₂
    linear_combination h₂
  exact Prod.ext hf hs

private theorem matched_radialTangents (G : FaceCanonicalPastArealChart D)
    (hRim : G.rim = D.rim)
    (hmatch : ∀ s ∈ Icc 0 D.rim, G.q (0,s) = (-(D.q (0,s)).1,(D.q (0,s)).2))
    {r : ℝ} (hr : r ∈ Ioc 0 D.rim) (n : Space3) :
    polarFrame G.q (0,r) n (0,1) 0 = reflectADML (polarFrame D.q (0,r) n (0,1) 0) := by
  have hrG : r ∈ Ioc 0 G.rim := hRim ▸ hr
  have hqG := (G.q_smooth r hrG).differentiableAt (by decide)
  have hqD := ((D.chart.2.2.1 1).1.contDiffAt
    (D.chart.1.mem_nhds (D.chart.2.1 hr))).differentiableAt (by decide)
  have hG := matchedRadialTangent hqG n
  have hD := reflectADML.hasFDerivAt.comp_hasDerivAt r (matchedRadialTangent hqD n)
  have he (s : ℝ) (hs : s ∈ Icc 0 D.rim) : radialMap G.q (0,s) n =
      reflectADML (radialMap D.q (0,s) n) := by
    simp only [radialMap,hmatch s hs,reflectADML_apply]
  have hd := hD.hasDerivWithinAt.congr he (he r (Ioc_subset_Icc_self hr))
  have hUniq : UniqueDiffWithinAt ℝ (Icc 0 D.rim) r :=
    uniqueDiffOn_Icc D.regular.2.2.2.2.2.1 r (Ioc_subset_Icc_self hr)
  exact (hG.hasDerivWithinAt.derivWithin hUniq).symm.trans (hd.derivWithin hUniq)

private theorem matchedNormal_value (G : FaceCanonicalPastArealChart D)
    (hRim : G.rim = D.rim)
    (hmatch : ∀ s ∈ Icc 0 D.rim, G.q (0,s) = (-(D.q (0,s)).1,(D.q (0,s)).2))
    {χ : Test} {p : Param} (hz : Seed c χ p z)
    {r : ℝ} (hr : r ∈ Ioc 0 D.rim) (ht : (G.q (0,r)).1 ∈ Ioc D.past 0)
    {n : Space3} (hn : ‖n‖ = 1) :
    let U := polarFrame D.q (0,r) n ((D.k (0,r))⁻¹, -(D.V (0,r)/r) / (2 * D.k (0,r))) 0
    let L := polarFrame G.q (0,r) n (-(G.k r)⁻¹, -(G.V r/r) / (2*G.k r)) 0
    L = reflectADML U := by
  let a : QuotientPoint := (0,r)
  let Xu := polarFrame D.q a n
  let Xl := polarFrame G.q a n
  let vu : QuotientPoint := ((D.k a)⁻¹, -(D.V a/r) / (2 * D.k a))
  let vl : QuotientPoint := (-(G.k r)⁻¹, -(G.V r/r) / (2*G.k r))
  let q := radialMap D.q a n
  let q' := radialMap G.q a n
  have hrG : r ∈ Ioc 0 G.rim := hRim ▸ hr
  have hk := G.k_nonzero r (G.radial_subset ⟨hrG.1.le,hrG.2⟩)
  have hd := D.chart.2.1 hr
  have hku : D.k a ≠ 0 := ((D.chart.2.2.2 a hd).1).ne'
  have hqG := (G.q_smooth r hrG).differentiableAt (by decide)
  have hqD := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hd)).differentiableAt (by decide)
  have hQL : q' = reflectADML q := by
    simp only [q,q',radialMap,a, hmatch r (Ioc_subset_Icc_self hr),reflectADML_apply]
  have hDate : q.1 ∈ D.slab := (D.upper.oriented a hd).1
  have hDate' : -q.1 ∈ D.slab := by
    change (reflectADML q).1 ∈ D.slab
    rw [← hQL]
    exact D.regular.2.1 ⟨ht.1.le,ht.2.trans D.regular.2.2.2.1.le⟩
  have hTan : Xl (0,1) 0 = reflectADML (Xu (0,1) 0) :=
    matched_radialTangents G hRim hmatch hr n
  have hUpper (v w : QuotientPoint) :
      metricPair (D.g q) (Xu v 0) (Xu w 0) =
        -D.k a * (D.V a/r*v.1*w.1 + v.1*w.2 + v.2*w.1) := by
    simpa [QG.Canonical.Null.Diamond.g, q, Xu, a] using
      ((D.chart.2.2.2 a hd).2.2.2.2 n hn).2 v w 0 0
  have hUN : metricPair (D.g q) (Xu vu 0) (Xu (0,1) 0) = -1 := by
    rw [hUpper]
    simp [vu,hku]
  have hU0 : metricPair (D.g q) (Xu vu 0) (Xu vu 0) = 0 := by
    rw [hUpper]
    dsimp only [vu]
    field_simp [hku]
    ring
  have hLN : metricPair (D.g q') (Xl vl 0) (Xl (0,1) 0) = -1 ∧
      metricPair (D.g q') (Xl vl 0) (Xl vl 0) = 0 :=
    (faceCanonicalPastNormalChart_normal_deriv G hrG hn).2
  let v := fderiv ℝ D.q a vu
  obtain ⟨w,hw⟩ := matchedPast_radial_surj G hrG hn (-v.1,v.2)
  have hW : Xl w 0 = reflectADML (Xu vu 0) := by
    change fderiv ℝ G.q a w = (-v.1,v.2) at hw
    change polarFrame G.q (0,r) n w 0 = reflectADML (polarFrame D.q (0,r) n vu 0)
    rw [matchedPolar_radial hqG, matchedPolar_radial hqD, hw]
    rfl
  have hWN : metricPair (D.g q') (Xl w 0) (Xl (0,1) 0) = -1 := by
    rw [hQL,hW,hTan,matchedMetric_reflection hz q hDate hDate']
    exact hUN
  have hW0 : metricPair (D.g q') (Xl w 0) (Xl w 0) = 0 := by
    rw [hQL,hW,matchedMetric_reflection hz q hDate hDate']
    exact hU0
  have hPull (v w : QuotientPoint) :
      metricPair (D.g q') (Xl v 0) (Xl w 0) =
        -G.k r * (G.V r/r*v.1*w.1 - v.1*w.2 - v.2*w.1) := by
    simpa using G.pullback r hrG n hn v w 0 0
  have hA := hWN.trans hLN.1.symm
  rw [hPull,hPull] at hA
  have hFirst : w.1 = vl.1 := by
    apply mul_left_cancel₀ hk
    dsimp only at hA
    linear_combination hA
  have hB := hW0.trans hLN.2.symm
  rw [hPull,hPull,← hFirst] at hB
  have hProd : G.k r * w.1 * (w.2 - vl.2) = 0 := by linear_combination hB / 2
  have hw₁ : w.1 ≠ 0 := by
    rw [hFirst]
    exact neg_ne_zero.mpr (inv_ne_zero hk)
  have hSecond := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (mul_ne_zero hk hw₁))
  have he : w = vl := Prod.ext hFirst hSecond
  change Xl vl 0 = reflectADML (Xu vu 0)
  exact he ▸ hW

/-- The reflected upper transverse vector is the actual normal first
derivative of the matched outgoing chart. -/
theorem facePast_matchedNormalChart_of_seed (D : QG.Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim ∧
      (∀ r ∈ Icc 0 D.rim, G.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2)) ∧
      ∀ r ∈ Ioc 0 D.rim, ∀ n : Space3, ‖n‖ = 1 →
        let U := polarFrame D.q (0,r) n ((D.k (0,r))⁻¹, -(D.V (0,r)/r) / (2 * D.k (0,r))) 0
        polarFrame G.q (0,r) n (0,1) 0 = reflectADML (polarFrame D.q (0,r) n (0,1) 0) ∧
        HasDerivAt (fun s : ℝ => faceArealCartesianADM G.q
          (faceCanonicalPastNormalChart G (s,r • n))) (reflectADML U) 0 := by
  obtain ⟨G,hRim,hmatch,hdate⟩ := facePast_matchedArealChart_of_seed D hχ hz
  refine ⟨G,hRim,hmatch,fun r hr n hn => ⟨matched_radialTangents G hRim hmatch hr n,?_⟩⟩
  have h := (faceCanonicalPastNormalChart_normal_deriv G (hRim ▸ hr) hn).1
  exact h.congr_deriv (matchedNormal_value G hRim hmatch hz hr (hdate r hr) hn)

end QG.Scalar.Laboratory
