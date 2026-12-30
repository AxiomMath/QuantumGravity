import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts

/-! The two ordered Komar corrections on the original Cartesian ADM graph. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.ProperChange (RegularOn)
open QG.Scalar.Integration (SmoothSpatialCurrentDirection)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private faceCut_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut
open private current_germ from QG.Scalar.Integration.Charts.CurrentCovariance
open private lagrangeCurrent_sub_right from QG.Scalar.Integration.Charts.CompensatedSpatialCurrent

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A Lie move in the second argument gives the Cartesian graph charge difference for
that same move. Both charges use the increasing physical ADM radius. -/
theorem seedLagrangeCurrent_lie_graph_endpoints {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : RegularOn (g,φ) S) (hu : SmoothSpatialCurrentDirection u S)
    (hX : ContDiffOn ℝ ∞ X S) {V : Set ℝ} (hV : IsOpen V) {T : ℝ → ℝ}
    (hT : ContDiffOn ℝ 2 T V) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hI : Icc δ R ⊆ V)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (T ‖x‖,x) ∈ S)
    (hsol : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ, fieldEq c g φ (T ‖x‖,x) = 0)
    (hlin : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ u).1 (T ‖x‖,x) = 0) :
    let f : Function3 := fun x => T ‖x‖
    let K := faceKomarCutDensity c g φ u X
    (∫ x in ball (0 : Space3) R \ ball 0 δ,
      seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0,0) X)) x) =
        seedKomarGraphCharge f K R - seedKomarGraphCharge f K δ := by
  intro f K
  have hgm (i j : Index) := contDiffOn_infty.mpr (hg.metric i j)
  have hφ := contDiffOn_infty.mpr hg.scalar
  have hgs (p : Four) (hp : p ∈ S) := (hg.signature p hp).1
  have hd (p : Four) (hp : p ∈ S) := (hg.signature p hp).2.2
  have hK := faceCut_smooth (c := c) hS hgm hu.1 hφ hu.2.1 hX hd
  have hSkew (a b : Index) (p : Four) : K a b p = -K b a p :=
    faceKomarCutDensity_skew c g φ u X b a p
  have hPoint (x : Space3) (hx : x ∈ ball (0 : Space3) R \ ball 0 δ) :=
    faceLagrangeCurrent_lie_komar hS hgm hu.1 hgs hu.2.2 hφ hu.2.1 hX hd
      (hband x ⟨ball_subset_closedBall hx.1,hx.2⟩) (hsol x hx) (hlin x hx)
  have hDensity (x : Space3) (hx : x ∈ ball (0 : Space3) R \ ball 0 δ) :
      seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0,0) X)) x =
        seedKomarGraphDensity f (fun a p => ∑ b, d4 (K a b) b p) x := by
    simp only [seedKomarGraphDensity, show (f x,x) = (T ‖x‖,x) from rfl, hPoint x hx, K]
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hDensity]
  exact seedKomarGraph_integral hS hV hT hK hSkew hδ hδR hI hband

private theorem seedKomarGraphCurrent_integrable {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {S : Set Four} (hS : IsOpen S) (hg : RegularOn (g,φ) S)
    (hu : SmoothSpatialCurrentDirection u S) (hv : SmoothSpatialCurrentDirection v S)
    {V : Set ℝ} (hV : IsOpen V) {T : ℝ → ℝ} (hT : ContDiffOn ℝ 2 T V)
    {δ R : ℝ} (hδ : 0 < δ) (hI : Icc δ R ⊆ V)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (T ‖x‖,x) ∈ S) :
    IntegrableOn (seedKomarGraphDensity (fun x => T ‖x‖) (einsteinScalarLagrangeCurrent c g φ u v))
      (ball (0 : Space3) R \ ball 0 δ) := by
  let F : Function3 := fun x => T ‖x‖
  let O := {x : Space3 | x ≠ 0} ∩ (fun x : Space3 => ‖x‖) ⁻¹' V
  let K := closedBall (0 : Space3) R \ ball 0 δ
  have hO : IsOpen O := isOpen_ne.inter (hV.preimage continuous_norm)
  have hF : ContDiffOn ℝ 2 F O := fun x hx =>
    ((hT.contDiffAt (hV.mem_nhds hx.2)).comp x (contDiffAt_norm ℝ hx.1)).contDiffWithinAt
  have hK : K ⊆ O := by
    intro x hx
    refine ⟨fun h => hx.2 (h.symm ▸ mem_ball_self hδ), hI ⟨?_,mem_closedBall_zero_iff.mp hx.1⟩⟩
    exact le_of_not_gt fun h => hx.2 (by simpa only [mem_ball, dist_zero_right] using h)
  have hCont (i : Index) : ContinuousOn (fun x => einsteinScalarLagrangeCurrent c g φ u v i (F x,x)) K :=
    ((einsteinScalarLagrangeCurrent_smooth hS (fun i j => contDiffOn_infty.mpr (hg.metric i j))
      (fun p hp => (hg.signature p hp).2.2) (contDiffOn_infty.mpr hg.scalar)
      hu.1 hu.2.1 hv.1 hv.2.1 i).continuousOn.comp
        ((hF.continuousOn.mono hK).prodMk continuous_id.continuousOn) hband)
  have hPartial (i : Axis) : ContinuousOn (partialD F i) K :=
    (((hF.fderiv_of_isOpen hO (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      (g := fun _ => axis i) contDiffOn_const).continuousOn).mono hK
  have hDensity : ContinuousOn (seedKomarGraphDensity F (einsteinScalarLagrangeCurrent c g φ u v)) K :=
    (hCont 0).sub (continuousOn_finsetSum _ fun i _ => (hPartial i).mul (hCont i.succ))
  exact (hDensity.integrableOn_compact ((isCompact_closedBall (0 : Space3) R).diff isOpen_ball)).mono_set
    fun _ hx => ⟨ball_subset_closedBall hx.1,hx.2⟩

/-- Move the second argument first, then the first argument. The two Komar terms
are evaluated against the unchanged first and already moved second arguments, respectively.
The common factor is one for ADM graph flux, or the chosen transverse orientation sign. -/
theorem seedLagrangeCurrent_twoGauges_graph_endpoints {c : Constants} {g : Metric4} {φ : Function4}
    {u v u' v' : Source} {Xc Xs : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : RegularOn (g,φ) S)
    (hu : SmoothSpatialCurrentDirection u S) (hv : SmoothSpatialCurrentDirection v S)
    (hu' : SmoothSpatialCurrentDirection u' S) (hv' : SmoothSpatialCurrentDirection v' S)
    (hXc : ContDiffOn ℝ ∞ Xc S) (hXs : ContDiffOn ℝ ∞ Xs S)
    (hc : EqOn (v' - v).1 (movePoints g φ (0,0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0,0) Xc).2 S)
    (hs : EqOn (u' - u).1 (movePoints g φ (0,0) Xs).1 S ∧
      EqOn (u' - u).2 (movePoints g φ (0,0) Xs).2 S)
    {V : Set ℝ} (hV : IsOpen V) {T : ℝ → ℝ} (hT : ContDiffOn ℝ 2 T V)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hI : Icc δ R ⊆ V)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (T ‖x‖,x) ∈ S)
    (hsol : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ, fieldEq c g φ (T ‖x‖,x) = 0)
    (hlinU : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ u).1 (T ‖x‖,x) = 0)
    (hlinV' : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ v').1 (T ‖x‖,x) = 0)
    (ε : ℝ) :
    let f : Function3 := fun x => T ‖x‖
    let ann := ball (0 : Space3) R \ ball 0 δ
    let flux (a b : Source) := ε * (∫ x in ann,
      seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ a b) x)
    let charge (a : Source) (X : Four → Four) :=
      let K := faceKomarCutDensity c g φ a X
      ε * seedKomarGraphCharge f K R - ε * seedKomarGraphCharge f K δ
    flux u' v' = flux u v + charge u Xc - charge v' Xs := by
  intro f ann flux charge
  have hEq {a b d : Source} (he : EqOn b.1 d.1 S ∧ EqOn b.2 d.2 S) :
      flux a b = flux a d := by
    dsimp only [flux]
    congr 1
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    have hn : ∀ᶠ p in 𝓝 (f x,x), p ∈ S := hS.mem_nhds (hband x ⟨ball_subset_closedBall hx.1,hx.2⟩)
    have h1 : b.1 =ᶠ[𝓝 (f x,x)] d.1 := hn.mono he.1
    have h2 : b.2 =ᶠ[𝓝 (f x,x)] d.2 := hn.mono he.2
    have hgerm := current_germ (c := c) (g := g) (φ := φ) (U := a) (U' := a)
      (V := b) (V' := d) EventuallyEq.rfl EventuallyEq.rfl
      ⟨EventuallyEq.rfl,EventuallyEq.rfl⟩ ⟨h1,h2⟩
    simp only [seedKomarGraphDensity, congrFun hgerm]
  have hC : flux u (v' - v) = charge u Xc := by
    rw [hEq hc]
    dsimp only [flux, charge]
    rw [seedLagrangeCurrent_lie_graph_endpoints hS hg hu hXc hV hT hδ hδR hI hband hsol hlinU, mul_sub]
  have hS' : flux v' (u' - u) = charge v' Xs := by
    rw [hEq hs]
    dsimp only [flux, charge]
    rw [seedLagrangeCurrent_lie_graph_endpoints hS hg hv' hXs hV hT hδ hδR hI hband hsol hlinV', mul_sub]
  have hAdd {a b d : Source} (ha : SmoothSpatialCurrentDirection a S)
      (hb : SmoothSpatialCurrentDirection b S) (hd : SmoothSpatialCurrentDirection d S) :
      flux a (b - d) = flux a b - flux a d := by
    dsimp only [flux]
    have hP (x : Space3) (hx : x ∈ ann) (i : Index) :=
      lagrangeCurrent_sub_right (Z := (g,φ)) hS (hband x ⟨ball_subset_closedBall hx.1,hx.2⟩) hg ha hb hd c i
    have hDensity (x : Space3) (hx : x ∈ ann) :
        seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ a (b-d)) x =
          seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ a b) x -
            seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ a d) x := by
      simp only [seedKomarGraphDensity, show (f x,x) = (T ‖x‖,x) from rfl,
        hP x hx, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hDensity, integral_sub (seedKomarGraphCurrent_integrable hS hg ha hb hV hT hδ hI hband)
        (seedKomarGraphCurrent_integrable hS hg ha hd hV hT hδ hI hband), mul_sub]
  have hSwap (a b : Source) : flux a b = -flux b a := by
    have h (i : Index) (p : Four) : einsteinScalarLagrangeCurrent c g φ a b i p =
        -einsteinScalarLagrangeCurrent c g φ b a i p := by
      unfold einsteinScalarLagrangeCurrent
      ring
    have hPoint (x : Space3) : seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ a b) x =
        -seedKomarGraphDensity f (einsteinScalarLagrangeCurrent c g φ b a) x := by
      simp only [seedKomarGraphDensity, h, mul_neg, Finset.sum_neg_distrib]
      ring
    simp only [flux, hPoint, integral_neg, mul_neg]
  rw [hAdd hu hv' hv] at hC
  rw [hAdd hv' hu' hu, hSwap v' u', hSwap v' u] at hS'
  linarith only [hC,hS']

end QG.Scalar.Laboratory
