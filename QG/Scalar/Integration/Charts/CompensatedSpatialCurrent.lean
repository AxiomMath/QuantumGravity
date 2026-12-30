import QG.Scalar.Integration.Charts.CanonicalLagrangeCornerGaugeJets
import QG.Scalar.Integration.Charts.CanonicalLagrangePlane

/-! The compensated spatial current descends to the physical first jets. -/

noncomputable section

open Filter Matrix Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open private deriv_adm_ray admCorner affineTimeShiftCross_eq_admCorner
  from QG.Scalar.Integration.Charts.CanonicalLagrangeCornerEnd
open private timeCovector from QG.Scalar.Integration.Charts.CanonicalLagrangeCornerGaugeJets

private abbrev FirstJet := Tensor × (Index → Tensor) × ℝ × Form4

private def firstJet (g : Metric4) (φ : Function4) (p : Four) : FirstJet :=
  (g p, fun k => matrixD g k p, φ p, fun k => d4 φ k p)

private def jetNum (D : Index → Tensor) (b i j : Index) : ℝ :=
  D i b j + D j b i - D b i j

private def jetVariation (X V : FirstJet) (a i j : Index) : ℝ :=
  (∑ b, ((-raise X.1 V.1) a b * jetNum X.2.1 b i j +
    X.1⁻¹ a b * jetNum V.2.1 b i j)) / 2

private def jetBoundary (c : Constants) (X V : FirstJet) (a : Index) : ℝ :=
  massElement X.1 * (c.gamma⁻¹ *
    ((∑ i, ∑ j, X.1⁻¹ i j * jetVariation X V a j i) -
      ∑ i, ∑ j, X.1⁻¹ i a * jetVariation X V j j i) -
    V.2.2.1 * ∑ j, X.1⁻¹ a j * X.2.2.2 j)

private theorem firstJet_affine {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => m q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (s : ℝ) :
    firstJet (affineMetric g m s) (affineScalar φ ψ s) p =
      firstJet g φ p + s • firstJet m ψ p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext k
      ext i j
      exact d4_affine (hg i j) (hm i j) s k
    · apply Prod.ext
      · rfl
      · funext k
        exact d4_affine hφ hψ s k

private theorem jetBoundary_differentiable (c : Constants) (X V : FirstJet)
    (hX : X.1.det < 0) (a : Index) :
    DifferentiableAt ℝ (fun Y : FirstJet => jetBoundary c Y V a) X := by
  let E (i j : Index) : Tensor →L[ℝ] ℝ :=
    (⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hS : DifferentiableAt ℝ (fun Y : FirstJet => Y.2) X := differentiable_snd X
  have hD (k i j : Index) : DifferentiableAt ℝ (fun Y : FirstJet => Y.2.1 k i j) X := by
    have hd : DifferentiableAt ℝ (fun Y : FirstJet => Y.2.1 k) X := differentiableAt_pi.mp hS.fst k
    exact (E i j).differentiableAt.comp X hd
  have hφ (j : Index) : DifferentiableAt ℝ (fun Y : FirstJet => Y.2.2.2 j) X := by
    exact differentiableAt_pi.mp hS.snd.snd j
  obtain ⟨G,hG⟩ := (Matrix.isUnit_iff_isUnit_det X.1).mpr
    (isUnit_iff_ne_zero.mpr hX.ne)
  have hInv := (hasFDerivAt_ringInverse (𝕜 := ℝ) G).differentiableAt
  rw [hG] at hInv
  have hInv (i j : Index) : DifferentiableAt ℝ (fun Y : FirstJet => Y.1⁻¹ i j) X := by
    rw [show (fun Y : FirstJet => Y.1⁻¹ i j) =
      (fun Y => E i j (Ring.inverse Y.1)) from funext fun Y => by rw [Matrix.nonsing_inv_eq_ringInverse]; rfl]
    have hd : DifferentiableAt ℝ (fun Y : FirstJet => Ring.inverse Y.1) X :=
      hInv.comp X (differentiable_fst X)
    exact (E i j).differentiableAt.comp X hd
  have hMass : DifferentiableAt ℝ (fun Y : FirstJet => massElement Y.1) X :=
    (((det_differentiable X.1).neg.sqrt (neg_ne_zero.mpr hX.ne))).comp X (differentiable_fst X)
  have hRaise (i j : Index) : DifferentiableAt ℝ (fun Y : FirstJet => (-raise Y.1 V.1) i j) X := by
    simp only [Matrix.neg_apply, raise, Matrix.mul_apply]
    exact (DifferentiableAt.fun_sum fun k _ =>
      ((DifferentiableAt.fun_sum fun l _ => (hInv i l).mul_const (V.1 l k)).mul
        (hInv k j))).neg
  have hΓ (a i j : Index) : DifferentiableAt ℝ (fun Y : FirstJet => jetVariation Y V a i j) X := by
    unfold jetVariation
    have hTerm (b : Index) : DifferentiableAt ℝ (fun Y : FirstJet =>
        (-raise Y.1 V.1) a b * jetNum Y.2.1 b i j +
        Y.1⁻¹ a b * jetNum V.2.1 b i j) X :=
      ((hRaise a b).mul (((hD i b j).add (hD j b i)).sub (hD b i j))).add
        ((hInv a b).mul_const (jetNum V.2.1 b i j))
    have hSum : DifferentiableAt ℝ (fun Y : FirstJet =>
        ∑ b, ((-raise Y.1 V.1) a b * jetNum Y.2.1 b i j +
          Y.1⁻¹ a b * jetNum V.2.1 b i j)) X :=
      DifferentiableAt.fun_sum fun b _ => hTerm b
    simp only [div_eq_mul_inv]
    exact hSum.mul_const ((2 : ℝ)⁻¹)
  unfold jetBoundary
  exact hMass.mul ((((DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (hInv i j).mul (hΓ a j i)).sub (DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.fun_sum fun j _ => (hInv i a).mul (hΓ j j i))).const_mul c.gamma⁻¹).sub
      ((DifferentiableAt.fun_sum fun j _ => (hInv a j).mul (hφ j)).const_mul V.2.2.1))

private theorem jetVariation_sub (X V W : FirstJet) (a i j : Index) :
    jetVariation X (V-W) a i j = jetVariation X V a i j - jetVariation X W a i j := by
  simp only [jetVariation, jetNum, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    raise, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_apply, Matrix.sub_apply]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => x / 2)
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem jetBoundary_sub (c : Constants) (X V W : FirstJet) (a : Index) :
    jetBoundary c X (V-W) a = jetBoundary c X V a - jetBoundary c X W a := by
  simp only [jetBoundary, jetVariation_sub, Prod.fst_sub, Prod.snd_sub, mul_sub,
    Finset.sum_sub_distrib]
  ring

private theorem lagrangeCurrent_eq_jetPair {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four} (c : Constants) (a : Index)
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hu : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hv : ∀ i j, DifferentiableAt ℝ (fun q => v.1 q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ u.2 p)
    (hχ : DifferentiableAt ℝ v.2 p) (hG : (g p).det < 0) :
    let X := firstJet g φ p
    let U := firstJet u.1 u.2 p
    let V := firstJet v.1 v.2 p
    einsteinScalarLagrangeCurrent c g φ u v a p =
      fderiv ℝ (fun Y => jetBoundary c Y V a) X U -
      fderiv ℝ (fun Y => jetBoundary c Y U a) X V := by
  dsimp only
  change deriv (fun s => jetBoundary c (firstJet (affineMetric g u.1 s)
      (affineScalar φ u.2 s) p) (firstJet v.1 v.2 p) a) 0 -
    deriv (fun s => jetBoundary c (firstJet (affineMetric g v.1 s)
      (affineScalar φ v.2 s) p) (firstJet u.1 u.2 p) a) 0 = _
  simp_rw [firstJet_affine hg hu hφ hψ, firstJet_affine hg hv hφ hχ]
  exact congrArg₂ (· - ·) (deriv_adm_ray (jetBoundary_differentiable c _ _ hG a))
    (deriv_adm_ray (jetBoundary_differentiable c _ _ hG a))

open QG.Canonical.ProperChange (RegularOn)

/-- Smooth symmetric perturbation on the common regular spacetime domain. -/
def SmoothSpatialCurrentDirection (v : Source) (O : Set Four) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) O) ∧
    ContDiffOn ℝ ∞ v.2 O ∧ ∀ q ∈ O, (v.1 q).IsSymm

namespace SmoothSpatialCurrentDirection

private theorem sub {v w : Source} {O : Set Four}
    (hv : SmoothSpatialCurrentDirection v O) (hw : SmoothSpatialCurrentDirection w O) :
    SmoothSpatialCurrentDirection (v-w) O :=
  ⟨fun i j => (hv.1 i j).sub (hw.1 i j), hv.2.1.sub hw.2.1,
    fun q hq => (hv.2.2 q hq).sub (hw.2.2 q hq)⟩

private theorem zeroScalar {v : Source} {O : Set Four}
    (hv : SmoothSpatialCurrentDirection v O) :
    SmoothSpatialCurrentDirection (v.1, 0) O :=
  ⟨hv.1, contDiffOn_const, hv.2.2⟩

private theorem atPoint {v : Source} {O : Set Four} {p : Four}
    (hv : SmoothSpatialCurrentDirection v O) (h : O ∈ 𝓝 p) :
    ContDiffAt ℝ 1 v.1 p ∧ DifferentiableAt ℝ v.2 p :=
  ⟨contDiffAt_metric_iff.mpr fun i j => ((hv.1 i j).contDiffAt h).of_le (by simp),
    (hv.2.1.contDiffAt h).differentiableAt (by simp)⟩

end SmoothSpatialCurrentDirection

private theorem firstJet_sub {v w : Source} {p : Four}
    (hv : ContDiffAt ℝ 1 v.1 p) (hw : ContDiffAt ℝ 1 w.1 p)
    (hvφ : DifferentiableAt ℝ v.2 p) (hwφ : DifferentiableAt ℝ w.2 p) :
    firstJet (v-w).1 (v-w).2 p = firstJet v.1 v.2 p - firstJet w.1 w.2 p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext k
      exact matrixD_sub_at hv hw k
    · apply Prod.ext
      · rfl
      · funext k
        change d4 (fun q => v.2 q - w.2 q) k p = _
        simp only [firstJet, Prod.snd_sub, Pi.sub_apply, d4, fderiv_fun_sub hvφ hwφ,
          _root_.sub_apply]

private theorem lagrangeCurrent_eq_jetPair_of_regular
    {Z : Development} {u v : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (c : Constants) (a : Index) :
    let X := firstJet Z.1 Z.2 p
    let U := firstJet u.1 u.2 p
    let V := firstJet v.1 v.2 p
    einsteinScalarLagrangeCurrent c Z.1 Z.2 u v a p =
      fderiv ℝ (fun Y => jetBoundary c Y V a) X U -
      fderiv ℝ (fun Y => jetBoundary c Y U a) X V := by
  have hn := hO.mem_nhds hp
  obtain ⟨Hu,hψ⟩ := hu.atPoint hn
  obtain ⟨Hv,hχ⟩ := hv.atPoint hn
  exact lagrangeCurrent_eq_jetPair c a
    (fun i j => ((hZ.metric i j 1).contDiffAt hn).differentiableAt one_ne_zero)
    (fun i j => ((contDiffAt_metric_iff.mp Hu) i j).differentiableAt one_ne_zero)
    (fun i j => ((contDiffAt_metric_iff.mp Hv) i j).differentiableAt one_ne_zero)
    ((hZ.scalar 1).contDiffAt hn |>.differentiableAt one_ne_zero)
    hψ hχ (hZ.signature p hp).2.2

private theorem lagrangeCurrent_sub_right
    {Z : Development} {u v w : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (hw : SmoothSpatialCurrentDirection w O) (c : Constants) (a : Index) :
    einsteinScalarLagrangeCurrent c Z.1 Z.2 u (v-w) a p =
      einsteinScalarLagrangeCurrent c Z.1 Z.2 u v a p -
      einsteinScalarLagrangeCurrent c Z.1 Z.2 u w a p := by
  have hn := hO.mem_nhds hp
  obtain ⟨Hv,hχ⟩ := hv.atPoint hn
  obtain ⟨Hw,hω⟩ := hw.atPoint hn
  rw [lagrangeCurrent_eq_jetPair_of_regular hO hp hZ hu (hv.sub hw),
    lagrangeCurrent_eq_jetPair_of_regular hO hp hZ hu hv,
    lagrangeCurrent_eq_jetPair_of_regular hO hp hZ hu hw]
  rw [firstJet_sub Hv Hw hχ hω, map_sub]
  simp_rw [jetBoundary_sub]
  have hSub := fderiv_fun_sub
    (jetBoundary_differentiable c (firstJet Z.1 Z.2 p) (firstJet v.1 v.2 p)
      (hZ.signature p hp).2.2 a)
    (jetBoundary_differentiable c (firstJet Z.1 Z.2 p) (firstJet w.1 w.2 p)
      (hZ.signature p hp).2.2 a)
  have hEval := congrArg (fun L : FirstJet →L[ℝ] ℝ => L (firstJet u.1 u.2 p)) hSub
  change
    fderiv ℝ (fun Y => jetBoundary c Y (firstJet v.1 v.2 p) a -
      jetBoundary c Y (firstJet w.1 w.2 p) a) (firstJet Z.1 Z.2 p) (firstJet u.1 u.2 p) =
      fderiv ℝ (fun Y => jetBoundary c Y (firstJet v.1 v.2 p) a) (firstJet Z.1 Z.2 p) (firstJet u.1 u.2 p) -
      fderiv ℝ (fun Y => jetBoundary c Y (firstJet w.1 w.2 p) a) (firstJet Z.1 Z.2 p) (firstJet u.1 u.2 p)
    at hEval
  linear_combination hEval

private theorem admCorner_sub_right (c : Constants) (G U V W : Tensor) (i : Axis) :
    admCorner c G U (V-W) i = admCorner c G U V i - admCorner c G U W i := by
  simp only [admCorner, map_sub]
  ring

private theorem crossedShift_hasGerm_of_regular
    {Z : Development} {u v : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (c : Constants) (i : Axis) :
    ContDiffAt ℝ ∞ (boundaryCrossedShift c Z.1 u v i) p ∧
      (boundaryCrossedShift c Z.1 u v i) =ᶠ[𝓝 p]
        (fun q => admCorner c (Z.1 q) (u.1 q) (v.1 q) i) := by
  let H := AffineTimePlane.of_regularOn hO hp hZ hu.1 hv.1 hu.2.1 hv.2.1
    (fun q hq => ⟨hu.2.2 q hq,hv.2.2 q hq⟩)
  refine ⟨H.affineTimeShiftCross_smooth c i, ?_⟩
  have hn : ∀ᶠ q in 𝓝 p, (((0,0),q) : TimePlanePoint) ∈ H.domain :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      ContinuousAt (fun q : Four => (((0,0),q) : TimePlanePoint)) p).eventually
      (H.isOpen.mem_nhds H.center)
  exact hn.mono fun q hq => affineTimeShiftCross_eq_admCorner
    (show AffineTimePlane Z.1 Z.2 u v q from { H with center := hq }) c i

private theorem d4_crossedShift_sub_right
    {Z : Development} {u v w : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (hw : SmoothSpatialCurrentDirection w O) (c : Constants) (i : Axis) :
    d4 (boundaryCrossedShift c Z.1 u (v-w) i) 0 p =
      d4 (boundaryCrossedShift c Z.1 u v i) 0 p -
      d4 (boundaryCrossedShift c Z.1 u w i) 0 p := by
  obtain ⟨hV,hv'⟩ := crossedShift_hasGerm_of_regular hO hp hZ hu hv c i
  obtain ⟨hW,hw'⟩ := crossedShift_hasGerm_of_regular hO hp hZ hu hw c i
  obtain ⟨_,hs'⟩ := crossedShift_hasGerm_of_regular hO hp hZ hu (hv.sub hw) c i
  have he : (boundaryCrossedShift c Z.1 u (v-w) i) =ᶠ[𝓝 p]
      (fun q => boundaryCrossedShift c Z.1 u v i q - boundaryCrossedShift c Z.1 u w i q) := by
    filter_upwards [hv', hw', hs'] with q hqv hqw hqs
    exact hqs.trans ((admCorner_sub_right c (Z.1 q) (u.1 q) (v.1 q) (w.1 q) i).trans
      (congrArg₂ (· - ·) hqv.symm hqw.symm))
  have hD := he.fderiv_eq (𝕜 := ℝ)
  unfold d4
  rw [hD, fderiv_fun_sub (hV.differentiableAt (by simp)) (hW.differentiableAt (by simp)),
    _root_.sub_apply]

/-- The spatial component after the time derivative of the crossed shift is removed. -/
def compensatedSpatialCurrent (c : Constants) (Z : Development) (u v : Source)
    (i : Axis) (p : Four) : ℝ :=
  einsteinScalarLagrangeCurrent c Z.1 Z.2 u v i.succ p -
    d4 (boundaryCrossedShift c Z.1 u v i) 0 p

/-- Exact subtraction in the second perturbation on the common regular patch. -/
theorem compensatedSpatialCurrent_sub_right
    {Z : Development} {u v w : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (hw : SmoothSpatialCurrentDirection w O) (c : Constants) (i : Axis) :
    compensatedSpatialCurrent c Z u (v-w) i p =
      compensatedSpatialCurrent c Z u v i p - compensatedSpatialCurrent c Z u w i p := by
  unfold compensatedSpatialCurrent
  rw [lagrangeCurrent_sub_right hO hp hZ hu hv hw, d4_crossedShift_sub_right hO hp hZ hu hv hw]
  ring

/-- The retained first jets on one marked slice. -/
structure SameSpatialCurrentJet (v w : Source) (p : Four) : Prop where
  metricValue : v.1 p = w.1 p
  metricSpace (i : Axis) : matrixD v.1 i.succ p = matrixD w.1 i.succ p
  spatialBlockTime : spatialBlock (matrixD v.1 0 p) = spatialBlock (matrixD w.1 0 p)
  scalarValue : v.2 p = w.2 p
  scalarFirst (k : Index) : d4 v.2 k p = d4 w.2 k p

private theorem symmetry_matrixD_of_germ {A : Metric4} {p : Four}
    (hA : ∀ᶠ q in 𝓝 p, (A q).IsSymm) (k : Index) : (matrixD A k p).IsSymm := by
  ext a b
  have hEq : (fun q => A q b a) =ᶠ[𝓝 p] (fun q => A q a b) := hA.mono fun q hq => hq.apply a b
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) (hEq.fderiv_eq (𝕜 := ℝ))

private theorem gaugeTime_difference_of_sameJet
    {v w : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O)
    (hv : SmoothSpatialCurrentDirection v O) (hw : SmoothSpatialCurrentDirection w O)
    (h : SameSpatialCurrentJet v w p) :
    ∃ a : Index → ℝ, GaugeTimeMetricJet (v-w).1 p a := by
  let D := matrixD (v-w).1 0 p
  let a : Index → ℝ := Fin.cases (D 0 0 / 2) (fun i => D 0 i.succ)
  have hn := hO.mem_nhds hp
  obtain ⟨hvD,_⟩ := hv.atPoint hn
  obtain ⟨hwD,_⟩ := hw.atPoint hn
  have hd (k : Index) : matrixD (v-w).1 k p = matrixD v.1 k p - matrixD w.1 k p :=
    matrixD_sub_at hvD hwD k
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ O := hn
  have hs : D.IsSymm := symmetry_matrixD_of_germ (hnear.mono fun q hq =>
    (hv.2.2 q hq).sub (hw.2.2 q hq)) 0
  have hblock (i j : Axis) : D i.succ j.succ = 0 := by
    have he := congrArg (fun M : Mat3 => M i j) h.spatialBlockTime
    change matrixD v.1 0 p i.succ j.succ = matrixD w.1 0 p i.succ j.succ at he
    simp only [D, hd, Matrix.sub_apply, he, sub_self]
  refine ⟨a, sub_eq_zero.mpr h.metricValue, ?_⟩
  intro k i j
  refine Fin.cases ?_ (fun l => ?_) k
  · change D i j = timeCovector 0 * (timeCovector i * a j + timeCovector j * a i)
    refine Fin.cases (Fin.cases ?_ (fun l => ?_) j)
      (fun l => Fin.cases ?_ (fun m => ?_) j) i
    · simp [a, timeCovector]
    · simp [a, timeCovector, Fin.succ_ne_zero]
    · simp [a, timeCovector, Fin.succ_ne_zero, hs.apply 0]
    · simp [timeCovector, Fin.succ_ne_zero, hblock]
  · rw [hd, h.metricSpace]; simp [timeCovector, Fin.succ_ne_zero]

private theorem justGauge_firstJet
    {v w : Source} {p : Four} (h : SameSpatialCurrentJet v w p)
    (hv : DifferentiableAt ℝ v.2 p) (hw : DifferentiableAt ℝ w.2 p) :
    firstJet (v-w).1 (v-w).2 p = firstJet (v-w).1 0 p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact sub_eq_zero.mpr h.scalarValue
      · funext k
        change d4 (fun q => v.2 q - w.2 q) k p = d4 0 k p
        rw [show d4 (fun q => v.2 q - w.2 q) k p = d4 v.2 k p - d4 w.2 k p from by
          simp only [d4, fderiv_fun_sub hv hw, _root_.sub_apply], h.scalarFirst, sub_self]
        simp [d4]

/-- After compensation a pure time jet in the metric lapse and shift contributes zero. -/
theorem compensatedSpatialCurrent_zero_of_gaugeTimeJet
    {Z : Development} {u v : Source} {O : Set Four} {p : Four} {a : Index → ℝ}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (h : GaugeTimeMetricJet v.1 p a) (hvφ : v.2 = 0) (c : Constants) (i : Axis) :
    compensatedSpatialCurrent c Z u v i p = 0 := by
  let H := AffineTimePlane.of_regularOn hO hp hZ hu.1 hv.1 hu.2.1 hv.2.1
    (fun q hq => ⟨hu.2.2 q hq,hv.2.2 q hq⟩)
  have hn := hO.mem_nhds hp
  have hg : ContDiffAt ℝ 1 Z.1 p :=
    contDiffAt_metric_iff.mpr fun i j => (hZ.metric i j 1).contDiffAt hn
  unfold compensatedSpatialCurrent
  exact sub_eq_zero.mpr (d4_crossedShift_eq_lagrangeCurrent_of_gaugeTimeMetricJet H
    (hg.differentiableAt one_ne_zero) ((hu.atPoint hn).1.differentiableAt one_ne_zero)
    ((hv.atPoint hn).1.differentiableAt one_ne_zero) h hvφ c i).symm

/-- The compensated current reads the second perturbation only through its retained jets. -/
theorem compensatedSpatialCurrent_congr_right
    {Z : Development} {u v w : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hv : SmoothSpatialCurrentDirection v O)
    (hw : SmoothSpatialCurrentDirection w O) (h : SameSpatialCurrentJet v w p)
    (c : Constants) (i : Axis) :
    compensatedSpatialCurrent c Z u v i p = compensatedSpatialCurrent c Z u w i p := by
  obtain ⟨a,ha⟩ := gaugeTime_difference_of_sameJet hO hp hv hw h
  let V : Source := ((v-w).1, 0)
  have hV : SmoothSpatialCurrentDirection V O := (hv.sub hw).zeroScalar
  have hzero := compensatedSpatialCurrent_zero_of_gaugeTimeJet hO hp hZ hu hV ha rfl c i
  have he : compensatedSpatialCurrent c Z u (v-w) i p = compensatedSpatialCurrent c Z u V i p := by
    unfold compensatedSpatialCurrent
    congr 1
    rw [lagrangeCurrent_eq_jetPair_of_regular hO hp hZ hu (hv.sub hw),
      lagrangeCurrent_eq_jetPair_of_regular hO hp hZ hu hV]
    exact congrArg (fun W => fderiv ℝ (fun Y => jetBoundary c Y W i.succ) (firstJet Z.1 Z.2 p)
      (firstJet u.1 u.2 p) - fderiv ℝ (fun Y => jetBoundary c Y (firstJet u.1 u.2 p) i.succ)
      (firstJet Z.1 Z.2 p) W) (justGauge_firstJet h
        (hv.atPoint (hO.mem_nhds hp)).2 (hw.atPoint (hO.mem_nhds hp)).2)
  exact sub_eq_zero.mp ((compensatedSpatialCurrent_sub_right hO hp hZ hu hv hw c i).symm.trans
    (he.trans hzero))

private theorem compensatedSpatialCurrent_swap (c : Constants) (Z : Development)
    (u v : Source) (i : Axis) (p : Four) :
    compensatedSpatialCurrent c Z u v i p = -compensatedSpatialCurrent c Z v u i p := by
  have hC : boundaryCrossedShift c Z.1 u v i = fun q => -boundaryCrossedShift c Z.1 v u i q := by
    funext q
    unfold boundaryCrossedShift
    ring
  unfold compensatedSpatialCurrent einsteinScalarLagrangeCurrent
  rw [hC]
  unfold d4
  rw [fderiv_fun_neg, _root_.neg_apply]
  ring

/-- With the regular background fixed, both arguments enter the compensated
spatial current only through their retained first jets at the point. -/
theorem compensatedSpatialCurrent_congr
    {Z : Development} {u u' v v' : Source} {O : Set Four} {p : Four}
    (hO : IsOpen O) (hp : p ∈ O) (hZ : RegularOn Z O)
    (hu : SmoothSpatialCurrentDirection u O) (hu' : SmoothSpatialCurrentDirection u' O)
    (hv : SmoothSpatialCurrentDirection v O) (hv' : SmoothSpatialCurrentDirection v' O)
    (hU : SameSpatialCurrentJet u u' p) (hV : SameSpatialCurrentJet v v' p)
    (c : Constants) (i : Axis) :
    compensatedSpatialCurrent c Z u v i p = compensatedSpatialCurrent c Z u' v' i p := by
  calc
    _ = compensatedSpatialCurrent c Z u v' i p :=
      compensatedSpatialCurrent_congr_right hO hp hZ hu hv hv' hV c i
    _ = -compensatedSpatialCurrent c Z v' u i p := compensatedSpatialCurrent_swap c Z u v' i p
    _ = -compensatedSpatialCurrent c Z v' u' i p :=
      congrArg Neg.neg (compensatedSpatialCurrent_congr_right hO hp hZ hv' hu hu' hU c i)
    _ = _ := (compensatedSpatialCurrent_swap c Z u' v' i p).symm

end QG.Scalar.Integration
