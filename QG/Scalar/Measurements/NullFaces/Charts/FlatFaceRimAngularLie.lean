import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen

/-! The angular block of the literal Minkowski Lie variation. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Harmonics ModeIndex Seed angular lie polarA polarFrame radialMap sphereGradient sphereHess)
open QG.Canonical.Null (rawEven tangentBlock)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private flatFaceMetric_expand flatFaceVacuum_pair flatFaceAxisExpansion
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private at4_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private screen_inner_sum from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceRimLie_pair {ξ : Four → Four} {p : Four}
    (hξ : DifferentiableAt ℝ ξ p) (v w : Four) :
    metricPair (lie (fun _ => vacuumTensor) ξ p) v w =
      minkowski (fderiv ℝ ξ p v) w + minkowski v (fderiv ℝ ξ p w) := by
  let J := fderiv ℝ ξ p
  have hD (k i : Index) :
      d4 (fun q => at4 (ξ q) k) i p = at4 (J (unit4 i)) k := by
    simpa only [d4, ← coordinate_apply, Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i))
        (((coordinate k).hasFDerivAt.comp p hξ.hasFDerivAt).fderiv)
  have hEntry (i j : Index) :
      lie (fun _ => vacuumTensor) ξ p i j =
        metricPair vacuumTensor (J (unit4 i)) (unit4 j) +
          metricPair vacuumTensor (unit4 i) (J (unit4 j)) := by
    have hConst (k : Index) : d4 (fun _ => vacuumTensor i j) k p = 0 := by simp [d4]
    simp only [lie, Matrix.of_apply, hConst, hD, metricPair, at4_unit, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_comm]
    simp
  rw [← flatFaceVacuum_pair, ← flatFaceVacuum_pair]
  have hLeft := flatFaceMetric_expand vacuumTensor J (ContinuousLinearMap.id ℝ Four) v w
  have hRight := flatFaceMetric_expand vacuumTensor (ContinuousLinearMap.id ℝ Four) J v w
  simp only [ContinuousLinearMap.id_apply] at hLeft hRight
  rw [hLeft,hRight]
  simp only [metricPair,hEntry,add_mul,Finset.sum_add_distrib]

private theorem flatFaceSpherePartial_apply_screen (f : Function3) (n : Space3) (i : Axis) :
    flatFaceSpherePartial f i n = fderiv ℝ f n (screenAxis n i) := by
  have he : (∑ j : Axis, n j * partialD f j n) = fderiv ℝ f n n := by
    let L := fderiv ℝ f n
    change (∑ j : Axis, n j * L (axis j)) = L n
    calc
      _ = L (∑ j : Axis, n j • axis j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = L n := congrArg L (flatFaceAxisExpansion n)
  rw [flatFaceSpherePartial, he]
  simp only [partialD, screenAxis, map_sub, map_smul, smul_eq_mul]

/-- At a cut of the original vacuum chart, the angular trace-free
projection of the pure Lie metric depends only on the angular gradient
read of the spatial part of the same displacement. -/
theorem SeedDiamondRawInputs.vacuum_rimAngularLie_read
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree)
    (ξ : Four → Four) :
    let D := P.realize hχ hz
    ∀ (a : ℝ × ℝ) (_ : a ∈ D.patch) (U : Set Space3), IsOpen U →
      sphere (0 : Space3) 1 ⊆ U →
      (∀ n ∈ U, ContDiffAt ℝ 1 ξ (radialMap D.q a n)) →
      (∫ n : Angle, dot3 (tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val)
        (sphereHess (H.atMode m) n.val) ∂solid) =
      a.2 * (angular m - 2) * ∫ n : Angle, ∑ j : Axis,
        sphereGradient (H.atMode m) n.val j * (ξ (radialMap D.q a n.val)).2 j ∂solid := by
  intro D a ha U hU hSphere hξ
  let J (n : Space3) := ξ (radialMap D.q a n)
  let v (i : Axis) (n : Space3) := (J n).2 i
  let A (n : Space3) : Mat3 := Matrix.of fun i j =>
    flatFaceSpherePartial (v j) i n + flatFaceSpherePartial (v i) j n
  have hMap (n : Space3) :
      HasFDerivAt (fun y : Space3 => radialMap D.q a y)
        ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) n := by
    exact (hasFDerivAt_const (D.q a).1 n).prodMk ((hasFDerivAt_id n).const_smul (D.q a).2)
  have hJ (n : Space3) (hn : n ∈ U) : ContDiffAt ℝ 1 J n :=
    (hξ n hn).comp n (contDiffAt_const.prodMk (contDiffAt_id.const_smul (D.q a).2))
  have hv (i : Axis) : ContDiffOn ℝ 1 (v i) U := fun n hn =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n (hJ n hn).snd).contDiffWithinAt
  have hpoint (n : Angle) : dot3 (tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val)
      (sphereHess (H.atMode m) n.val) = a.2 * dot3 (A n.val) (sphereHess (H.atMode m) n.val) := by
    let T := sphereHess (H.atMode m) n.val
    let Pₙ := Project n.val
    let W (i : Axis) := fderiv ℝ J n.val (screenAxis n.val i)
    let p := radialMap D.q a n.val
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hq := (P.vacuum_patch_ray_segment hχ hz a ha).1
    have hξ' := (hξ n.val (hSphere n.property)).differentiableAt one_ne_zero
    have hJ' := (hJ n.val (hSphere n.property)).differentiableAt one_ne_zero
    have hPT : T * Pₙ = T := ttproject_mul_project _ hn _
    have hSymm : Tᵀ = T := ttproject_transpose _ hn _
      (cartesianHessian_symm (H.smooth m.degree m.component 2) n.val)
    have hFrame (i : Axis) : polarFrame D.q a n.val 0 (axis i) =
        (0,a.2 • screenAxis n.val i) := by
      rw [P.vacuum_patch_frame hχ hz a ha]
      simp [screenAxis,axis,EuclideanSpace.inner_single_right]
    have hJet (i : Axis) : fderiv ℝ ξ p (0,a.2 • screenAxis n.val i) = W i := by
      have h := (hξ'.hasFDerivAt.comp n.val (hMap n.val)).fderiv
      have hR := congrArg (fun q : ℝ × ℝ => q.2) hq
      change (D.q a).2 = a.2 at hR
      change fderiv ℝ J n.val = (fderiv ℝ ξ p).comp
        ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) at h
      change (fderiv ℝ ξ p) (0,a.2 • screenAxis n.val i) = fderiv ℝ J n.val (screenAxis n.val i)
      rw [h]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
        _root_.smul_apply, ContinuousLinearMap.id_apply, hR]
    have hW (i j : Axis) : (W i).2 j = flatFaceSpherePartial (v j) i n.val := by
      rw [flatFaceSpherePartial_apply_screen]
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp n.val
        hJ'.hasFDerivAt.snd).fderiv)
      change fderiv ℝ (v j) n.val = _ at h
      rw [h]
      rfl
    have hEntry (i j : Axis) : tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val i j =
        a.2 * (⟪(W i).2,screenAxis n.val j⟫_ℝ + ⟪(W j).2,screenAxis n.val i⟫_ℝ) := by
      have hξp : DifferentiableAt ℝ ξ p := hξ'
      change metricPair (lie (fun _ => vacuumTensor) ξ p)
        (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis j)) = _
      rw [hFrame, hFrame, flatFaceRimLie_pair hξp, hJet, hJet]
      simp only [minkowski, mul_zero, neg_zero, zero_mul, zero_add, real_inner_smul_left,
        real_inner_smul_right, ← mul_add, real_inner_comm (screenAxis n.val i) (W j).2]
    have hSwap : (∑ i : Axis, ∑ j : Axis, T i j * ⟪(W j).2,screenAxis n.val i⟫_ℝ) =
        ∑ i : Axis, ∑ j : Axis, T i j * ⟪(W i).2,screenAxis n.val j⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show T j i = T i j from congrArg (fun M : Mat3 => M i j) hSymm]
    have hSwap' : (∑ i : Axis, ∑ j : Axis, T i j * flatFaceSpherePartial (v i) j n.val) =
        ∑ i : Axis, ∑ j : Axis, T i j * flatFaceSpherePartial (v j) i n.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show T j i = T i j from congrArg (fun M : Mat3 => M i j) hSymm]
    change dot3 _ T = a.2 * dot3 (A n.val) T
    rw [dot3_comm _ T, dot3_comm (A _) T]
    have hMul (i j : Axis) : T i j * tangentBlock D (lie (fun _ => vacuumTensor) ξ) a n.val i j =
        a.2 * (T i j * ⟪(W i).2,screenAxis n.val j⟫_ℝ +
          T i j * ⟪(W j).2,screenAxis n.val i⟫_ℝ) := by rw [hEntry]; ring
    simp only [dot3, hMul, ← Finset.mul_sum, A, of_apply, mul_add, Finset.sum_add_distrib]
    rw [hSwap,hSwap']
    simp_rw [screen_inner_sum T n.val hn hPT, hW]
  rw [integral_congr_ae (.of_forall hpoint), integral_const_mul]
  rw [flatFaceSphereHess_symmGradient_adjoint hU hSphere H m hm hv, mul_assoc]

/-- On a literal cut where the moved metric is pure Lie, its normalized
raw even coefficient is the scalar gradient read of the displacement
times `polarA / angular`. -/
theorem SeedDiamondRawInputs.vacuum_rimRawEven_read
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree) (ξ : Four → Four) (v : Source) :
    let D := P.realize hχ hz
    ∀ r : ℝ, (0,r) ∈ D.patch →
      (∀ n : Angle, ContDiffAt ℝ 1 ξ (radialMap D.q (0,r) n.val)) →
      (∀ n : Angle, v.1 (radialMap D.q (0,r) n.val) =
        lie (fun _ => vacuumTensor) ξ (radialMap D.q (0,r) n.val)) →
      rawEven D H v m r 0 =
        polarA c (angular m) / angular m * ∫ n : Angle, ∑ j : Axis,
          sphereGradient (H.atMode m) n.val j * (ξ (radialMap D.q (0,r) n.val)).2 j ∂solid := by
  intro D r hr hξ hLie
  let U : Set Space3 := (fun n => radialMap D.q (0,r) n) ⁻¹'
    {p | ContDiffAt ℝ 1 ξ p}
  have hSmooth : IsOpen {p | ContDiffAt ℝ 1 ξ p} := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 1 ξ _ from hp).eventually (by simp)
  have hMap : Continuous (fun n => radialMap D.q (0,r) n) := by
    unfold radialMap
    fun_prop
  have hU : IsOpen U := hSmooth.preimage hMap
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hξ ⟨n,hn⟩
  have h := P.vacuum_rimAngularLie_read hχ hz H m hm ξ (0,r) hr U hU hSphere (fun _ hn => hn)
  have hBlock (n : Angle) :
      tangentBlock D v.1 (0,r) n.val =
        tangentBlock D (lie (fun _ => vacuumTensor) ξ) (0,r) n.val := by
    ext i j
    simp only [tangentBlock, Matrix.of_apply, hLie n]
  have hI : (∫ n : Angle, dot3 (tangentBlock D v.1 (0,r) n.val)
      (sphereHess (H.atMode m) n.val) ∂solid) =
      ∫ n : Angle, dot3 (tangentBlock D (lie (fun _ => vacuumTensor) ξ) (0,r) n.val)
        (sphereHess (H.atMode m) n.val) ∂solid :=
    integral_congr_ae (.of_forall fun n => congrArg
      (fun B : Mat3 => dot3 B (sphereHess (H.atMode m) n.val)) (hBlock n))
  have hRadius : 0 < r := (D.chart.2.2.2 _ hr).2.1
  have hm' : (2 : ℝ) ≤ m.degree := by exact_mod_cast hm
  have ha : 6 ≤ angular m := by
    unfold angular
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (m.degree : ℝ) + 3 by positivity)]
  simp only [rawEven, Matrix.cons_val_zero, hI]
  rw [h]
  field_simp [hRadius.ne', show angular m ≠ 0 by linarith,
    show angular m - 2 ≠ 0 by linarith]
  rfl

end QG.Scalar.Laboratory
