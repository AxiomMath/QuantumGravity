import QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum

/-! Independence of the ADM momentum from the time extension of an oriented spatial embedding. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge QG.Scalar.Integration

open QG.Scalar.Geometry.ADM (d4_space)

open private admInverseTime from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum

private theorem lapseOf_pullMetric_of_pos_det {A g : Tensor}
    (hA : 0 < A.det) :
    lapseOf (Aᵀ * g * A) =
      A.det * Real.sqrt (-g.det / (spatialBlock (Aᵀ * g * A)).det) := by
  rw [lapseOf, admInverseTime, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hEq : -(((spatialBlock (Aᵀ * g * A)).det / (A.det * g.det * A.det))⁻¹) =
      A.det ^ 2 * (-g.det / (spatialBlock (Aᵀ * g * A)).det) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le]

private def pulledConnectionColumn (f : Four → Four) (g : Metric4)
    (x : Four) (i j : Axis) : Form4 :=
  fun a =>
    matrixD (jacobian f) i.succ x a j.succ +
      ∑ u, ∑ v, jacobian f x u i.succ * connection g (f x) a u v * jacobian f x v j.succ

private theorem pulledConnectionColumn_mulVec {A B : Development} {O V : Set Four}
    (hO : IsOpen O) (hV : IsOpen V) (hB : RegularOn B V)
    {f : Four → Four} {x : Four} (hx : x ∈ O) (hy : f x ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hJ : IsUnit (jacobian f x).det)
    (hg : A.1 =ᶠ[𝓝 x] pullMetric f B.1) (i j : Axis) :
    jacobian f x *ᵥ (fun a => connection A.1 x a i.succ j.succ) =
      pulledConnectionColumn f B.1 x i j := by
  have h := admPullConnection_on hO hV hB hx hy hf hJ hg i.succ
  funext a
  have he := congrArg (fun M : Tensor => M a j.succ) h
  simp only [Matrix.mul_apply, Matrix.add_apply, pullGamma, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, gamma_apply, Finset.sum_mul] at he
  unfold pulledConnectionColumn
  exact he

/-- The Legendre curvature of a pulled-back slice depends on the induced metric
and its spatial embedding jets. The time column cancels by Cramer's rule when
the Jacobian has positive determinant. -/
private theorem kslice_pullMetric_of_pos_det {A B : Development} {O V : Set Four}
    (hO : IsOpen O) (hV : IsOpen V) (hA : RegularOn A O) (hB : RegularOn B V)
    {f : Four → Four} {x : Four} (hx : x ∈ O) (hy : f x ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hJ : 0 < (jacobian f x).det)
    (hg : A.1 =ᶠ[𝓝 x] pullMetric f B.1) (i j : Axis) :
    Kslice A.1 x i j = Real.sqrt (-(B.1 (f x)).det / (spatialBlock (A.1 x)).det) *
      ((jacobian f x).updateCol 0 (pulledConnectionColumn f B.1 x i j)).det := by
  let J := jacobian f x
  let C : Form4 := fun a => connection A.1 x a i.succ j.succ
  let D := pulledConnectionColumn f B.1 x i j
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ.ne'
  have hC : J *ᵥ C = D := pulledConnectionColumn_mulVec hO hV hB hx hy hf hu hg i j
  have hInv : J⁻¹ *ᵥ D = C := by
    rw [← hC, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have hcr := congrFun (J.det_smul_inv_mulVec_eq_cramer D hu) 0
  have hc : J.det * C 0 = (J.updateCol 0 D).det := by
    simpa only [hInv, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hcr
  have hm : A.1 x = Jᵀ * B.1 (f x) * J := hg.eq_of_nhds
  have hL : lapseOf (A.1 x) = J.det * Real.sqrt (-(B.1 (f x)).det / (spatialBlock (A.1 x)).det) := by
    rw [hm]
    exact lapseOf_pullMetric_of_pos_det hJ
  rw [admKslice_eq_lapse_connection hO hA hx, hL]
  change (J.det * _) * C 0 = _ * (J.updateCol 0 D).det
  rw [mul_right_comm, hc, mul_comm]

/-- Two oriented chart extensions of the same spatial two-jet have identical
gravitational momentum at that embedded point. -/
theorem densitized_eq_of_pullMetric_spatialJet (c : Constants)
    {A A' B : Development} {O O' V : Set Four}
    (hO : IsOpen O) (hO' : IsOpen O') (hV : IsOpen V)
    (hA : RegularOn A O) (hA' : RegularOn A' O') (hB : RegularOn B V)
    {f f' : Four → Four} {x x' : Four} (hx : x ∈ O) (hx' : x' ∈ O')
    (hy : f x ∈ V) (hy' : f' x' ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hf' : ContDiffOn ℝ 2 f' O')
    (hJ : 0 < (jacobian f x).det) (hJ' : 0 < (jacobian f' x').det)
    (hg : A.1 =ᶠ[𝓝 x] pullMetric f B.1) (hg' : A'.1 =ᶠ[𝓝 x'] pullMetric f' B.1)
    (hp : f x = f' x')
    (hCol : ∀ a (i : Axis), jacobian f x a i.succ = jacobian f' x' a i.succ)
    (hD : ∀ a (i j : Axis),
      matrixD (jacobian f) i.succ x a j.succ = matrixD (jacobian f') i.succ x' a j.succ) :
    densitized c A.1 x = densitized c A'.1 x' := by
  have hSp : spatialBlock (A.1 x) = spatialBlock (A'.1 x') := by
    rw [hg.eq_of_nhds, hg'.eq_of_nhds]
    ext i j
    simp only [spatialBlock, Matrix.submatrix_apply, pullMetric, Matrix.mul_apply,
      Matrix.transpose_apply, hp, hCol]
  have hColumn (i j : Axis) :
      pulledConnectionColumn f B.1 x i j = pulledConnectionColumn f' B.1 x' i j := by
    funext a
    simp only [pulledConnectionColumn, hD, hCol, hp]
  have hReplace (i j : Axis) :
      (jacobian f x).updateCol 0 (pulledConnectionColumn f B.1 x i j) =
        (jacobian f' x').updateCol 0 (pulledConnectionColumn f' B.1 x' i j) := by
    ext a b
    refine Fin.cases ?_ (fun k => ?_) b
    · simp only [Matrix.updateCol_self, hColumn]
    · simp [Matrix.updateCol_ne, Fin.succ_ne_zero, hCol]
  have hK : Kslice A.1 x = Kslice A'.1 x' := by
    ext i j
    rw [kslice_pullMetric_of_pos_det hO hV hA hB hx hy hf hJ hg,
      kslice_pullMetric_of_pos_det hO' hV hA' hB hx' hy' hf' hJ' hg',
      hp, hSp, hReplace]
  unfold densitized
  rw [hSp, hK]


/-- For two pullbacks of one development, agreement of their spatial
embeddings on a slice germ suffices for equality of the canonical momentum. -/
theorem densitized_eq_of_pullMetric_slice (c : Constants)
    {A A' B : Development} {O O' V : Set Four}
    (hO : IsOpen O) (hO' : IsOpen O') (hV : IsOpen V)
    (hA : RegularOn A O) (hA' : RegularOn A' O') (hB : RegularOn B V)
    {f f' : Four → Four} {t t' : ℝ} {r : Space3}
    (hx : (t,r) ∈ O) (hx' : (t',r) ∈ O')
    (hy : f (t,r) ∈ V) (hy' : f' (t',r) ∈ V)
    (hf : ContDiffOn ℝ 2 f O) (hf' : ContDiffOn ℝ 2 f' O')
    (hJ : 0 < (jacobian f (t,r)).det) (hJ' : 0 < (jacobian f' (t',r)).det)
    (hg : A.1 =ᶠ[𝓝 (t,r)] pullMetric f B.1) (hg' : A'.1 =ᶠ[𝓝 (t',r)] pullMetric f' B.1)
    (hSlice : (fun y => f (t,y)) =ᶠ[𝓝 r] fun y => f' (t',y)) :
    densitized c A.1 (t,r) = densitized c A'.1 (t',r) := by
  let I : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hI (s : ℝ) (y : Space3) : HasFDerivAt (fun z => (s,z)) I y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have hNear (a : Index) (i : Axis) :
      (fun y => jacobian f (t,y) a i.succ) =ᶠ[𝓝 r] fun y => jacobian f' (t',y) a i.succ := by
    have hU : ∀ᶠ y in 𝓝 r, (t,y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hO.mem_nhds hx)
    have hU' : ∀ᶠ y in 𝓝 r, (t',y) ∈ O' :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hO'.mem_nhds hx')
    filter_upwards [hU, hU', hSlice.eventuallyEq_nhds] with y hy hy' he
    have hF := ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
    have hF' := ((hf'.contDiffAt (hO'.mem_nhds hy')).differentiableAt two_ne_zero).hasFDerivAt
    have hEq := ((hF.comp y (hI t y)).fderiv.symm.trans he.fderiv_eq).trans
      (hF'.comp y (hI t' y)).fderiv
    exact congrArg (fun L : Space3 →L[ℝ] Four => at4 (L (axis i)) a) hEq
  have hEntry {g : Four → Four} {p : Four} (h : ContDiffAt ℝ 2 g p)
      (a : Index) (i : Axis) :
      DifferentiableAt ℝ (fun q => jacobian g q a i.succ) p := by
    have hFD := (h.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := unit4 i.succ))
    simpa only [Function.comp_def, coordinate_apply, jacobian, matrixOf_apply] using
      (coordinate a).differentiableAt.comp p hFD.differentiableAt_one
  apply densitized_eq_of_pullMetric_spatialJet c hO hO' hV hA hA' hB hx hx' hy hy' hf hf' hJ hJ'
    hg hg' hSlice.eq_of_nhds (fun a i => (hNear a i).eq_of_nhds)
  intro a i j
  rw [matrixD_apply, matrixD_apply,
    d4_space (hEntry (hf.contDiffAt (hO.mem_nhds hx)) a j),
    d4_space (hEntry (hf'.contDiffAt (hO'.mem_nhds hx')) a j)]
  exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (hNear a j).fderiv_eq

end QG.Scalar.Fields
