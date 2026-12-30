import QG.Scalar.Geometry.Spacetime.MetricDifferential
import QG.Scalar.Geometry.Spacetime.GaugeCurvature

/-! Curvature in a moving frame on a neighborhood of one spacetime point. -/

noncomputable section
open Filter QG.ScalarModel Matrix QG.Scalar.Geometry.Gauge
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

private theorem matrixD_mul_at {A B : Metric4} {x : Four}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x) (i : Index) :
    matrixD (fun p => A p * B p) i x = matrixD A i x * B x + A x * matrixD B i x := by
  ext a b
  have hA j k := ((contDiffAt_metric_iff.mp hA) j k).differentiableAt one_ne_zero
  have hB j k := ((contDiffAt_metric_iff.mp hB) j k).differentiableAt one_ne_zero
  simp only [matrixD_apply, Matrix.mul_apply, Matrix.add_apply]
  exact (d4_sum (f := fun k p => A p a k * B p k b) Finset.univ
    (fun k _ => (hA a k).mul (hB k b)) i).trans (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => d4_mul (hA a k) (hB k b) i)

private theorem matrixD_add_at {A B : Metric4} {x : Four}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x) (i : Index) :
    matrixD (fun p => A p + B p) i x = matrixD A i x + matrixD B i x := by
  ext a b
  have hA := (contDiffAt_metric_iff.mp hA a b).differentiableAt one_ne_zero
  have hB := (contDiffAt_metric_iff.mp hB a b).differentiableAt one_ne_zero
  simp [d4, Matrix.add_apply, fderiv_fun_add hA hB]

private theorem d4_smooth_at {u : Function4} {x : Four}
    (hu : ContDiffAt ℝ 2 u x) (a : Index) : ContDiffAt ℝ 1 (d4 u a) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem matrixD_smooth_at {A : Metric4} {x : Four}
    (hA : ContDiffAt ℝ 2 A x) (i : Index) : ContDiffAt ℝ 1 (matrixD A i) x :=
  contDiffAt_metric_iff.mpr fun a b => d4_smooth_at (contDiffAt_metric_iff.mp hA a b) i

private theorem matrixD_comm_at {A : Metric4} {x : Four}
    (hA : ContDiffAt ℝ 2 A x) (i j : Index) :
    matrixD (matrixD A i) j x = matrixD (matrixD A j) i x := by
  ext a b
  change d4 (d4 (fun p => A p a b) i) j x = d4 (d4 (fun p => A p a b) j) i x
  have hs := contDiffAt_metric_iff.mp hA a b
  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm := hs.isSymmSndFDerivAt (by norm_num)
  unfold d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hm _ _

theorem matrixD_congr_at {A B : Metric4} {x : Four}
    (he : A =ᶠ[𝓝 x] B) (i : Index) : matrixD A i x = matrixD B i x := by
  ext a b
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i))
    ((he.fun_comp fun M => M a b).fderiv_eq)

private theorem matrix_inv_smoothAt {n : WithTop ℕ∞} {A : Metric4} {x : Four}
    (hA : ContDiffAt ℝ n A x) (hn : IsUnit (A x).det) :
    ContDiffAt ℝ n (fun p => (A p)⁻¹) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hn
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := n) u
  rw [hu] at hi
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp x hA

theorem connection_smooth_at {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : IsUnit (g x).det) (i : Index) :
    ContDiffAt ℝ 1 (gamma g i) x := by
  have hb := contDiffAt_metric_iff.mp (matrix_inv_smoothAt (hg.of_le (by norm_num)) hn :
    ContDiffAt ℝ 1 (fun p => (g p)⁻¹) x)
  have hd (a b j : Index) := d4_smooth_at (contDiffAt_metric_iff.mp hg a b) j
  apply contDiffAt_metric_iff.mpr
  intro a j
  change ContDiffAt ℝ 1 (fun p => (∑ b, (g p)⁻¹ a b * (d4 (fun y => g y b j) i p +
    d4 (fun y => g y b i) j p - d4 (fun y => g y i j) b p)) / 2) x
  exact (ContDiffAt.sum fun b _ => (hb a b).mul
    (((hd b j i).add (hd b i j)).sub (hd i j b))).div_const _

/-- The connection on frame components, differentiated in coordinate directions. -/
def coordinateFrameConnection (g Q : Metric4) (a : Index) (x : Four) : Tensor :=
  (Q x)⁻¹ * (matrixD Q a x + gamma g a x * Q x)

private theorem coordinateFrameConnection_smooth_at {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i : Index) :
    ContDiffAt ℝ 1 (coordinateFrameConnection g Q i) x :=
  (matrix_inv_smoothAt (hQ.of_le (by norm_num)) hQ').mul
    ((matrixD_smooth_at hQ i).add ((connection_smooth_at hg hg' i).mul
      (hQ.of_le (by norm_num))))

/-- Curvature conjugates under a local change of frame. The connection
identity is needed only in a neighborhood of the point. -/
theorem curvature_of_local_connection_change {Q : Metric4} {B F : Index → Metric4}
    {x : Four} (hQ : ContDiffAt ℝ 2 Q x) (hB : ∀ a, ContDiffAt ℝ 1 (B a) x)
    (hF : ∀ a, ContDiffAt ℝ 1 (F a) x)
    (he : ∀ a, (fun p => Q p * F a p) =ᶠ[𝓝 x]
      (fun p => matrixD Q a p + B a p * Q p)) (i j : Index) :
    Q x * curvature F i j x = curvature B i j x * Q x := by
  have hQ₁ : ContDiffAt ℝ 1 Q x := hQ.of_le (by norm_num)
  have hX (a : Index) := (he a).eq_of_nhds
  have hd (a b : Index) :
      Q x * matrixD (F b) a x =
        matrixD (matrixD Q b) a x + (matrixD (B b) a x * Q x + B b x * matrixD Q a x) -
          matrixD Q a x * F b x := by
    have h := matrixD_congr_at (he b) a
    rw [matrixD_mul_at hQ₁ (hF b), matrixD_add_at (matrixD_smooth_at hQ b)
      ((hB b).mul hQ₁), matrixD_mul_at (hB b) hQ₁] at h
    exact eq_sub_of_add_eq' h
  have hdiff (a : Index) : matrixD Q a x = Q x * F a x - B a x * Q x :=
    eq_sub_of_add_eq (hX a).symm
  change Q x * curvature F i j x = curvature B i j x * Q x
  calc
    _ = Q x * matrixD (F j) i x - Q x * matrixD (F i) j x +
        (Q x * F i x) * F j x - (Q x * F j x) * F i x := by
      unfold curvature
      noncomm_ring
    _ = _ := by
      rw [hd i j, hd j i, matrixD_comm_at hQ j i, hX i, hX j, hdiff i, hdiff j]
      unfold curvature
      noncomm_ring

theorem coordinateFrameConnection_curvature {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i j : Index) :
    Q x * curvature (coordinateFrameConnection g Q) i j x =
      curvature (gamma g) i j x * Q x := by
  let F := coordinateFrameConnection g Q
  let B := gamma g
  have hB (a : Index) := connection_smooth_at hg hg' a
  have hF (a : Index) := coordinateFrameConnection_smooth_at hg hQ hg' hQ' a
  have hne : ∀ᶠ p in 𝓝 x, IsUnit (Q p).det := by
    have hD := (det_differentiable (Q x)).continuousAt.comp hQ.continuousAt
    exact hD.eventually_ne hQ'.ne_zero |>.mono fun p hp => isUnit_iff_ne_zero.mpr hp
  have he (a : Index) : (fun p => Q p * F a p) =ᶠ[𝓝 x]
      (fun p => matrixD Q a p + B a p * Q p) := hne.mono fun p hp =>
    Matrix.mul_nonsing_inv_cancel_left _ _ hp
  exact curvature_of_local_connection_change hQ hB hF he i j


def frameD (Q A : Metric4) (i : Index) (x : Four) : Tensor :=
  ∑ a, Q x a i • matrixD A a x

def frameConnection (g Q : Metric4) (i : Index) (x : Four) : Tensor :=
  ∑ a, Q x a i • coordinateFrameConnection g Q a x

def frameCurvature (g Q : Metric4) (i j : Index) (x : Four) : Tensor :=
  frameD Q (frameConnection g Q j) i x - frameD Q (frameConnection g Q i) j x +
    (frameConnection g Q i x * frameConnection g Q j x -
      frameConnection g Q j x * frameConnection g Q i x) -
    ∑ a, (frameD Q Q i x a j - frameD Q Q j x a i) • coordinateFrameConnection g Q a x

private theorem matrixD_weighted_sum_at {w : Index → Function4} {A : Index → Metric4} {x : Four}
    (hw : ∀ a, ContDiffAt ℝ 1 (w a) x) (hA : ∀ a, ContDiffAt ℝ 1 (A a) x) (i : Index) :
    matrixD (fun p => ∑ a, w a p • A a p) i x =
      ∑ a, (d4 (w a) i x • A a x + w a x • matrixD (A a) i x) := by
  ext b c
  have hd (a : Index) := (contDiffAt_metric_iff.mp (hA a) b c).differentiableAt one_ne_zero
  simp only [matrixD_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (d4_sum (f := fun a p => w a p * A a p b c) Finset.univ
    (fun a _ => ((hw a).differentiableAt one_ne_zero).mul (hd a)) i).trans
    (Finset.sum_congr rfl fun a _ => d4_mul ((hw a).differentiableAt one_ne_zero) (hd a) i)

private theorem frameD_connection {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i j : Index) :
    frameD Q (frameConnection g Q j) i x =
      (∑ b, frameD Q Q i x b j • coordinateFrameConnection g Q b x) +
      ∑ a, ∑ b, (Q x a i * Q x b j) • matrixD (coordinateFrameConnection g Q b) a x := by
  unfold frameD
  have hd (a : Index) : matrixD (frameConnection g Q j) a x =
      ∑ b, (matrixD Q a x b j • coordinateFrameConnection g Q b x +
        Q x b j • matrixD (coordinateFrameConnection g Q b) a x) :=
    matrixD_weighted_sum_at (fun b => (contDiffAt_metric_iff.mp hQ b j).of_le (by norm_num))
      (fun b => coordinateFrameConnection_smooth_at hg hQ hg' hQ' b) a
  simp only [hd, Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun a b => (Q x a i * matrixD Q a x b j) • _)]

private theorem frameConnection_mul (g Q : Metric4) (i j : Index) (x : Four) :
    frameConnection g Q i x * frameConnection g Q j x =
      ∑ a, ∑ b, (Q x a i * Q x b j) •
        (coordinateFrameConnection g Q a x * coordinateFrameConnection g Q b x) := by
  simp only [frameConnection, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (Q x b j)]

theorem frameCurvature_eq {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i j : Index) :
    frameCurvature g Q i j x =
      ∑ a, ∑ b, (Q x a i * Q x b j) • curvature (coordinateFrameConnection g Q) a b x := by
  let F := coordinateFrameConnection g Q
  have hs (E : Index → Index → Tensor) :
      (∑ a, ∑ b, (Q x a j * Q x b i) • E a b) =
        ∑ a, ∑ b, (Q x a i * Q x b j) • E b a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (Q x b j)]
  unfold frameCurvature
  rw [frameD_connection hg hQ hg' hQ', frameD_connection hg hQ hg' hQ',
    frameConnection_mul, frameConnection_mul, hs, hs]
  simp only [sub_smul, Finset.sum_sub_distrib]
  change _ = ∑ a, ∑ b, (Q x a i * Q x b j) • curvature F a b x
  have hre : (∑ a, ∑ b, (Q x a i * Q x b j) • curvature F a b x) =
      (∑ a, ∑ b, (Q x a i * Q x b j) • matrixD (F b) a x) -
        (∑ a, ∑ b, (Q x a i * Q x b j) • matrixD (F a) b x) +
        (∑ a, ∑ b, (Q x a i * Q x b j) • (F a x * F b x)) -
        ∑ a, ∑ b, (Q x a i * Q x b j) • (F b x * F a x) := by
    simp only [curvature, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hre]
  abel

theorem frameCurvature_transform {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i j : Index) :
    Q x * frameCurvature g Q i j x =
      (∑ a, ∑ b, (Q x a i * Q x b j) • curvature (gamma g) a b x) * Q x := by
  rw [frameCurvature_eq hg hQ hg' hQ', Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, coordinateFrameConnection_curvature hg hQ hg' hQ']

theorem frameRicci {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det) (i j : Index) :
    ∑ a, frameCurvature g Q a j x a i = ((Q x)ᵀ * ricci g x * Q x) i j := by
  let A : Tensor := Matrix.of fun a k => frameCurvature g Q k j x a i
  let R : Tensor := Matrix.of fun a k =>
    ∑ b, ∑ d, Q x b j * Q x d i * curvature (gamma g) k b x a d
  have hR : R.trace = ((Q x)ᵀ * ricci g x * Q x) i j := by
    simp only [R, Matrix.trace, Matrix.diag, Matrix.of_apply, curvature_apply,
      Matrix.mul_apply, Matrix.transpose_apply, ricci, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring
  have hQAR : Q x * A = R * Q x := by
    ext a k
    have he := congrArg (fun M : Tensor => M a i)
      (frameCurvature_transform hg hQ hg' hQ' k j)
    change (Q x * frameCurvature g Q k j x) a i = _ at he
    change (Q x * frameCurvature g Q k j x) a i = _
    rw [he]
    simp only [R, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => by ring
  have hconj := congrArg (fun M : Tensor => (Q x)⁻¹ * M) hQAR
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hQ'] at hconj
  change A.trace = _
  rw [hconj, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ',
    Matrix.mul_one, hR]


def frameMetric (g Q : Metric4) (x : Four) : Tensor := (Q x)ᵀ * g x * Q x

private def connectionAlong (g Q : Metric4) (i : Index) (x : Four) : Tensor :=
  ∑ a, Q x a i • gamma g a x

theorem frameConnection_change {g Q : Metric4} {x : Four} (hQ : IsUnit (Q x).det)
    (i : Index) : Q x * frameConnection g Q i x =
    frameD Q Q i x + connectionAlong g Q i x * Q x := by
  unfold frameConnection frameD connectionAlong coordinateFrameConnection
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv_cancel_left _ _ hQ, smul_add, Finset.sum_add_distrib]

private theorem frameD_mul_at {Q A B : Metric4} {x : Four}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x) (i : Index) :
    frameD Q (fun p => A p * B p) i x = frameD Q A i x * B x + A x * frameD Q B i x := by
  simp only [frameD, matrixD_mul_at hA hB, smul_add, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.sum_add_distrib]

private theorem frameD_transpose (Q A : Metric4) (i : Index) (x : Four) :
    frameD Q (fun p => (A p)ᵀ) i x = (frameD Q A i x)ᵀ := by
  simp only [frameD, matrixD_transpose, Matrix.transpose_sum, Matrix.transpose_smul]

theorem frameMetric_compatible {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 1 g x) (hQs : ContDiffAt ℝ 1 Q x) (hQ : IsUnit (Q x).det)
    (hgc : ∀ a, matrixD g a x = (gamma g a x)ᵀ * g x + g x * gamma g a x)
    (i : Index) :
    frameD Q (frameMetric g Q) i x = (frameConnection g Q i x)ᵀ * frameMetric g Q x +
      frameMetric g Q x * frameConnection g Q i x := by
  have hQt : ContDiffAt ℝ 1 (fun p => (Q p)ᵀ) x :=
    contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp hQs b a
  have hgc' : frameD Q g i x = (connectionAlong g Q i x)ᵀ * g x +
      g x * connectionAlong g Q i x := by
    simp only [frameD, connectionAlong, hgc, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      Finset.sum_add_distrib]
  unfold frameMetric
  rw [frameD_mul_at (hQt.mul hg) hQs, frameD_mul_at hQt hg, frameD_transpose, hgc']
  have hQC := frameConnection_change (g := g) hQ i
  have hQCt := congrArg Matrix.transpose hQC
  simp only [transpose_mul, transpose_add] at hQCt
  let C := frameConnection g Q i x
  change _ = Cᵀ * ((Q x)ᵀ * g x * Q x) + (Q x)ᵀ * g x * Q x * C
  have hleft : Cᵀ * ((Q x)ᵀ * g x * Q x) = ((Cᵀ * (Q x)ᵀ) * g x) * Q x := by
    noncomm_ring
  have hright : (Q x)ᵀ * g x * Q x * C = (Q x)ᵀ * g x * (Q x * C) := by
    noncomm_ring
  rw [hleft, hright, show Cᵀ * (Q x)ᵀ = _ from hQCt, show Q x * C = _ from hQC]
  noncomm_ring

def frameBracketInCoordinates (Q : Metric4) (i j : Index) (x : Four) : Form4 :=
  fun a => frameD Q Q i x a j - frameD Q Q j x a i

def frameBracket (Q : Metric4) (i j : Index) (x : Four) : Form4 :=
  (Q x)⁻¹ *ᵥ frameBracketInCoordinates Q i j x

theorem frameCurvature_components {g Q : Metric4} {x : Four} (hQ : IsUnit (Q x).det)
    (i j : Index) :
    frameCurvature g Q i j x =
      frameD Q (frameConnection g Q j) i x - frameD Q (frameConnection g Q i) j x +
        (frameConnection g Q i x * frameConnection g Q j x -
          frameConnection g Q j x * frameConnection g Q i x) -
        ∑ a, frameBracket Q i j x a • frameConnection g Q a x := by
  have hb : Q x *ᵥ frameBracket Q i j x = frameBracketInCoordinates Q i j x := by
    rw [frameBracket, mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec]
  unfold frameCurvature
  congr 1
  change ∑ a, frameBracketInCoordinates Q i j x a • coordinateFrameConnection g Q a x = _
  rw [← hb]
  simp only [frameConnection, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_comm (Q x b a)]

theorem frameConnection_torsion {g Q : Metric4} {x : Four} (hQ : IsUnit (Q x).det)
    (hgt : ∀ i j a, gamma g i x a j = gamma g j x a i) (i j a : Index) :
    frameConnection g Q i x a j - frameConnection g Q j x a i = frameBracket Q i j x a := by
  let A := frameConnection g Q i x
  let B := frameConnection g Q j x
  have htor (k : Index) : (connectionAlong g Q i x * Q x) k j =
      (connectionAlong g Q j x * Q x) k i := by
    simp only [connectionAlong, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [hgt c b k]
      ring
  have hcols : (Q x) *ᵥ (fun a => A a j - B a i) = frameBracketInCoordinates Q i j x := by
    funext k
    simp only [frameBracketInCoordinates, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    change (Q x * A) k j - (Q x * B) k i = _
    simp only [A, B, frameConnection_change hQ, Matrix.add_apply, htor]
    ring
  have he := congrArg (fun v => (Q x)⁻¹ *ᵥ v) hcols
  rw [mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec] at he
  exact congrFun he a

theorem frameConnection_koszul {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 1 g x) (hQs : ContDiffAt ℝ 1 Q x) (hQ : IsUnit (Q x).det)
    (hgs : (g x).IsSymm)
    (hgc : ∀ a, matrixD g a x = (gamma g a x)ᵀ * g x + g x * gamma g a x)
    (hgt : ∀ i j a, gamma g i x a j = gamma g j x a i) (i j a : Index) :
    2 * (frameMetric g Q x * frameConnection g Q i x) a j =
      frameD Q (frameMetric g Q) i x a j + frameD Q (frameMetric g Q) j x a i -
        frameD Q (frameMetric g Q) a x i j +
        (frameMetric g Q x *ᵥ frameBracket Q i j x) a -
        (frameMetric g Q x *ᵥ frameBracket Q j a x) i +
        (frameMetric g Q x *ᵥ frameBracket Q a i x) j := by
  let M := frameMetric g Q x
  let C := fun i => frameConnection g Q i x
  have hs : M.IsSymm := by
    change ((Q x)ᵀ * g x * Q x)ᵀ = _
    simp only [M, frameMetric, transpose_mul, transpose_transpose, hgs.eq, Matrix.mul_assoc]
  have hc (i a j : Index) : frameD Q (frameMetric g Q) i x a j =
      (M * C i) j a + (M * C i) a j := by
    rw [frameMetric_compatible hg hQs hQ hgc i, Matrix.add_apply]
    change ((C i)ᵀ * M) a j + (M * C i) a j = _
    rw [show (C i)ᵀ * M = (M * C i)ᵀ from by simp only [transpose_mul, hs.eq],
      transpose_apply]
  have ht (i j a : Index) : (M *ᵥ frameBracket Q i j x) a =
      (M * C i) a j - (M * C j) a i := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun b _ => by rw [← frameConnection_torsion hQ hgt i j b]
  rw [hc i a j, hc j a i, hc a i j, ht i j a, ht j a i, ht a i j]
  ring


theorem curvature_metric_skew {g : Metric4} {x : Four} (hg : ContDiffAt ℝ 2 g x)
    (hn : IsUnit (g x).det)
    (hcomp : ∀ i, matrixD g i =ᶠ[𝓝 x] fun p => (gamma g i p)ᵀ * g p + g p * gamma g i p)
    (i j : Index) :
    (curvature (gamma g) i j x)ᵀ * g x + g x * curvature (gamma g) i j x = 0 := by
  let A := gamma g
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by norm_num)
  have hA (i : Index) := connection_smooth_at hg hn i
  have hAt (i : Index) : ContDiffAt ℝ 1 (fun p => (A i p)ᵀ) x :=
    contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp (hA i) b a
  have hc (i : Index) := (hcomp i).eq_of_nhds
  have hd (i j : Index) :
      matrixD (matrixD g j) i x =
        ((matrixD (A j) i x)ᵀ * g x + (A j x)ᵀ * matrixD g i x) +
          (matrixD g i x * A j x + g x * matrixD (A j) i x) := by
    calc
      _ = matrixD (fun p => (A j p)ᵀ * g p + g p * A j p) i x :=
        matrixD_congr_at (hcomp j) i
      _ = _ := by
        rw [matrixD_add_at ((hAt j).mul hg₁) (hg₁.mul (hA j)), matrixD_mul_at (hAt j) hg₁,
          matrixD_mul_at hg₁ (hA j), matrixD_transpose]
  have he : matrixD (matrixD g j) i x - matrixD (matrixD g i) j x = 0 := by
    rw [matrixD_comm_at hg j i, sub_self]
  rw [hd i j, hd j i, hc i, hc j] at he
  change (curvature A i j x)ᵀ * g x + g x * curvature A i j x = 0
  rw [← he]
  unfold curvature
  simp only [transpose_add, transpose_sub, transpose_mul]
  noncomm_ring

theorem frameCurvature_metric_skew {g Q : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hQ : ContDiffAt ℝ 2 Q x)
    (hg' : IsUnit (g x).det) (hQ' : IsUnit (Q x).det)
    (hcomp : ∀ i, matrixD g i =ᶠ[𝓝 x] fun p => (gamma g i p)ᵀ * g p + g p * gamma g i p)
    (i j : Index) :
    (frameCurvature g Q i j x)ᵀ * frameMetric g Q x +
      frameMetric g Q x * frameCurvature g Q i j x = 0 := by
  let C := frameCurvature g Q i j x
  let D := ∑ a, ∑ b, (Q x a i * Q x b j) • curvature (gamma g) a b x
  have hD : Dᵀ * g x + g x * D = 0 := by
    unfold D
    simp only [transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add, curvature_metric_skew hg hg' hcomp,
      smul_zero, Finset.sum_const_zero]
  have hc : Q x * C = D * Q x := frameCurvature_transform hg hQ hg' hQ' i j
  have hct : Cᵀ * (Q x)ᵀ = (Q x)ᵀ * Dᵀ := by
    simpa only [transpose_mul] using congrArg Matrix.transpose hc
  change Cᵀ * ((Q x)ᵀ * g x * Q x) + ((Q x)ᵀ * g x * Q x) * C = 0
  calc
    _ = (Cᵀ * (Q x)ᵀ) * g x * Q x + (Q x)ᵀ * g x * (Q x * C) := by noncomm_ring
    _ = (Q x)ᵀ * (Dᵀ * g x + g x * D) * Q x := by rw [hc, hct]; noncomm_ring
    _ = 0 := by rw [hD, Matrix.mul_zero, Matrix.zero_mul]

theorem curvature_antisymm (B : Index → Metric4) (i j : Index) (x : Four) :
    curvature B i j x = -curvature B j i x := by
  unfold curvature
  abel

theorem frameCurvature_antisymm (g Q : Metric4) (i j : Index) (x : Four) :
    frameCurvature g Q i j x = -frameCurvature g Q j i x := by
  unfold frameCurvature
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

theorem ricci_symmetric_local {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : IsUnit (g x).det)
    (hcomp : ∀ i, matrixD g i =ᶠ[𝓝 x] fun p => (gamma g i p)ᵀ * g p + g p * gamma g i p)
    (ht : ∀ i j a, (fun p => gamma g i p a j) =ᶠ[𝓝 x] fun p => gamma g j p a i) :
    (ricci g x).IsSymm := by
  let A := gamma g
  have hb (i j k a : Index) :
      curvature A i j x a k + curvature A j k x a i + curvature A k i x a j = 0 := by
    have hd (i j k a : Index) : d4 (fun p => A i p a j) k x = d4 (fun p => A j p a i) k x :=
      congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) (ht i j a).fderiv_eq
    have ht' (i j a : Index) : A i x a j = A j x a i := (ht i j a).eq_of_nhds
    simp only [curvature, Matrix.add_apply, Matrix.sub_apply, matrixD_apply,
      Matrix.mul_apply]
    rw [hd j k i a, hd i k j a, hd j i k a]
    have hsum : ∀ b, A i x a b * A j x b k - A j x a b * A i x b k +
        (A j x a b * A k x b i - A k x a b * A j x b i) +
        (A k x a b * A i x b j - A i x a b * A k x b j) = 0 := by
      intro b
      rw [ht' k i b, ht' k j b, ht' i j b]
      ring
    have hs : (∑ b, ((A i x a b * A j x b k - A j x a b * A i x b k) +
        (A j x a b * A k x b i - A k x a b * A j x b i) +
        (A k x a b * A i x b j - A i x a b * A k x b j))) = 0 := by
      simp only [hsum, Finset.sum_const_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    linarith only [hs]
  have htrace (i j : Index) : (curvature A i j x).trace = 0 := by
    let R := curvature A i j x
    have hs : Rᵀ * g x + g x * R = 0 := curvature_metric_skew hg hn hcomp i j
    have he := congrArg (fun M : Tensor => ((g x)⁻¹ * M).trace) hs
    change ((g x)⁻¹ * (Rᵀ * g x + g x * R)).trace = ((g x)⁻¹ * 0).trace at he
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (g x),
      ← Matrix.mul_assoc (g x) (g x)⁻¹ Rᵀ,
      Matrix.mul_nonsing_inv _ hn, Matrix.one_mul, Matrix.trace_transpose,
      Matrix.nonsing_inv_mul_cancel_left _ _ hn, Matrix.mul_zero, Matrix.trace_zero] at he
    linarith only [he]
  ext i j
  change (∑ a, riemann g x a j a i) = (∑ a, riemann g x a i a j)
  simp only [← curvature_apply]
  change (∑ a, curvature A a i x a j) = (∑ a, curvature A a j x a i)
  have he : (∑ a, (curvature A a i x a j + curvature A i j x a a + curvature A j a x a i)) = 0 := by
    simp only [hb, Finset.sum_const_zero]
  have hAnti (a : Index) : curvature A j a x a i = -curvature A a j x a i :=
    congrArg (fun M : Tensor => M a i) (curvature_antisymm A j a x)
  simp only [Finset.sum_add_distrib, hAnti, Finset.sum_neg_distrib] at he
  change _ + (curvature A i j x).trace + _ = 0 at he
  rw [htrace] at he
  linarith only [he]

end QG.Scalar.Geometry.ADM
