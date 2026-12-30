import QG.Scalar.Geometry.Spacetime.IsometryConnection

/-! The tangent map of an open Lorentz isometry transports the geodesic spray. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

private theorem at4_clm_apply (L : Four →L[ℝ] Four) (v : Four) :
    at4 (L v) = matrixOf L *ᵥ at4 v := by
  funext a
  rw [linear_expansion L v, ← coordinate_apply, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, matrixOf_apply, coordinate_apply, mul_comm]

private theorem at4_injective : Function.Injective at4 := by
  intro v w h
  rw [← unit_expansion v, ← unit_expansion w, h]

private theorem matrixOf_fderiv_fderiv {u : Four → Four} {p : Four}
    (h : DifferentiableAt ℝ (fderiv ℝ u) p) (v : Four) :
    matrixOf (fderiv ℝ (fderiv ℝ u) p v) = ∑ i, at4 v i • matrixD (jacobian u) i p := by
  ext a b
  have hd (i : Index) : matrixD (jacobian u) i p a b =
      coordinate a (fderiv ℝ (fderiv ℝ u) p (unit4 i) (unit4 b)) := by
    have hl : HasFDerivAt (fun x => (fderiv ℝ u x) (unit4 b))
        ((ContinuousLinearMap.apply ℝ Four (unit4 b)).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
      exact (ContinuousLinearMap.apply ℝ Four (unit4 b)).hasFDerivAt.comp p h.hasFDerivAt
    have ha := ((coordinate a).hasFDerivAt.comp p hl).fderiv
    change fderiv ℝ (fun x => at4 (fderiv ℝ u x (unit4 b)) a) p (unit4 i) = _
    simp_rw [← coordinate_apply]
    exact DFunLike.congr_fun ha (unit4 i)
  simp only [matrixOf_apply, Matrix.sum_apply, Matrix.smul_apply, hd, smul_eq_mul,
    ← coordinate_apply]
  rw [linear_expansion (fderiv ℝ (fderiv ℝ u) p) v]
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
    smul_eq_mul, coordinate_apply]

private theorem gammaAlong_pull (u : Four → Four) (g : Metric4) (p v : Four) :
    (∑ i, at4 v i • pullGamma u g i p) = gammaAlong g (u p) (fderiv ℝ u p v) := by
  have hcoord (a : Index) : at4 (fderiv ℝ u p v) a = ∑ i, at4 v i * jacobian u p a i := by
    simp only [at4_clm_apply, jacobian, mulVec, dotProduct, mul_comm]
  simp only [pullGamma, gammaAlong, Finset.smul_sum, smul_smul, hcoord]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

private theorem connectionAlong_transport {A B : Wait} (F : OpenComparison A B)
    (hA : ∀ p ∈ F.source, (A.metric p).det ≠ 0)
    (hB : ∀ q ∈ F.target, (B.metric q).det ≠ 0)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    (hBg : ∀ i j, ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target)
    {p : Four} (hp : p ∈ F.source) (v : Four)
    (hD : DifferentiableAt ℝ (fderiv ℝ F.toFun) p) :
    fderiv ℝ F.toFun p (connectionAlong A.metric p v v) =
      fderiv ℝ (fderiv ℝ F.toFun) p v v +
        connectionAlong B.metric (F.toFun p) (fderiv ℝ F.toFun p v) (fderiv ℝ F.toFun p v) := by
  let J := jacobian F.toFun p
  have hTrans : J * gammaAlong A.metric p v = matrixOf (fderiv ℝ (fderiv ℝ F.toFun) p v) +
      gammaAlong B.metric (F.toFun p) (fderiv ℝ F.toFun p v) * J := by
    change J * (∑ i, at4 v i • gamma A.metric i p) = _
    have hLaw (i : Index) : J * gamma A.metric i p = _ :=
      OpenComparison.connection_at F hA hB hBs hBg hp i
    simp only [Matrix.mul_sum, Matrix.mul_smul, hLaw, smul_add, Finset.sum_add_distrib]
    simp_rw [← Matrix.smul_mul, ← Matrix.sum_mul, gammaAlong_pull, matrixOf_fderiv_fderiv hD v]
    rfl
  apply at4_injective
  have hAdd (a b : Four) : at4 (a + b) = at4 a + at4 b := by
    funext i
    simp only [Pi.add_apply, ← coordinate_apply, map_add]
  have hConn (g : Metric4) (x y z : Four) : at4 (connectionAlong g x y z) = gammaAlong g x y *ᵥ at4 z :=
    funext (connectionAlong_at4 g x y z)
  simp only [hAdd, at4_clm_apply, hConn]
  rw [show matrixOf (fderiv ℝ F.toFun p) = J from rfl, mulVec_mulVec, hTrans, add_mulVec,
    ← mulVec_mulVec]

/-- The tangent lift of a spacetime comparison sends solutions of the source
geodesic equation to solutions of the target equation on its open domain. -/
theorem OpenComparison.transport_geodesicSpray {A B : Wait} (F : OpenComparison A B)
    (hA : ∀ p ∈ F.source, (A.metric p).det ≠ 0)
    (hB : ∀ q ∈ F.target, (B.metric q).det ≠ 0)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    (hBg : ∀ i j, ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target)
    {Z : ℝ → Four × Four} {t : ℝ} (hp : (Z t).1 ∈ F.source)
    (hZ : HasDerivAt Z (geodesicSpray A.metric (Z t)) t) :
    HasDerivAt (fun s => (F.toFun (Z s).1, fderiv ℝ F.toFun (Z s).1 (Z s).2))
      (geodesicSpray B.metric (F.toFun (Z t).1, fderiv ℝ F.toFun (Z t).1 (Z t).2)) t := by
  let p := (Z t).1
  let v := (Z t).2
  let D := fderiv ℝ F.toFun
  let D' := fderiv ℝ D p
  have hF := ((F.smooth 2).1 p hp).contDiffAt (F.source_open.mem_nhds hp)
  have hDD : DifferentiableAt ℝ D p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hpos : HasDerivAt (fun s => (Z s).1) v t := hZ.fst
  have hvel : HasDerivAt (fun s => (Z s).2) (-connectionAlong A.metric p v v) t := hZ.snd
  have hdF : HasDerivAt (fun s => F.toFun (Z s).1) (D p v) t :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hpos
  have hdD : HasDerivAt (fun s => D (Z s).1) (D' v) t :=
    hDD.hasFDerivAt.comp_hasDerivAt t hpos
  have he : D' v v + D p (-connectionAlong A.metric p v v) =
      -connectionAlong B.metric (F.toFun p) (D p v) (D p v) := by
    rw [map_neg, connectionAlong_transport F hA hB hBs hBg hp v hDD]
    abel
  exact hdF.prodMk (he ▸ hdD.clm_apply hvel)

end QG.Scalar.Geometry
