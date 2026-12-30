import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The divergence of the Cartesian spatial Komar field along a time graph. -/

noncomputable section

open Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The ADM graph density, with the normal covector having time component one. -/
def seedKomarGraphDensity (f : Function3) (j : Index → Function4) (x : Space3) : ℝ :=
  j 0 (f x,x) - ∑ i : Axis, partialD f i x * j i.succ (f x,x)

/-- The spatial components of the skew density after contraction with the graph normal. -/
def seedKomarGraphVector (f : Function3) (K : Index → Index → Function4) : Vector3 :=
  fun i x => K 0 i.succ (f x,x) - ∑ j : Axis, partialD f j x * K j.succ i.succ (f x,x)

private theorem seedKomar_sum_symm_skew (A B : Axis → Axis → ℝ)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = -B j i) :
    (∑ i, ∑ j, A i j * B i j) = 0 := by
  have h : (∑ i, ∑ j, A i j * B i j) = -(∑ i, ∑ j, A i j * B i j) := by
    calc
      (∑ i, ∑ j, A i j * B i j) = ∑ i, ∑ j, A j i * B j i := Finset.sum_comm
      _ = -(∑ i, ∑ j, A i j * B i j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hA j i, hB j i, mul_neg]
  linarith

/-- The graph vector is continuously differentiable on the open graph domain. -/
theorem seedKomarGraphVector_contDiffOn {S : Set Four} {O : Set Space3} (hO : IsOpen O)
    {f : Function3} (hf : ContDiffOn ℝ 2 f O) (hmap : MapsTo (fun x => (f x,x)) O S)
    {K : Index → Index → Function4} (hK : ∀ a b, ContDiffOn ℝ 1 (K a b) S)
    (i : Axis) : ContDiffOn ℝ 1 (seedKomarGraphVector f K i) O := by
  have hPath : ContDiffOn ℝ 1 (fun x : Space3 => (f x,x)) O :=
    (hf.of_le (by norm_num)).prodMk contDiffOn_id
  have hF (j : Axis) : ContDiffOn ℝ 1 (partialD f j) O :=
    (hf.fderiv_of_isOpen hO (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffOn_const
  exact ((hK 0 i.succ).comp hPath hmap).sub
    (ContDiffOn.sum fun j _ => (hF j).mul ((hK j.succ i.succ).comp hPath hmap))

/-- In the original Cartesian coordinates, contracting the spacetime divergence of a skew
field with the graph conormal gives the ordinary divergence of the graph vector. -/
theorem seedKomarGraph_divergence {f : Function3} {K : Index → Index → Function4}
    {x : Space3} (hf : ContDiffAt ℝ 2 f x)
    (hK : ∀ a b, DifferentiableAt ℝ (K a b) (f x,x))
    (hSkew : ∀ a b p, K a b p = -K b a p) :
    QG.Geometry.divergence (seedKomarGraphVector f K) x =
      seedKomarGraphDensity f (fun a p => ∑ b, d4 (K a b) b p) x := by
  let p := (f x,x)
  let w (i : Axis) := partialD f i x
  let Hess (i j : Axis) := partialD (partialD f j) i x
  let path (y : Space3) := (f y,y)
  have hf' := hf.differentiableAt (by norm_num)
  have hpath : HasFDerivAt path ((fderiv ℝ f x).prod (ContinuousLinearMap.id ℝ Space3)) x :=
    hf'.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have hK' (a b : Index) : DifferentiableAt ℝ (K a b) (path x) := hK a b
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHess (i j : Axis) : Hess i j = Hess j i := by
    have hRow (l : Axis) : HasFDerivAt (partialD f l)
        ((ContinuousLinearMap.apply ℝ ℝ (axis l)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (axis l)).hasFDerivAt.comp x hD.hasFDerivAt
    change fderiv ℝ (partialD f j) x (axis i) = fderiv ℝ (partialD f i) x (axis j)
    rw [(hRow j).fderiv, (hRow i).fderiv]
    exact (hf.isSymmSndFDerivAt (by simp)).eq (axis i) (axis j)
  have hGraph (a b : Index) (i : Axis) :
      partialD (K a b ∘ path) i x = d4 (K a b) i.succ p + w i * d4 (K a b) 0 p := by
    change (fderiv ℝ (K a b ∘ path) x) (axis i) = _
    rw [((hK' a b).hasFDerivAt.comp x hpath).fderiv]
    change (fderiv ℝ (K a b) p) (w i,axis i) = _
    have he : (w i,axis i) = unit4 i.succ + w i • unit4 0 := by
      simp [unit4]
    rw [he, map_add, map_smul, smul_eq_mul]
    rfl
  have hPart (i : Axis) :
      partialD (seedKomarGraphVector f K i) i x =
        (d4 (K 0 i.succ) i.succ p + w i * d4 (K 0 i.succ) 0 p) -
        ∑ j : Axis, (Hess i j * K j.succ i.succ p +
          (w j * d4 (K j.succ i.succ) i.succ p + (w i * w j) * d4 (K j.succ i.succ) 0 p)) := by
    have hDiffer (a b : Index) : DifferentiableAt ℝ (K a b ∘ path) x :=
      (hK' a b).comp x hpath.differentiableAt
    have hRows (j : Axis) : DifferentiableAt ℝ (partialD f j) x :=
      (ContinuousLinearMap.apply ℝ ℝ (axis j)).differentiableAt.comp x hD
    have hProd (j : Axis) := (hRows j).hasFDerivAt.mul (hDiffer j.succ i.succ).hasFDerivAt
    have hSum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hProd j
    have hEq := ((hDiffer 0 i.succ).hasFDerivAt.sub hSum).fderiv
    change fderiv ℝ (K 0 i.succ ∘ path -
      fun y => ∑ j : Axis, (partialD f j * K j.succ i.succ ∘ path) y) x (axis i) = _
    rw [hEq]
    simp only [sub_apply, sum_apply]
    rw [show fderiv ℝ (K 0 i.succ ∘ path) x (axis i) = _ from hGraph 0 i.succ i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show fderiv ℝ (K j.succ i.succ ∘ path) x (axis i) = _ from hGraph j.succ i.succ i]
    change w j * (_ + _) + K j.succ i.succ p * Hess i j = _
    ring
  have hSkewD (a b k : Index) : d4 (K a b) k p = -d4 (K b a) k p := by
    have h : K a b = -(K b a) := funext (hSkew a b)
    rw [d4, h, fderiv_neg]
    rfl
  have hDiag : d4 (K 0 0) 0 p = 0 := by linarith only [hSkewD 0 0 0]
  have hH : (∑ i, ∑ j, Hess i j * K j.succ i.succ p) = 0 :=
    seedKomar_sum_symm_skew Hess (fun i j => K j.succ i.succ p) hHess
      (fun i j => hSkew j.succ i.succ p)
  have hT : (∑ i, ∑ j, (w i * w j) * d4 (K j.succ i.succ) 0 p) = 0 :=
    seedKomar_sum_symm_skew (fun i j => w i * w j) (fun i j => d4 (K j.succ i.succ) 0 p)
      (fun i j => mul_comm _ _) (fun i j => hSkewD j.succ i.succ 0)
  have hSpace : (∑ i : Axis, ∑ j : Axis, w j * d4 (K j.succ i.succ) i.succ p) =
      ∑ j : Axis, w j * ∑ i : Axis, d4 (K j.succ i.succ) i.succ p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hTime : (∑ i, w i * d4 (K 0 i.succ) 0 p) =
      -(∑ i, w i * d4 (K i.succ 0) 0 p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hSkewD 0 i.succ 0, mul_neg]
  unfold QG.Geometry.divergence seedKomarGraphDensity
  change (∑ i : Axis, partialD (seedKomarGraphVector f K i) i x) =
    (∑ b, d4 (K 0 b) b p) - ∑ i : Axis, w i * ∑ b, d4 (K i.succ b) b p
  have hExpand (a : Index) : (∑ b, d4 (K a b) b p) =
      d4 (K a 0) 0 p + ∑ b : Axis, d4 (K a b.succ) b.succ p := Fin.sum_univ_succ _
  simp_rw [hPart, hExpand,
    hDiag, zero_add, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hH, hT, hSpace, hTime]
  ring

end QG.Scalar.Laboratory
