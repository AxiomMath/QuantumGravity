import QG.Geometry.Hamiltonian.HamiltonianVariation

/-! Parameter regularity of the compact Hamiltonian difference. The
varied fields need only their first spatial jets in this difference. -/

noncomputable section
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian Matrix

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1000000

private theorem matrix_det_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} {h : E → Mat3}
    (hh : ∀ i j, ContDiffAt ℝ n (fun y => h y i j) x) :
    ContDiffAt ℝ n (fun y => (h y).det) x := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod (s : Finset Axis) : ContDiffAt ℝ n (fun y => ∏ i ∈ s, h y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hh (σ i) i).mul ih
  exact hprod Finset.univ

private theorem matrix_inverse_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} {h : E → Mat3}
    (hh : ∀ i j, ContDiffAt ℝ n (fun y => h y i j) x)
    (hp : (h x).det ≠ 0) (i j : Axis) :
    ContDiffAt ℝ n (fun y => (h y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((matrix_det_at hh).inv hp).mul (matrix_det_at ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hh a b

private def spatialInclusion : Space3 →L[ℝ] (ℝ × Space3) :=
  (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)

private theorem spatialPartial_joint {f : ℝ → Function3}
    (hf : ContDiff ℝ 2 (fun p : ℝ × Space3 => f p.1 p.2)) (i : Axis) :
    ContDiff ℝ 1 (fun p : ℝ × Space3 => partialD (f p.1) i p.2) := by
  have he (p : ℝ × Space3) :
      partialD (f p.1) i p.2 =
        fderiv ℝ (fun q : ℝ × Space3 => f q.1 q.2) p (spatialInclusion (axis i)) := by
    let F := fun q : ℝ × Space3 => f q.1 q.2
    have hF : HasFDerivAt F (fderiv ℝ F p) (p.1,p.2) :=
      (hf.differentiable (by norm_num) p).hasFDerivAt
    have hin : HasFDerivAt (fun x : Space3 => (p.1,x)) spatialInclusion p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hD : HasFDerivAt (fun x : Space3 => F (p.1,x))
        ((fderiv ℝ F p).comp spatialInclusion) p.2 := hF.comp p.2 hin
    exact congrFun (congrArg (fun L : Space3 →L[ℝ] ℝ => ⇑L) hD.fderiv) (axis i)
  simp_rw [he]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem regularMetric_of_posDef {h : Metric3} (hh : MatSmooth 2 h)
    (hpos : ∀ x, (h x).PosDef) : RegularMetric h := by
  refine ⟨hh, fun x => Matrix.isHermitian_iff_isSymm.mp (hpos x).1, fun x => (hpos x).det_pos, ?_⟩
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (matrix_det_at fun i j => ((hh i j).of_le (by norm_num)).contDiffAt).sqrt (hpos x).det_pos.ne'

/-- The metric, momentum and scalar fields are smooth jointly in the
parameter and spatial variables. -/
structure HamiltonianFamily (c : Constants) (z : ℝ → Fields) (p : ℝ → Potentials) : Prop where
  metric (i j : Axis) :
    ContDiff ℝ 2 (fun u : ℝ × Space3 => (z u.1).metric c (p u.1) u.2 i j)
  momentum (i j : Axis) :
    ContDiff ℝ 1 (fun u : ℝ × Space3 => (z u.1).momentum c (p u.1) u.2 i j)
  scalar : ContDiff ℝ 2 (fun u : ℝ × Space3 => (z u.1).phi u.2)
  scalarMomentum : ContDiff ℝ 1 (fun u : ℝ × Space3 => (z u.1).pi u.2)

namespace HamiltonianFamily
variable {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
  (H : HamiltonianFamily c z p)

include H in
theorem metric_gradient (k i j : Axis) :
    ContDiff ℝ 1 (fun u : ℝ × Space3 => entryD ((z u.1).metric c (p u.1)) k i j u.2) :=
  spatialPartial_joint (f := fun t x => (z t).metric c (p t) x i j) (H.metric i j) k

include H in
theorem scalar_gradient (k : Axis) :
    ContDiff ℝ 1 (fun u : ℝ × Space3 => partialD (z u.1).phi k u.2) :=
  spatialPartial_joint (f := fun t => (z t).phi) H.scalar k

include H in
theorem det_smooth : ContDiff ℝ 1 (fun u : ℝ × Space3 => ((z u.1).metric c (p u.1) u.2).det) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    matrix_det_at fun i j => ((H.metric i j).of_le (by norm_num)).contDiffAt

include H in
theorem connection_smooth {u : ℝ × Space3}
    (hp : 0 < ((z u.1).metric c (p u.1) u.2).det) (a i j : Axis) :
    ContDiffAt ℝ 1 (fun q : ℝ × Space3 => gamma3 ((z q.1).metric c (p q.1)) q.2 a i j) u := by
  unfold gamma3
  refine (ContDiffAt.sum fun b _ => (matrix_inverse_at
    (h := fun q : ℝ × Space3 => (z q.1).metric c (p q.1) q.2)
    (fun i j => ((H.metric i j).of_le (by norm_num)).contDiffAt) hp.ne' a b).mul ?_).div_const _
  exact (((H.metric_gradient i b j).add (H.metric_gradient j b i)).sub
    (H.metric_gradient b i j)).contDiffAt

include H in
theorem metric_lie_smooth {V : Vector3} (hV : ∀ i, ContDiff ℝ 2 (V i))
    (i j : Axis) :
    ContDiff ℝ 1 (fun u : ℝ × Space3 => metricLie ((z u.1).metric c (p u.1)) V u.2 i j) := by
  simp only [metricLie, Matrix.of_apply, lieMetric]
  have hv (k : Axis) : ContDiff ℝ 1 (fun u : ℝ × Space3 => V k u.2) :=
    ((hV k).of_le (by norm_num)).comp contDiff_snd
  have hD (k l : Axis) : ContDiff ℝ 1 (fun u : ℝ × Space3 => partialD (V k) l u.2) :=
    (partialD_smooth (m := 1) (hV k) l).comp contDiff_snd
  exact ContDiff.sum fun k _ => (((hv k).mul (H.metric_gradient k i j)).add
    (((H.metric k j).of_le (by norm_num)).mul (hD k i))).add
    (((H.metric i k).of_le (by norm_num)).mul (hD k j))

include H in
theorem curve_at {V : Vector3} (hV : ∀ i, ContDiff ℝ 2 (V i)) {x : Space3}
    (hp : 0 < ((z 0).metric c (p 0) x).det) :
    CurveAt c z p V x := by
  have hin : ContDiff ℝ 1 (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
  have hd {f : ℝ × Space3 → ℝ} (hf : ContDiffAt ℝ 1 f ((0 : ℝ),x)) :
      DifferentiableAt ℝ (fun t : ℝ => f (t,x)) 0 :=
    (hf.comp 0 hin.contDiffAt).differentiableAt_one
  constructor
  · intro i j
    change HasDerivAt _ (deriv (fun t => (z t).metric c (p t) x i j) 0) 0
    exact (hd (f := fun u => (z u.1).metric c (p u.1) u.2 i j)
      (((H.metric i j).of_le (by norm_num)).contDiffAt)).hasDerivAt
  · intro i j
    change HasDerivAt _ (deriv (fun t => (z t).momentum c (p t) x i j) 0) 0
    exact (hd (f := fun u => (z u.1).momentum c (p u.1) u.2 i j)
      (H.momentum i j).contDiffAt).hasDerivAt
  · change HasDerivAt _ (deriv (fun t => (z t).phi x) 0) 0
    exact (hd (f := fun u => (z u.1).phi u.2) ((H.scalar.of_le (by norm_num)).contDiffAt)).hasDerivAt
  · change HasDerivAt _ (deriv (fun t => (z t).pi x) 0) 0
    exact (hd (f := fun u => (z u.1).pi u.2) H.scalarMomentum.contDiffAt).hasDerivAt
  · intro i
    exact hd (f := fun u => partialD (z u.1).phi i u.2) (H.scalar_gradient i).contDiffAt
  · intro a i j
    exact hd (f := fun u => gamma3 ((z u.1).metric c (p u.1)) u.2 a i j)
      (H.connection_smooth (u := (0,x)) hp a i j)
  · intro i j
    exact hd (f := fun u => metricLie ((z u.1).metric c (p u.1)) V u.2 i j)
      (H.metric_lie_smooth hV i j).contDiffAt

private theorem ricci_smooth {g : Metric3} (hg : MatSmooth 3 g)
    (hp : ∀ x, 0 < (g x).det) (i j : Axis) :
    ContDiff ℝ 1 (fun x => ricci3 g x i j) := by
  have hΓ (a b c : Axis) : ContDiff ℝ 2 (fun x => gamma3 g x a b c) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    unfold gamma3
    refine (ContDiffAt.sum fun k _ => (matrix_inverse_at
      (fun i j => ((hg i j).of_le (by norm_num)).contDiffAt) (hp x).ne' a k).mul ?_).div_const _
    exact (((partialD_smooth (m := 2) (hg k c) b).add
      (partialD_smooth (m := 2) (hg k b) c)).sub
      (partialD_smooth (m := 2) (hg b c) k)).contDiffAt
  unfold ricci3
  exact ContDiff.sum fun k _ => (((partialD_smooth (m := 1) (hΓ k i j) k).sub
    (partialD_smooth (m := 1) (hΓ k i k) j)).add
    (ContDiff.sum fun l _ => (((hΓ k k l).mul (hΓ l i j)).sub
      ((hΓ k j l).mul (hΓ l i k))).of_le (by norm_num)))

private theorem dot_smooth_at {u : ℝ × Space3} {A B : (ℝ × Space3) → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun w => A w i j) u)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun w => B w i j) u) :
    ContDiffAt ℝ 1 (fun w => dot3 (A w) (B w)) u :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hA i j).mul (hB i j)

private theorem mul_smooth_at {u : ℝ × Space3} {A B : (ℝ × Space3) → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun w => A w i j) u)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun w => B w i j) u) (i j : Axis) :
    ContDiffAt ℝ 1 (fun w => (A w * B w) i j) u :=
  by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hA i k).mul (hB k j)

include H in
theorem kinetic_smooth {u : ℝ × Space3}
    (hp : 0 < ((z u.1).metric c (p u.1) u.2).det) :
    ContDiffAt ℝ 1 (fun w : ℝ × Space3 => (z w.1).kinetic c (p w.1) w.2) u := by
  let g := fun w : ℝ × Space3 => (z w.1).metric c (p w.1) w.2
  let P := fun w : ℝ × Space3 => (z w.1).momentum c (p w.1) w.2
  let v := fun w : ℝ × Space3 => Real.sqrt (g w).det
  have hg (i j : Axis) : ContDiffAt ℝ 1 (fun w => g w i j) u :=
    ((H.metric i j).of_le (by norm_num)).contDiffAt
  have hP (i j : Axis) : ContDiffAt ℝ 1 (fun w => P w i j) u :=
    (H.momentum i j).contDiffAt
  have hvol : ContDiffAt ℝ 1 v u := (matrix_det_at hg).sqrt hp.ne'
  have hv : v u ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hi (i j : Axis) := matrix_inverse_at hg hp.ne' i j
  have hd (i : Axis) := (H.scalar_gradient i).contDiffAt (x := u)
  have hpp := H.scalarMomentum.contDiffAt (x := u)
  have hgrav : ContDiffAt ℝ 1 (fun w => c.gamma / v w *
      (dot3 (P w) (g w * P w * g w) - (dot3 (g w) (P w)) ^ 2 / 2)) u := by
    refine (contDiffAt_const.div hvol hv).mul
      ((dot_smooth_at hP (mul_smooth_at (mul_smooth_at hg hP) hg)).sub
        (((dot_smooth_at hg hP).pow 2).div_const 2))
  have hgrad : ContDiffAt ℝ 1 (fun w => v w / 2 *
      (∑ i, ∑ j, (g w)⁻¹ i j * partialD (z w.1).phi i w.2 * partialD (z w.1).phi j w.2)) u :=
    (hvol.div_const 2).mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hi i j).mul (hd i)).mul (hd j))
  have hm := (hpp.pow 2).div (contDiffAt_const.mul hvol) (mul_ne_zero two_ne_zero hv)
  exact (hgrav.add hm).add hgrad

/-- When the matter slots are fixed, the boundary-subtracted Hamiltonian
difference is jointly continuously differentiable wherever the varied metric
is positive. Only background curvature and first jets of the varied metric enter. -/
theorem fixedMatter_difference_smooth
    (H₀ : HamiltonianFamily c z p)
    (hφ : ∀ t, (z t).phi = (z 0).phi) (hπ : ∀ t, (z t).pi = (z 0).pi)
    (hmetric : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (G : RegularState c (z 0) (p 0)) {N : Function3} {V : Vector3}
    (hN : ContDiff ℝ 3 N) (hV : ∀ i, ContDiff ℝ 2 (V i)) {u : ℝ × Space3}
    (hp : 0 < ((z u.1).metric c (p u.1) u.2).det) :
    ContDiffAt ℝ 1 (fun w : ℝ × Space3 => difference c (z w.1) (z 0) (p w.1) (p 0) N V w.2) u := by
  let g := (z 0).metric c (p 0)
  let h := fun t => (z t).metric c (p t)
  let Q := (z 0).momentum c (p 0)
  let P := fun t => (z t).momentum c (p t)
  have hsnd {f : Function3} (hf : ContDiff ℝ 1 f) :
      ContDiffAt ℝ 1 (fun w : ℝ × Space3 => f w.2) u := (hf.comp contDiff_snd).contDiffAt
  have hn := hsnd (hN.of_le (by norm_num))
  have hh (i j : Axis) : ContDiffAt ℝ 1 (fun w : ℝ × Space3 => h w.1 w.2 i j) u :=
    ((H₀.metric i j).of_le (by norm_num)).contDiffAt
  have hg (i j : Axis) := hsnd (f := fun x => g x i j) ((hmetric i j).of_le (by norm_num))
  have hv (i j : Axis) : ContDiffAt ℝ 1 (fun w : ℝ × Space3 => densInv (h w.1) w.2 i j) u :=
    ((matrix_det_at hh).sqrt hp.ne').mul (matrix_inverse_at hh hp.ne' i j)
  have hgV (i j : Axis) := hsnd (f := fun x => densInv g x i j) (densInv_smooth G.metric.smooth G.metric.pos i j)
  have hΓg (a i j : Axis) : ContDiff ℝ 1 (fun x => gamma3 g x a i j) :=
    christ_smooth G.metric.smooth G.metric.pos i a j
  have hΓ (a i j : Axis) :
      ContDiffAt ℝ 1 (fun w : ℝ × Space3 => CurvatureChange.connection (h w.1) g w.2 a i j) u :=
    (H₀.connection_smooth hp a i j).sub (hsnd (hΓg a i j))
  have hR (i j : Axis) := hsnd (f := fun x => ricci3 g x i j) (ricci_smooth hmetric G.metric.pos i j)
  have hcurv : ContDiffAt ℝ 1 (fun w : ℝ × Space3 => shiftCurv (h w.1) g w.2) u := by
    unfold shiftCurv
    refine (dot_smooth_at (fun i j => (hv i j).sub (hgV i j))
      (fun i j => hR i j)).add ?_
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hv i j).mul
      (ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
        (((hΓ k j l).mul (hΓ l i k)).sub ((hΓ k k l).mul (hΓ l i j))))
  have hratio : ContDiffAt ℝ 1 (fun w : ℝ × Space3 => CurvatureChange.ratio (h w.1) g w.2) u :=
    ((matrix_det_at hh).sqrt hp.ne').div (hsnd G.metric.volume) (Real.sqrt_pos.mpr (G.metric.pos u.2)).ne'
  have hT (i j : Axis) : ContDiffAt ℝ 1
      (fun w : ℝ × Space3 => CurvatureChange.lapseTensor (h w.1) g w.2 i j) u :=
    ((hv i j).sub (hgV i j)).add ((hratio.sub contDiffAt_const).mul (hgV i j))
  have hN₁ (i : Axis) := partialD_smooth (m := 2) hN i
  have hHess (i j : Axis) : ContDiffAt ℝ 1
      (fun w : ℝ × Space3 => CurvatureChange.hessian g N w.2 i j) u :=
    hsnd ((partialD_smooth (m := 1) (hN₁ j) i).sub (ContDiff.sum fun a _ =>
      (hΓg a i j).mul ((hN₁ a).of_le (by norm_num))))
  have hTrace (k : Axis) : ContDiffAt ℝ 1
      (fun w : ℝ × Space3 => CurvatureChange.traceTerm (h w.1) g k w.2) u :=
    ContDiffAt.sum fun i _ => ((hv i k).sub (hratio.mul (hgV i k))).mul
      (ContDiffAt.sum fun j _ => hΓ j i j)
  have hLapse : ContDiffAt ℝ 1
      (fun w : ℝ × Space3 => CurvatureChange.difference (h w.1) g N w.2) u :=
    ((hn.mul hcurv).sub (dot_smooth_at hT hHess)).add
      (ContDiffAt.sum fun k _ => (hTrace k).mul (hsnd ((hN₁ k).of_le (by norm_num))))
  have hShiftMetric := dot_smooth_at
    (A := fun w => metricLie (h w.1) V w.2) (B := fun w => P w.1 w.2 - Q w.2)
    (fun i j => (H₀.metric_lie_smooth hV i j).contDiffAt)
    (fun i j => (H₀.momentum i j).contDiffAt.sub (hsnd ((hP i j).of_le (by norm_num))))
  have hLieP (i j : Axis) : ContDiff ℝ 1 (fun x => momentumLie Q V x i j) := by
    simp only [momentumLie, Matrix.of_apply]
    exact ContDiff.sum fun k _ =>
      (((((hV k).of_le (by norm_num)).mul (partialD_smooth (m := 1) (hP i j) k)).add
        ((partialD_smooth (m := 1) (hV k) k).mul ((hP i j).of_le (by norm_num)))).sub
          (((hP k j).of_le (by norm_num)).mul (partialD_smooth (m := 1) (hV i) k))).sub
            (((hP i k).of_le (by norm_num)).mul (partialD_smooth (m := 1) (hV j) k))
  have hShiftMomentum := dot_smooth_at
    (A := fun w => momentumLie Q V w.2) (B := fun w => h w.1 w.2 - g w.2)
    (fun i j => hsnd (hLieP i j)) (fun i j => (hh i j).sub (hg i j))
  have hk₀ : ContDiffAt ℝ 1 (fun w : ℝ × Space3 => (z 0).kinetic c (p 0) w.2) u := by
    have ht := H₀.kinetic_smooth (u := (0,u.2)) (G.metric.pos u.2)
    exact ht.comp u (contDiffAt_const.prodMk contDiff_snd.contDiffAt)
  have hd := (((hn.mul ((H₀.kinetic_smooth hp).sub hk₀)).sub (hLapse.div_const c.gamma)).add
    hShiftMetric).sub hShiftMomentum
  simpa only [difference, scalarTerm, advection, h, g, Q, P, hφ, hπ, sub_self, add_zero] using hd

theorem potential_difference_smooth {z₀ : Fields}
    (H₀ : HamiltonianFamily c (fun _ => z₀) p)
    (hmetric : MatSmooth 3 (z₀.metric c (p 0))) (hP : MatSmooth 2 (z₀.momentum c (p 0)))
    (G : RegularState c z₀ (p 0)) {N : Function3} {V : Vector3}
    (hN : ContDiff ℝ 3 N) (hV : ∀ i, ContDiff ℝ 2 (V i)) {u : ℝ × Space3}
    (hp : 0 < (z₀.metric c (p u.1) u.2).det) :
    ContDiffAt ℝ 1 (fun w : ℝ × Space3 => difference c z₀ z₀ (p w.1) (p 0) N V w.2) u :=
  H₀.fixedMatter_difference_smooth (fun _ => rfl) (fun _ => rfl) hmetric hP G hN hV hp

end HamiltonianFamily
end QG.Scalar.Geometry
