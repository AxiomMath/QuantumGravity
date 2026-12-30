import QG.Scalar.Geometry.Dirichlet.HamiltonianJet

/-! Joint parameter and spatial regularity of the actual ADM residuals. -/

noncomputable section
open Filter Matrix
open scoped Topology ContDiff
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.SpatialSimilarity

set_option maxHeartbeats 700000

private def spatialInclusion' : Space3 →L[ℝ] ScalarModel.Four :=
  (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)

private theorem spatialPartial_at {f : ℝ → Function3} {u : ScalarModel.Four} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (fun q : ScalarModel.Four => f q.1 q.2) u) (i : Axis) :
    ContDiffAt ℝ n (fun q : ScalarModel.Four => partialD (f q.1) i q.2) u := by
  let G : ScalarModel.Four → ℝ := fun q => f q.1 q.2
  have hG : ContDiffAt ℝ (n + 1 : ℕ) G u := hf
  have hder : ContDiffAt ℝ n (fun q => fderiv ℝ G q (spatialInclusion' (axis i))) u :=
    (hG.fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [hG.eventually (by simp)] with q hq
  have hin : HasFDerivAt (fun x : Space3 => (q.1,x)) spatialInclusion' q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hq' : HasFDerivAt G (fderiv ℝ G q) (q.1,q.2) := (hq.differentiableAt (by simp)).hasFDerivAt
  have hg := hq'.comp q.2 hin
  exact congrFun (congrArg (fun L : Space3 →L[ℝ] ℝ => ⇑L) hg.fderiv) (axis i)

private theorem joint_det_at {g : ScalarModel.Four → Mat3} {u : ScalarModel.Four} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffAt ℝ n (fun a => g a i j) u) :
    ContDiffAt ℝ n (fun a => (g a).det) u := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod (s : Finset Axis) : ContDiffAt ℝ n (fun a => ∏ j ∈ s, g a (σ j) j) u := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (hg (σ j) j).mul ih
  exact hprod Finset.univ

private theorem joint_inv_at {g : ScalarModel.Four → Mat3} {u : ScalarModel.Four} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiffAt ℝ n (fun a => g a i j) u) (hu : (g u).det ≠ 0)
    (i j : Axis) : ContDiffAt ℝ n (fun a => (g a)⁻¹ i j) u := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((joint_det_at hg).inv hu).mul (joint_det_at ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hg a b

private theorem curvatureVolume_family_smooth {h : ℝ → Metric3} {u : ScalarModel.Four}
    (hh : ∀ i j, ContDiffAt ℝ 3 (fun a : ScalarModel.Four => h a.1 a.2 i j) u)
    (hu : 0 < (h u.1 u.2).det) :
    ContDiffAt ℝ 1 (fun a : ScalarModel.Four => curvatureVolume (h a.1) a.2) u := by
  let H := fun a : ScalarModel.Four => h a.1 a.2
  have hH (i j : Axis) : ContDiffAt ℝ 2 (fun a => H a i j) u := (hh i j).of_le (by decide)
  have hI (i j : Axis) : ContDiffAt ℝ 2 (fun a => (H a)⁻¹ i j) u :=
    joint_inv_at hH hu.ne' i j
  have hV : ContDiffAt ℝ 1 (fun a => Real.sqrt (H a).det) u :=
    ((joint_det_at hH).sqrt hu.ne').of_le (by decide)
  have hΓ (i j k : Axis) : ContDiffAt ℝ 2 (fun a : ScalarModel.Four => gamma3 (h a.1) a.2 i j k) u := by
    unfold gamma3
    refine (ContDiffAt.sum fun b _ => (hI i b).mul ?_).div_const _
    exact ((spatialPartial_at (n := 2) (f := fun t x => h t x b k) (hh b k) j).add
      (spatialPartial_at (n := 2) (f := fun t x => h t x b j) (hh b j) k)).sub
      (spatialPartial_at (n := 2) (f := fun t x => h t x j k) (hh j k) b)
  have hΓ₁ (i j k : Axis) := (hΓ i j k).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hRic (i j : Axis) : ContDiffAt ℝ 1 (fun a : ScalarModel.Four => ricci3 (h a.1) a.2 i j) u := by
    unfold ricci3
    refine ContDiffAt.sum fun k _ => ?_
    exact (((spatialPartial_at (n := 1) (f := fun t x => gamma3 (h t) x k i j) (hΓ k i j) k).sub
      (spatialPartial_at (n := 1) (f := fun t x => gamma3 (h t) x k i k) (hΓ k i k) j)).add
      (ContDiffAt.sum fun l _ => ((hΓ₁ k k l).mul (hΓ₁ l i j)).sub
        ((hΓ₁ k j l).mul (hΓ₁ l i k))))
  simp only [curvatureVolume, scalar3]
  exact hV.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hI i j).of_le (by decide)).mul (hRic i j))

/-- The scalar ADM residual is jointly `C¹` wherever the determinant is
positive and the canonical spatial metric is jointly `C³`. -/
theorem scalarResidual_family_smooth {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) {u : ScalarModel.Four}
    (hh : ∀ i j, ContDiffAt ℝ 3 (fun a : ScalarModel.Four => (z a.1).metric c (p a.1) a.2 i j) u)
    (hu : 0 < ((z u.1).metric c (p u.1) u.2).det) :
    ContDiffAt ℝ 1 (fun a : ScalarModel.Four => scalarResidual c (z a.1) (p a.1) a.2) u := by
  simp_rw [Fields.scalarResidual_eq]
  exact (F.kinetic_smooth hu).sub
    ((curvatureVolume_family_smooth (h := fun t => (z t).metric c (p t)) hh hu).div_const _)

/-- Each momentum ADM residual is jointly `C¹` with jointly `C²`
canonical momentum at a positive determinant. -/
theorem momentumResidual_family_smooth {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) {u : ScalarModel.Four}
    (hP : ∀ i j, ContDiffAt ℝ 2 (fun a : ScalarModel.Four => (z a.1).momentum c (p a.1) a.2 i j) u)
    (hu : 0 < ((z u.1).metric c (p u.1) u.2).det) (i : Axis) :
    ContDiffAt ℝ 1 (fun a : ScalarModel.Four => momentumResidual c (z a.1) (p a.1) a.2 i) u := by
  let h := fun t => (z t).metric c (p t)
  let P := fun t => (z t).momentum c (p t)
  change ContDiffAt ℝ 1 (fun a : ScalarModel.Four => (-2 : ℝ) * (∑ j, h a.1 a.2 i j * (∑ k,
    (partialD (fun x => P a.1 x j k) k a.2 + ∑ l, gamma3 (h a.1) a.2 j k l * P a.1 a.2 k l))) +
      (z a.1).pi a.2 * partialD (z a.1).phi i a.2) u
  refine (contDiffAt_const.mul (ContDiffAt.sum fun j _ => ?_)).add
    (F.scalarMomentum.contDiffAt.mul (F.scalar_gradient i).contDiffAt)
  refine ((F.metric i j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.mul
    (ContDiffAt.sum fun k _ => ?_)
  exact (spatialPartial_at (n := 1) (f := fun t x => P t x j k) (hP j k) k).add
    (ContDiffAt.sum fun l _ => (F.connection_smooth hu j k l).mul (F.momentum k l).contDiffAt)

end QG.Scalar.Geometry
