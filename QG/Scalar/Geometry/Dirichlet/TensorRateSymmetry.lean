import QG.Geometry.Hamiltonian.Velocity
import QG.Geometry.Constraints.MatrixCalc

/-! Symmetry of the local canonical momentum velocity on a smooth positive slice. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open QG.ScalarModel

private theorem ricci3_isSymm {h : Metric3} (hh : MatSmooth 2 h)
    (hs : ∀ x, (h x).IsSymm) (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    (Matrix.of (ricci3 h x)).IsSymm := by
  let d : Function3 := fun r => (h r).det
  have hd : ContDiff ℝ (2 : ℕ) d := by
    have hprod (σ : Equiv.Perm Axis) (s : Finset Axis) :
        ContDiff ℝ (2 : ℕ) (fun r => ∏ i ∈ s, h r (σ i) i) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
      | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hh (σ i) i).mul ih
    simp only [d, Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)
  let f : Function3 := fun r => (1 / 2 : ℝ) * Real.log (d r)
  have hf : ContDiff ℝ 2 f := contDiff_const.mul (hd.log fun r => (hp r).ne')
  have htrace (i : Axis) : (fun r => ∑ k, gamma3 h r k i k) = partialD f i := by
    funext r
    have hlog := (hd.differentiable (by decide) r).hasFDerivAt.log (hp r).ne'
    have he : partialD (fun v => Real.log (d v)) i r = (d r)⁻¹ * partialD d i r := by
      change fderiv ℝ (fun v => Real.log (d v)) r (axis i) = _
      rw [hlog.fderiv]
      rfl
    rw [show partialD f i = (fun q => (1 / 2 : ℝ) * partialD (fun v => Real.log (d v)) i q) from
      partialD_scale _ _ _]
    change _ = 1 / 2 * partialD (fun v => Real.log (d v)) i r
    rw [he]
    rw [christoffel_trace_eq hs, partialD_det (hh.of_le (by decide)) i r
      (isUnit_iff_ne_zero.mpr (hp r).ne')]
    simp only [← mul_assoc, show (h r).det = d r from rfl,
      inv_mul_cancel₀ (show d r ≠ 0 from (hp r).ne'), one_mul]
    ring
  apply Matrix.IsSymm.ext
  intro i j
  have hcurl (a b : Axis) : ∑ k, partialD (fun r => gamma3 h r k a k) b x =
      partialD (partialD f a) b x := by
    have hD (k : Axis) : DifferentiableAt ℝ (fun r => gamma3 h r k a k) x :=
      (christ_smooth hh hp a k k).differentiable one_ne_zero x
    exact (partialD_sum Finset.univ (fun k _ => hD k) b).symm.trans
      (congrFun (congrArg (fun g => partialD g b) (htrace a)) x)
  have hmix (k : Axis) : (fun r => gamma3 h r k j i) = fun r => gamma3 h r k i j :=
    funext fun r => gamma_symm hs k j i r
  have hquad : (∑ k, ∑ l, gamma3 h x k j l * gamma3 h x l i k) =
      ∑ k, ∑ l, gamma3 h x k i l * gamma3 h x l j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [Matrix.of_apply, ricci3, hmix, gamma_symm hs _ j i x,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcurl, hcurl, partialD_comm hf j i, hquad]

private theorem sandwich_isSymm {A D : Mat3} (ha : A.IsSymm) (hd : D.IsSymm) :
    (A * D * A).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, ha.eq, hd.eq, Matrix.mul_assoc]

theorem momentum_velocity_symmetric {c : Constants} {z : Fields} {p : Potentials}
    (H : Symmetric c z p) (hh : MatSmooth 2 (z.metric c p))
    (hp : ∀ x, 0 < (z.metric c p x).det) {N : Function3} (hN : ContDiff ℝ 2 N)
    (V : Vector3) (x : Space3) : (generator c z p N V x).momentum.IsSymm := by
  let h := z.metric c p
  let P := z.momentum c p
  have hb := (H.1 x).inv
  have hLie : (momentumLie P V x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun r => P r j i) = fun r => P r i j := funext fun r => (H.2 r).apply i j
    simp only [momentumLie, Matrix.of_apply, entryD, he]
    exact Finset.sum_congr rfl fun k _ => by
      have hPx : (P x).IsSymm := H.2 x
      rw [hPx.apply i j, hPx.apply i k, hPx.apply k j]
      ring
  have hHess : (CurvatureChange.hessian h N x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have hS : ∀ r, (h r).IsSymm := H.1
    simp only [CurvatureChange.hessian, Matrix.of_apply, covHess, gamma_symm hS _ j i x]
    rw [partialD_comm hN j i]
  have hraised {S : Mat3} (hS : S.IsSymm) : (raised (h x)⁻¹ S).IsSymm := by
    rw [raised_mul hb]
    exact sandwich_isSymm hb hS
  have hLoad : (CurvatureChange.load h N x).IsSymm := by
    unfold CurvatureChange.load
    exact (((hraised (ricci3_isSymm hh H.1 hp x)).sub (hb.smul _)).smul _).add
      ((hb.smul _).sub (hraised hHess))
  have hPressure : (pressure c.gamma (h x) (P x) (z.pi x) (fun k => partialD z.phi k x)).IsSymm := by
    have hDyad : (dyad (fun k => partialD z.phi k x) (fun k => partialD z.phi k x)).IsSymm :=
      Matrix.IsSymm.ext fun i j => mul_comm _ _
    unfold pressure
    exact (((((sandwich_isSymm (H.2 x) (H.1 x)).smul _).sub ((H.2 x).smul _)).sub
      (hb.smul _)).smul _).add (((hb.smul _).sub ((hraised hDyad).smul _)).smul _)
  exact hLie.sub ((hLoad.smul _).add (hPressure.smul _))

end QG.Geometry.Hamiltonian
