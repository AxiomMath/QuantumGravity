import QG.Scalar.Geometry.Dirichlet.PerturbDensity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the rate-pair coefficients on the positive determinant
domain. Only finite sums and entries are needed. -/

noncomputable section
open Matrix MeasureTheory

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {n : WithTop ℕ∞}

structure DensityValuesSmoothAt (H : E → DensityValues) (n : WithTop ℕ∞) (z : E) : Prop where
  metric (i j : Axis) : ContDiffAt ℝ n (fun p => (H p).metric i j) z
  lapse : ContDiffAt ℝ n (fun p => (H p).lapseCorrection) z
  shift (i : Axis) : ContDiffAt ℝ n (fun p => (H p).shift i) z

structure DensityRatesSmoothAt (D : E → DensityRates) (n : WithTop ℕ∞) (z : E) : Prop where
  metric (k i j : Axis) : ContDiffAt ℝ n (fun p => (D p).metricGrad k i j) z
  momentum (i j : Axis) : ContDiffAt ℝ n (fun p => (D p).momentum i j) z
  scalarMomentum : ContDiffAt ℝ n (fun p => (D p).scalarMomentum) z
  scalarGrad (i : Axis) : ContDiffAt ℝ n (fun p => (D p).scalarGrad i) z
  lapse (i : Axis) : ContDiffAt ℝ n (fun p => (D p).lapseGrad i) z
  shift (i j : Axis) : ContDiffAt ℝ n (fun p => (D p).shiftGrad i j) z

private theorem matrix_det_smooth {A : E → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z) :
    ContDiffAt ℝ n (fun p => (A p).det) z := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have h (s : Finset Axis) : ContDiffAt ℝ n (fun p => ∏ j ∈ s, A p (σ j) j) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (hA (σ j) j).mul ih
  exact h Finset.univ

private theorem matrix_inv_smooth {A : E → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z) (hdet : (A z).det ≠ 0)
    (i j : Axis) : ContDiffAt ℝ n (fun p => (A p)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((matrix_det_smooth hA).inv hdet).mul
  apply matrix_det_smooth
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private theorem matrix_mul_smooth {A B : E → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z)
    (hB : ∀ i j, ContDiffAt ℝ n (fun p => B p i j) z) (i j : Axis) :
    ContDiffAt ℝ n (fun p => (A p * B p) i j) z := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hA i k).mul (hB k j)

private theorem matrix_dot_smooth {A B : E → Mat3}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z)
    (hB : ∀ i j, ContDiffAt ℝ n (fun p => B p i j) z) :
    ContDiffAt ℝ n (fun p => dot3 (A p) (B p)) z := by
  unfold dot3
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hA i j).mul (hB i j)

theorem densityRatePair_smooth (c : Constants) {H : E → DensityValues}
    {D R : E → DensityRates} (hH : DensityValuesSmoothAt H n z)
    (hD : DensityRatesSmoothAt D n z) (hR : DensityRatesSmoothAt R n z)
    (hpos : 0 < (H z).metric.det) :
    ContDiffAt ℝ n (fun p => densityRatePair c (H p) (D p) (R p)) z := by
  let A := fun p => (H p).metric
  let v := fun p => Real.sqrt (A p).det
  let C := fun p => v p • (A p)⁻¹
  let G := fun p => connectionOfRates (A p)⁻¹ (D p)
  let J := fun p => connectionOfRates (A p)⁻¹ (R p)
  let L := fun p => metricLieOfRates (H p) (D p)
  have hA (i j : Axis) : ContDiffAt ℝ n (fun p => A p i j) z := hH.metric i j
  have hv : ContDiffAt ℝ n v z := (matrix_det_smooth hA).sqrt hpos.ne'
  have hv0 : v z ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hB (i j : Axis) : ContDiffAt ℝ n (fun p => (A p)⁻¹ i j) z :=
    matrix_inv_smooth hA hpos.ne' i j
  have hC (i j : Axis) : ContDiffAt ℝ n (fun p => C p i j) z := hv.mul (hB i j)
  have hΓ {S : E → DensityRates} (hS : DensityRatesSmoothAt S n z) (a i j : Axis) :
      ContDiffAt ℝ n (fun p => connectionOfRates (A p)⁻¹ (S p) a i j) z := by
    unfold connectionOfRates
    exact ContDiffAt.sum fun b _ => (hB a b).mul
      ((((hS.metric i b j).add (hS.metric j b i)).sub (hS.metric b i j)).div_const 2)
  have hG (a i j : Axis) : ContDiffAt ℝ n (fun p => G p a i j) z := hΓ hD a i j
  have hJ (a i j : Axis) : ContDiffAt ℝ n (fun p => J p a i j) z := hΓ hR a i j
  have hL (i j : Axis) : ContDiffAt ℝ n (fun p => L p i j) z := by
    simp only [L, metricLieOfRates, Matrix.of_apply]
    exact ContDiffAt.sum fun k _ => (((hH.shift k).mul (hD.metric k i j)).add
      ((hA k j).mul (hD.shift i k))).add ((hA i k).mul (hD.shift j k))
  have hbulk : ContDiffAt ℝ n (fun p => connectionPair (C p) (G p) (J p)) z := by
    unfold connectionPair
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hC i j).mul
      (ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
        ((hG k j l).mul (hJ l i k)).sub ((hG k k l).mul (hJ l i j)))
  have hflux (i : Axis) : ContDiffAt ℝ n (fun p => connFlux (C p) (G p) i) z := by
    unfold connFlux
    exact (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hC j k).mul (hG i j k)).sub
      (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hC j i).mul (hG k j k))
  have hkin := ((contDiffAt_const (c := c.gamma)).div hv hv0).mul
    ((matrix_dot_smooth hD.momentum (matrix_mul_smooth (matrix_mul_smooth hA hR.momentum) hA)).sub
      (((matrix_dot_smooth hA hD.momentum).mul (matrix_dot_smooth hA hR.momentum)).div_const 2))
  have hpi := (hD.scalarMomentum.mul hR.scalarMomentum).div
    ((contDiffAt_const (c := (2 : ℝ))).mul hv) (mul_ne_zero (by norm_num) hv0)
  have hphi : ContDiffAt ℝ n (fun p => v p / 2 *
      (∑ i, ∑ j, (A p)⁻¹ i j * (D p).scalarGrad i * (R p).scalarGrad j)) z :=
    (hv.div_const 2).mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hB i j).mul (hD.scalarGrad i)).mul (hR.scalarGrad j))
  have hN := (contDiffAt_const (c := (1 : ℝ))).add hH.lapse
  have hV := ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (hH.shift i).mul (hD.scalarMomentum.mul (hR.scalarGrad i))
  exact (((hN.mul (((hkin.add hpi).add hphi).sub (hbulk.div_const c.gamma))).add
    ((ContDiffAt.sum (s := Finset.univ) fun i _ => (hflux i).mul (hR.lapse i)).div_const c.gamma)).add
    (matrix_dot_smooth hL hR.momentum)).add hV

end QG.Scalar.Geometry
