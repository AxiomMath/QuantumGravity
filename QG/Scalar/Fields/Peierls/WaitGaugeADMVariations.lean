import QG.Scalar.Fields.Peierls.WaitBoundaryVariation
import QG.Scalar.Fields.Peierls.WaitFlatGaugeDeformation

/-! Recover the multiplier directions of the canonical restoring deformation. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (d4_mul matrixD matrixD_apply matrixD_transpose)
open private matrixD_mul_at from QG.Scalar.Geometry.Spacetime.FrameCurvature
open private shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame

set_option maxHeartbeats 1200000

private def transport (X : Four → Four) (g : Metric4) (p : Four) : Tensor :=
  ∑ k, at4 (X p) k • matrixD g k p

private def vectorJacobian (X : Four → Four) (p : Four) : Tensor :=
  Matrix.of fun a i => d4 (fun q => at4 (X q) a) i p

private theorem lie_matrix (g : Metric4) (X : Four → Four) (p : Four) :
    Null.lie g X p = transport X g p + (vectorJacobian X p)ᵀ * g p + g p * vectorJacobian X p := by
  ext i j
  simp only [Null.lie, transport, vectorJacobian, Matrix.of_apply, Matrix.sum_apply,
    matrixD_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_add_distrib, mul_comm]

private theorem frameMetric_lie {g Q : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hQ : ContDiffAt ℝ 1 Q p)
    (X : Four → Four) {B : Tensor}
    (hB : Q p * B = vectorJacobian X p * Q p - transport X Q p) :
    frameMetric (Null.lie g X) Q p = transport X (frameMetric g Q) p +
      Bᵀ * frameMetric g Q p + frameMetric g Q p * B := by
  have hQt : ContDiffAt ℝ 1 (fun q => (Q q)ᵀ) p :=
    contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp hQ b a
  have hP : transport X (frameMetric g Q) p =
      (transport X Q p)ᵀ * g p * Q p + (Q p)ᵀ * transport X g p * Q p +
        (Q p)ᵀ * g p * transport X Q p := by
    unfold transport frameMetric
    simp only [matrixD_mul_at (hQt.mul hg) hQ, matrixD_mul_at hQt hg,
      matrixD_transpose, transpose_sum, transpose_smul, add_mul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, Finset.sum_add_distrib]
  have hBt := congrArg Matrix.transpose hB
  simp only [transpose_mul, transpose_sub] at hBt
  unfold frameMetric
  change (Q p)ᵀ * Null.lie g X p * Q p = transport X (frameMetric g Q) p +
    Bᵀ * ((Q p)ᵀ * g p * Q p) + (Q p)ᵀ * g p * Q p * B
  rw [lie_matrix, hP]
  have hL : Bᵀ * ((Q p)ᵀ * g p * Q p) = ((Bᵀ * (Q p)ᵀ) * g p) * Q p := by noncomm_ring
  have hR : (Q p)ᵀ * g p * Q p * B = (Q p)ᵀ * g p * (Q p * B) := by noncomm_ring
  rw [hL, hR, hBt, hB]
  noncomm_ring

private theorem transport_apply (X : Four → Four) (g : Metric4) (p : Four) (i j : Index) :
    transport X g p i j = ∑ k, at4 (X p) k * d4 (fun q => g q i j) k p := by
  simp only [transport, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixD_apply]

private theorem transport_flatGaugeVector {N m : Function4} {V Y : Axis → Function4}
    (f : Function4) (p : Four) :
    (∑ k, at4 (flatGaugeVector N m V Y p) k * d4 f k p) =
      (m p / N p) * normalD V f p + ∑ k : Axis, Y k p * d4 f k.succ p := by
  rw [Fin.sum_univ_succ]
  change m p / N p * d4 f 0 p + ∑ k : Axis, (Y k p - m p / N p * V k p) * d4 f k.succ p = _
  simp only [normalD, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
  ring

private theorem d4_subtract {f g : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (j : Index) :
    d4 (fun q => f q - g q) j p = d4 f j p - d4 g j p := by
  simp only [d4, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem normalD_subtract {V : Axis → Function4} {f g : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    normalD V (fun q => f q - g q) p = normalD V f p - normalD V g p := by
  simp only [normalD, d4_subtract hf hg, mul_sub, Finset.sum_sub_distrib]
  ring

private def gaugeFrameDerivative (N m : Function4) (V Y : Axis → Function4) (p : Four) : Tensor :=
  let a : Function4 := fun q => m q / N q
  Matrix.of (Fin.cases (Fin.cases (normalD V a p) (fun j => d4 a j.succ p))
    (fun i => Fin.cases (normalD V (Y i) p + ∑ j : Axis, Y j p * d4 (V i) j.succ p)
      (fun j => d4 (Y i) j.succ p - a p * d4 (V i) j.succ p)))

private theorem gaugeFrameDerivative_eq {N m : Function4} {V Y : Axis → Function4}
    {p : Four} (ha : DifferentiableAt ℝ (fun q => m q / N q) p)
    (hV : ∀ i, DifferentiableAt ℝ (V i) p) (hY : ∀ i, DifferentiableAt ℝ (Y i) p) :
    admFrame V p * gaugeFrameDerivative N m V Y p =
      vectorJacobian (flatGaugeVector N m V Y) p * admFrame V p -
        transport (flatGaugeVector N m V Y) (admFrame V) p := by
  let a : Function4 := fun q => m q / N q
  let X := flatGaugeVector N m V Y
  let B := gaugeFrameDerivative N m V Y p
  let Q := admFrame V p
  have hQj (j : Axis) : (fun k => Q k j.succ) = Pi.single j.succ 1 := shiftFrame_col_space _ j
  have hTj (i : Index) (j : Axis) : transport X (admFrame V) p i j.succ = 0 := by
    rw [transport_apply, show (fun q => admFrame V q i j.succ) =
      (fun _ => (Pi.single j.succ 1 : Form4) i) from funext fun q => congrFun (shiftFrame_col_space _ j) i]
    simp [d4]
  have hL0 (j : Index) : (Q * B) 0 j = B 0 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    change 1 * B 0 j + ∑ k : Axis, (0 : ℝ) * B k.succ j = _
    simp
  have hLi (i : Axis) (j : Index) : (Q * B) i.succ j = -V i p * B 0 j + B i.succ j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    change -V i p * B 0 j + ∑ k : Axis, (1 : Mat3) i k * B k.succ j = _
    rw [show (∑ k : Axis, (1 : Mat3) i k * B k.succ j) =
      ((1 : Mat3) *ᵥ fun k => B k.succ j) i from rfl, Matrix.one_mulVec]
  have hR0 (i : Index) : (vectorJacobian X p * Q) i 0 =
      normalD V (fun q => at4 (X q) i) p := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, show Q 0 0 = (1 : ℝ) from rfl]
    change d4 (fun q => at4 (X q) i) 0 p * 1 +
      ∑ k : Axis, d4 (fun q => at4 (X q) i) k.succ p * -V k p = _
    simp [normalD, sub_eq_add_neg, mul_comm]
  have hRj (i : Index) (j : Axis) : (vectorJacobian X p * Q) i j.succ =
      d4 (fun q => at4 (X q) i) j.succ p := by
    rw [Matrix.mul_apply]
    simp only [show ∀ k, Q k j.succ = (Pi.single j.succ 1 : Form4) k from congrFun (hQj j),
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  change Q * B = vectorJacobian X p * Q - transport X (admFrame V) p
  ext i j
  rw [Matrix.sub_apply]
  refine Fin.cases (fun j => ?_) (fun k j => ?_) i j
  · rw [hL0]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hR0, transport_apply]
      change normalD V a p = normalD V a p - ∑ j : Index, at4 (X p) j * d4 (fun _ => 1) j p
      simp [d4]
    · rw [hRj, hTj, sub_zero]
      rfl
  · rw [hLi]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hR0, transport_apply]
      change -V k p * normalD V a p + (normalD V (Y k) p + ∑ j : Axis, Y j p * d4 (V k) j.succ p) =
        normalD V (fun q => Y k q - a q * V k q) p -
          ∑ j : Index, at4 (X p) j * d4 (fun q => -V k q) j p
      have hneg (j : Index) : d4 (fun q => -V k q) j p = -d4 (V k) j p := by
        simp only [d4, fderiv_fun_neg, _root_.neg_apply]
      rw [normalD_subtract (g := fun q => a q * V k q) (hY k) (ha.mul (hV k)), normalD_mul (f := a) ha (hV k)]
      simp only [hneg, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [transport_flatGaugeVector]
      ring
    · rw [hRj, hTj, sub_zero]
      change -V k p * d4 a j.succ p + (d4 (Y k) j.succ p - a p * d4 (V k) j.succ p) =
        d4 (fun q => Y k q - a q * V k q) j.succ p
      rw [d4_subtract (g := fun q => a q * V k q) (hY k) (ha.mul (hV k)), d4_mul (f := a) ha (hV k)]
      ring

end QG.Scalar.Fields
