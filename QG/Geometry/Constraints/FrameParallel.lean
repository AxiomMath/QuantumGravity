import QG.Geometry.Constraints.FrameGeometry
import QG.Geometry.Constraints.SpinDivergence

/-! The bivector density has vanishing covariant divergence. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

private theorem sum_reverse_three {V : Type*} [AddCommMonoid V] (f : Axis → Axis → Axis → V) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := calc
  _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
  _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = _ := Finset.sum_comm

private theorem lift_bivector_comm (Ω : Mat3) (hΩ : Ωᵀ = -Ω) (a b : Axis) :
    spinLift Ω * spinBivector a b - spinBivector a b * spinLift Ω =
      (∑ t, Ω t a • spinBivector t b) + ∑ t, Ω t b • spinBivector a t := by
  let L := spinLift Ω
  have hprod : L * (pauli a * pauli b) - (pauli a * pauli b) * L =
      (∑ t, Ω t a • (pauli t * pauli b)) + ∑ t, Ω t b • (pauli a * pauli t) := calc
    _ = (L * pauli a - pauli a * L) * pauli b + pauli a * (L * pauli b - pauli b * L) := by
      noncomm_ring
    _ = _ := by
      simp only [L, spinLift_comm Ω hΩ, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
  have hkr : (∑ t, Ω t a * kr t b) + (∑ t, Ω t b * kr a t) = 0 := by
    simp_rw [mul_comm (Ω _ _), kr_symm a, sum_kr_mul]
    rw [skew_entry hΩ a b, neg_add_cancel]
  have hc : (∑ t, Ω t a * kr t b) • (1 : EndSpin) +
      (∑ t, Ω t b * kr a t) • (1 : EndSpin) = 0 := by
    rw [← add_smul, hkr, zero_smul]
  change L * spinBivector a b - spinBivector a b * L = _
  calc
    _ = -(L * (pauli a * pauli b) - (pauli a * pauli b) * L) := by
      simp only [spinBivector, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      abel
    _ = _ := by
      rw [hprod]
      simp only [spinBivector, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
      calc
        _ = ((∑ t, Ω t a * kr t b) • (1 : EndSpin) +
              (∑ t, Ω t b * kr a t) • (1 : EndSpin)) -
            ((∑ t, Ω t a • (pauli t * pauli b)) + ∑ t, Ω t b • (pauli a * pauli t)) := by
          rw [hc, zero_sub]
        _ = _ := by abel

private theorem matD_bivectorDensity {v : Function3} {e : Metric3}
    (hv : ContDiff ℝ 1 v) (he : MatSmooth 1 e) (i j : Axis) (x : Space3) :
    matD (bivectorDensity v e i j) i x =
      ∑ a, ∑ b, partialD (fun y => v y * e y i a * e y j b) i x • spinBivector a b := by
  let f (a b : Axis) (y : Space3) := v y * e y i a * e y j b
  have hf (a b : Axis) : DifferentiableAt ℝ (f a b) x :=
    ((hv.differentiable one_ne_zero x).mul (he.differentiable le_rfl i a x)).mul
      (he.differentiable le_rfl j b x)
  ext r s
  simp only [matD_apply, bivectorDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change partialD (fun y => ∑ a, ∑ b, f a b y * spinBivector a b r s) i x =
    ∑ a, ∑ b, partialD (f a b) i x * spinBivector a b r s
  rw [partialD_sum _ (f := fun a y => ∑ b, f a b y * spinBivector a b r s)
    (fun a _ => DifferentiableAt.fun_sum fun b _ => (hf a b).mul_const _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialD_sum _ (f := fun b y => f a b y * spinBivector a b r s)
    (fun b _ => (hf a b).mul_const _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa only [mul_comm (spinBivector a b r s)] using
    congrFun (partialD_scale (spinBivector a b r s) (f a b) i) x

private theorem lift_density_comm (v : Function3) (e : Metric3) (Ω : Mat3) (hΩ : Ωᵀ = -Ω)
    (i j : Axis) (x : Space3) :
    spinLift Ω * bivectorDensity v e i j x - bivectorDensity v e i j x * spinLift Ω =
      -(∑ a, ∑ b, (v x * (e x * Ω) i a * e x j b + v x * e x i a * (e x * Ω) j b) •
        spinBivector a b) := by
  have h₁ : (∑ a, ∑ b, ∑ t, (v x * e x i a * e x j b * Ω t a) • spinBivector t b) =
      -(∑ a, ∑ b, (v x * (e x * Ω) i a * e x j b) • spinBivector a b) := calc
    _ = ∑ t, ∑ b, ∑ a, (v x * e x i a * e x j b * Ω t a) • spinBivector t b :=
      sum_reverse_three _
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => ?_
      rw [skew_entry hΩ a t, mul_neg, neg_smul]
      congr 2
      ring
  have h₂ : (∑ a, ∑ b, ∑ t, (v x * e x i a * e x j b * Ω t b) • spinBivector a t) =
      -(∑ a, ∑ b, (v x * e x i a * (e x * Ω) j b) • spinBivector a b) := calc
    _ = ∑ a, ∑ t, ∑ b, (v x * e x i a * e x j b * Ω t b) • spinBivector a t :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [skew_entry hΩ b t, mul_neg, neg_smul]
      congr 2
      ring
  calc
    _ = ∑ a, ∑ b, (v x * e x i a * e x j b) •
          ((∑ t, Ω t a • spinBivector t b) + ∑ t, Ω t b • spinBivector a t) := by
      simp only [bivectorDensity, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_sub_distrib, ← smul_sub, lift_bivector_comm Ω hΩ]
    _ = _ := by
      simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, h₁, h₂,
        add_smul, neg_add]

namespace OrthoFrame

variable {h F e : Metric3} (H : OrthoFrame h F e)
include H

private theorem volume_frame_trace (a : Axis) (x : Space3) :
    let v := fun y => Real.sqrt (h y).det
    (∑ i, (partialD v i x * e x i a - v x * (christ h i x * e x) i a)) = 0 := by
  dsimp only
  simp only [partialD_volume (H.metric.of_le (by decide)) H.symm H.det, Finset.sum_sub_distrib,
    Matrix.mul_apply, christ, Matrix.of_apply]
  apply sub_eq_zero.mpr
  calc
    _ = ∑ i, ∑ k, Real.sqrt (h x).det * (gamma3 h x k i k * e x i a) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ k, Real.sqrt (h x).det * (gamma3 h x i k i * e x k a) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        rw [H.torsion i k i x]

private theorem symmetric_connection_bivector (v : Function3) (j : Axis) (x : Space3) :
    (∑ i, ∑ a, ∑ b, (v x * e x i a * (christ h i x * e x) j b) • spinBivector a b) = 0 := by
  let term (i k a b : Axis) : EndSpin :=
    (v x * e x i a * (gamma3 h x j i k * e x k b)) • spinBivector a b
  let T : EndSpin := ∑ i, ∑ k, ∑ a, ∑ b, term i k a b
  have hT : (∑ i, ∑ a, ∑ b, (v x * e x i a * (christ h i x * e x) j b) • spinBivector a b) = T := by
    simp only [T, term, Matrix.mul_apply, christ, Matrix.of_apply, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ k, ∑ b, ∑ a, term i k a b := sum_reverse_three _
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hflip : T = -T := calc
    _ = ∑ i, ∑ k, ∑ a, ∑ b, term i k b a :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ a, ∑ b, term k i b a := Finset.sum_comm
    _ = _ := by
      simp only [T, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [term]
      rw [H.torsion j k i x, spinBivector_swap a b, smul_neg]
      congr 2
      ring
  have htwo : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    exact (congrArg (· + T) hflip).trans (neg_add_cancel T)
  rw [hT]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem parallel (hv : ContDiff ℝ 1 (fun x => Real.sqrt (h x).det)) (j : Axis) (x : Space3) :
    let v := fun y => Real.sqrt (h y).det
    let Ω := omega h F e
    (∑ i, (matD (bivectorDensity v e i j) i x +
      (spinLift (Ω i x) * bivectorDensity v e i j x - bivectorDensity v e i j x * spinLift (Ω i x)))) =
      0 := by
  let v : Function3 := fun y => Real.sqrt (h y).det
  let Ω := omega h F e
  let C := christ h
  let w (i a : Axis) := partialD v i x * e x i a - v x * (C i x * e x) i a
  have he : MatSmooth 1 e := H.frame.of_le (by decide)
  have hcoeff (i a b : Axis) : partialD (fun y => v y * e y i a * e y j b) i x -
      (v x * (e x * Ω i x) i a * e x j b + v x * e x i a * (e x * Ω i x) j b) =
      w i a * e x j b - v x * e x i a * (C i x * e x) j b := by
    have hvi : DifferentiableAt ℝ v x := hv.differentiable one_ne_zero x
    have hi := he.differentiable le_rfl i a x
    have hj := he.differentiable le_rfl j b x
    have hdi : partialD (fun y => e y i a) i x = ((e x * Ω i x) - C i x * e x) i a :=
      congrArg (fun A : Mat3 => A i a) (H.frame_deriv i x)
    have hdj : partialD (fun y => e y j b) i x = ((e x * Ω i x) - C i x * e x) j b :=
      congrArg (fun A : Mat3 => A j b) (H.frame_deriv i x)
    rw [partialD_mul (f := fun y => v y * e y i a) (hvi.mul hi) hj,
      partialD_mul (f := v) hvi hi, hdi, hdj]
    simp only [w, Matrix.sub_apply]
    ring
  have hleft : (∑ i, ∑ a, ∑ b, (w i a * e x j b) • spinBivector a b) = 0 := calc
    _ = ∑ b, ∑ a, ∑ i, (w i a * e x j b) • spinBivector a b := sum_reverse_three _
    _ = ∑ b, ∑ a, ((∑ i, w i a) * e x j b) • spinBivector a b := by
      simp only [Finset.sum_mul, Finset.sum_smul]
    _ = 0 := by
      have hw (a : Axis) : (∑ i, w i a) = 0 := H.volume_frame_trace a x
      simp only [hw, zero_mul, zero_smul, Finset.sum_const_zero]
  change (∑ i, (matD (bivectorDensity v e i j) i x +
    (spinLift (Ω i x) * bivectorDensity v e i j x - bivectorDensity v e i j x * spinLift (Ω i x)))) = 0
  have hcomm (i : Axis) := lift_density_comm v e (Ω i x) (H.skew i x) i j x
  calc
    _ = ∑ i, ∑ a, ∑ b, (w i a * e x j b - v x * e x i a * (C i x * e x) j b) •
        spinBivector a b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matD_bivectorDensity (v := v) hv he i j x, hcomm i, ← sub_eq_add_neg]
      simp only [← Finset.sum_sub_distrib, ← sub_smul, hcoeff]
    _ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hleft, C, H.symmetric_connection_bivector,
        sub_zero]

end OrthoFrame
end QG.Geometry
