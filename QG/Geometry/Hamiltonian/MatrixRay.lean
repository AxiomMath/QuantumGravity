import QG.Geometry.Constraints.RayCoeff

/-! Pointwise matrix Taylor coefficients. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def matCoeff (n : ℕ) (A : ℝ → Mat3) : Mat3 :=
  Matrix.of fun i j => rayCoeff n (fun t => A t i j)

def RayMat (A : ℝ → Mat3) : Prop := ∀ i j, AnalyticAt ℝ (fun t => A t i j) 0

theorem matCoeff_apply (n : ℕ) (A : ℝ → Mat3) (i j : Axis) :
    matCoeff n A i j = rayCoeff n (fun t => A t i j) := rfl

theorem matCoeff_zero (A : ℝ → Mat3) : matCoeff 0 A = A 0 :=
  Matrix.ext fun _ _ => rayCoeff_zero _

namespace RayMat
variable {A B : ℝ → Mat3}

theorem mul (ha : RayMat A) (hb : RayMat B) : RayMat (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).mul (hb k j)

theorem trace (ha : RayMat A) : AnalyticAt ℝ (fun t => (A t).trace) 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ha k k

theorem smul {v : ℝ → ℝ} (ha : RayMat A) (hv : AnalyticAt ℝ v 0) :
    RayMat (fun t => v t • A t) := fun i j => hv.mul (ha i j)

theorem coeff_mul (ha : RayMat A) (hb : RayMat B) (n : ℕ) :
    matCoeff n (fun t => A t * B t) =
      ∑ i ∈ Finset.range (n+1), matCoeff i A * matCoeff (n-i) B := by
  ext i j
  simp only [matCoeff_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [rayCoeff_sum (F := fun k t => A t i k * B t k j) n _
    (fun k _ => (ha i k).mul (hb k j))]
  simp only [rayCoeff_mul n (ha i _) (hb _ j)]
  rw [Finset.sum_comm]

theorem coeff_smul {v : ℝ → ℝ} (ha : RayMat A) (hv : AnalyticAt ℝ v 0) (n : ℕ) :
    matCoeff n (fun t => v t • A t) =
      ∑ i ∈ Finset.range (n+1), rayCoeff i v • matCoeff (n-i) A := by
  ext i j
  simp only [matCoeff_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rayCoeff_mul n hv (ha i j)]

theorem coeff_trace (ha : RayMat A) (n : ℕ) :
    rayCoeff n (fun t => (A t).trace) = (matCoeff n A).trace :=
  rayCoeff_sum (F := fun i t => A t i i) n _ fun i _ => ha i i

end RayMat
end QG.Geometry
