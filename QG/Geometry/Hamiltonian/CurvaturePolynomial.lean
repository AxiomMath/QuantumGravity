import QG.Geometry.Hamiltonian.DifferentialPolynomial
import QG.Geometry.Hamiltonian.CurvatureSeries

/-! Extend the local coefficients Rₙ to matrix variations before the
TT projection. These use the same volume recursion and both Ricci
derivative terms as on the TT slice. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def testMatrix (q : TensorTest) (x : Space3) : Mat3 := Matrix.of fun i j => q i j x

private def localGamma (q : TensorTest) (n : ℕ) (a i j : Axis) (x : Space3) : ℝ :=
  if n = 0 then 0 else
    ∑ b, ((-testMatrix q x)^(n-1)) a b * flatGamma (testMatrix q) b i j x

private def localRicci (q : TensorTest) (n : ℕ) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k, (partialD (localGamma q n k i j) k x -
    partialD (localGamma q n k i k) j x + ∑ l, ∑ m ∈ Finset.range (n+1),
    (localGamma q m k k l x * localGamma q (n-m) l i j x -
      localGamma q m k j l x * localGamma q (n-m) l i k x))

def curvaturePolynomial (n : ℕ) (q : TensorTest) (x : Space3) : ℝ :=
  ∑ b ∈ Finset.range (n+1), dot3 (densityTerm (testMatrix q x) (n-b)) (localRicci q b x)

theorem curvaturePolynomial_tt (n : ℕ) (q : TT) :
    curvaturePolynomial n q.val = curvCoeff n q := funext fun x => (curvature_series q n x).symm

namespace DifferentialPoly

private theorem power (M : TensorTest → Metric3)
    (h : ∀ i j, DifferentialPoly 1 (fun q x => M q x i j))
    (n : ℕ) (i j : Axis) : DifferentialPoly n (fun q x => (M q x ^ n) i j) := by
  induction n generalizing i j with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact sum _ (fun k _ => (ih i k).mul (h k j))

private theorem metricPower (n : ℕ) (i j : Axis) :
    DifferentialPoly n (fun q x => (testMatrix q x ^ n) i j) :=
  power testMatrix entry n i j

private theorem inversePower (n : ℕ) (i j : Axis) :
    DifferentialPoly n (fun q x => ((-testMatrix q x) ^ n) i j) := by
  apply power (fun q x => -testMatrix q x)
  intro a b
  simpa only [neg_one_mul, testMatrix, Matrix.neg_apply, Matrix.of_apply] using
    scale (-1) (entry a b)

private theorem volume (n : ℕ) :
    DifferentialPoly n (fun q x => volumeTerm (testMatrix q x) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [volumeTerm_zero]
      exact const 1
    | succ n =>
      simp only [volumeTerm_succ]
      apply div
      apply sum
      intro k hk
      have htr : DifferentialPoly (k+1) (fun q x => (testMatrix q x ^ (k+1)).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact sum _ (fun i _ => metricPower (k+1) i i)
      exact (scale _ htr).mul_degree (ih (n-k) (by omega)) (by
        have := Finset.mem_range.mp hk
        omega)

private theorem density (n : ℕ) (i j : Axis) :
    DifferentialPoly n (fun q x => densityTerm (testMatrix q x) n i j) := by
  simp only [densityTerm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply sum
  intro k hk
  exact (volume (n-k)).mul_degree (inversePower k i j) (by
    have := Finset.mem_range.mp hk
    omega)

private theorem connection (n : ℕ) (a i j : Axis) :
    DifferentialPoly n (fun q => localGamma q n a i j) := by
  have h (b : Axis) : DifferentialPoly 1 (fun q => flatGamma (testMatrix q) b i j) :=
    (((entry b j).diff i).add ((entry b i).diff j) |>.sub ((entry i j).diff b)).div 2
  cases n with
  | zero => exact zero _
  | succ n =>
    change DifferentialPoly (n+1) (fun q x => ∑ b, ((-testMatrix q x)^n) a b *
      flatGamma (testMatrix q) b i j x)
    exact sum _ (fun b _ => (inversePower n a b).mul (h b))

private theorem ricci (n : ℕ) (i j : Axis) :
    DifferentialPoly n (fun q x => localRicci q n x i j) := by
  simp only [localRicci, Matrix.of_apply]
  apply sum
  intro k _
  apply add (((connection n k i j).diff k).sub ((connection n k i k).diff j))
  apply sum
  intro l _
  apply sum
  intro m hm
  have he : m + (n-m) = n := by
    have := Finset.mem_range.mp hm
    omega
  exact ((connection m k k l).mul_degree (connection (n-m) l i j) he).sub
    ((connection m k j l).mul_degree (connection (n-m) l i k) he)

theorem curvature (n : ℕ) : DifferentialPoly n (curvaturePolynomial n) := by
  unfold curvaturePolynomial dot3
  apply sum
  intro b hb
  apply sum
  intro i _
  apply sum
  intro j _
  exact (density (n-b) i j).mul_degree (ricci b i j) (by
    have := Finset.mem_range.mp hb
    omega)

end DifferentialPoly

end QG.Geometry
