import QG.Geometry.Hamiltonian.ConnectionSeries

/-! Local polynomials Rⱼ(q) including the differentiated connection.
The sums include both endpoints, with Γ₀ = 0 and Ric₀ = 0. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def ricciTerm (q : TT) (n : ℕ) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k, (partialD (gammaTerm q n k i j) k x -
    partialD (gammaTerm q n k i k) j x + ∑ l, ∑ m ∈ Finset.range (n + 1),
    (gammaTerm q m k k l x * gammaTerm q (n - m) l i j x -
      gammaTerm q m k j l x * gammaTerm q (n - m) l i k x))

theorem ricci_series (q : TT) (n : ℕ) (x : Space3) :
    matCoeff n (fun t => Matrix.of (ricci3 (pureMetric q t) x)) = ricciTerm q n x := by
  let g (a i j : Axis) (t : ℝ) := gamma3 (pureMetric q t) x a i j
  let d (a i j k : Axis) (t : ℝ) := partialD (fun y => gamma3 (pureMetric q t) y a i j) k x
  have H := pureMetric_germ q
  have hg (a i j : Axis) : AnalyticAt ℝ (g a i j) 0 := (H.connection a i j).decay.eval x
  have hd (a i j k : Axis) : AnalyticAt ℝ (d a i j k) 0 := ((H.connection a i j).diff k).decay.eval x
  ext i j
  let p (k l : Axis) (t : ℝ) := g k k l t * g l i j t - g k j l t * g l i k t
  let a (k : Axis) (t : ℝ) := d k i j k t - d k i k j t + ∑ l, p k l t
  have hp (k l : Axis) : AnalyticAt ℝ (p k l) 0 :=
    ((hg k k l).mul (hg l i j)).sub ((hg k j l).mul (hg l i k))
  have hs (k : Axis) : AnalyticAt ℝ (fun t => ∑ l, p k l t) 0 :=
    Finset.analyticAt_fun_sum _ fun l _ => hp k l
  have ha (k : Axis) : AnalyticAt ℝ (a k) 0 := ((hd k i j k).sub (hd k i k j)).add (hs k)
  change rayCoeff n (fun t => ∑ k, a k t) = _
  rw [rayCoeff_sum n _ (fun k _ => ha k), ricciTerm, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold a
  rw [rayCoeff_add (f := fun t => d k i j k t - d k i k j t) n
    ((hd k i j k).sub (hd k i k j)) (hs k),
    rayCoeff_sub n (hd k i j k) (hd k i k j),
    rayCoeff_sum n _ (fun l _ => hp k l)]
  have hD (a i j k : Axis) : rayCoeff n (d a i j k) = partialD (gammaTerm q n a i j) k x :=
    gamma_deriv_series q n a i j k x
  rw [hD, hD]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hG (m : ℕ) (a i j : Axis) : rayCoeff m (g a i j) = gammaTerm q m a i j x :=
    gamma_series q m a i j x
  unfold p
  rw [rayCoeff_sub (f := fun t => g k k l t * g l i j t)
    (g := fun t => g k j l t * g l i k t) n
    ((hg k k l).mul (hg l i j)) ((hg k j l).mul (hg l i k)),
    rayCoeff_mul n (hg k k l) (hg l i j), rayCoeff_mul n (hg k j l) (hg l i k),
    ← Finset.sum_sub_distrib]
  simp only [hG]

/-- The curvature coefficient in the vertex formulas is the contraction
of the local densitized inverse series with the local Ricci series. -/
theorem curvature_series (q : TT) (n : ℕ) (x : Space3) :
    curvCoeff n q x = ∑ b ∈ Finset.range (n+1),
      dot3 (densityTerm (tensorAt q x) (n-b)) (ricciTerm q b x) := by
  let A (t : ℝ) := Real.sqrt (pureMetric q t x).det • (pureMetric q t x)⁻¹
  let R (t : ℝ) := Matrix.of (ricci3 (pureMetric q t) x)
  have H := pureMetric_germ q
  have hA : RayMat A := fun i j => (H.density.mul (H.inverse i j)).decay.eval x
  have hR : RayMat R := fun i j => (H.ricci i j).decay.eval x
  have he (t : ℝ) : curvatureVolume (pureMetric q t) x = dot3 (A t) (R t) := by
    simp only [curvatureVolume, scalar3, dot3, A, R, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hc (m : ℕ) : matCoeff m A = densityTerm (tensorAt q x) m :=
    density_series (tensorAt q x) m
  have hr (m : ℕ) : matCoeff m R = ricciTerm q m x := ricci_series q m x
  rw [curvCoeff, funext he, dot3_coeff hA hR, ← Finset.sum_range_reflect
    (fun k => dot3 (matCoeff k A) (matCoeff (n-k) R)) (n+1)]
  refine Finset.sum_congr rfl fun b hb => ?_
  change dot3 (matCoeff (n-b) A) (matCoeff (n-(n-b)) R) = _
  rw [hc, hr, Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]

end QG.Geometry
