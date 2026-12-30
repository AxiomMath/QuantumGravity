import QG.Scalar.Measurements.NullFaces.Flux.AngularPatch

/-! Uniform high-mode determinant bounds on the original spherical face. -/

noncomputable section
open QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (ModeIndex angular polarA)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The canonical high-mode determinant has the same two-sided price at
all angular degrees at least two. The scalar and lapse terms are the
dimensionless bounds on the actual cut. -/
theorem facePolarDeterminant_bounds {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} (D : Diamond e b z)
    {r : ℝ} (hr : 0 < r)
    (hk : |D.k (0,r) - 1| ≤ 1/8) (hv : |D.V (0,r)/r - 1| ≤ 1/8)
    (hφ : |c.gamma / 4 * (D.V (0,r)/r) * r^2 * (φr D r)^2 -
        c.gamma / 2 * r^2 * φr D r * φu D r| ≤ 1/2)
    (hu : c.gamma * (r * φu D r)^2 ≤ 24)
    (j : ModeIndex) (hj : 2 ≤ j.degree) :
    (polarA c (angular j))^4*r^2/4 ≤ (polarM D (angular j) r).det ∧
    (polarM D (angular j) r).det ≤ 4*(polarA c (angular j))^4*r^2 := by
  let a := angular j
  let k := D.k (0,r)
  let v := D.V (0,r)/r
  let u := φu D r
  let f := φr D r
  let A := a*(a-2)/c.gamma
  let E := c.gamma / 4 * v * r^2 * f^2 - c.gamma / 2 * r^2 * f * u
  let δ := (a+1)*(k-1)-3*(v-1)+E
  let W := polarW D a r - (a*r^2*f/2)*(r*u)
  have hjr : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 6 ≤ a := by
    dsimp [a,angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hjr) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
  have hγ := QG.Geometry.gamma_pos c
  have hAngular : 24 ≤ a * (a-2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a + 4 by linarith)]
  have hA : 0 < A := div_pos (by linarith) hγ
  have hAbs : |δ| ≤ (a-2)/2 := by
    have h₁ : |(a+1)*(k-1)| ≤ (a+1)/8 := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ a+1 by linarith)]
      rw [show (a+1)/8 = (a+1)*(1/8) by ring]
      exact mul_le_mul_of_nonneg_left hk (show 0 ≤ a+1 by linarith)
    have h₂ : |-(3*(v-1))| ≤ 3/8 := by
      rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
      rw [show (3 : ℝ)/8 = 3*(1/8) by ring]
      exact mul_le_mul_of_nonneg_left hv (by norm_num : 0 ≤ (3 : ℝ))
    have h₃ : |E| ≤ 1/2 := hφ
    change |(a+1)*(k-1) + -(3*(v-1)) + E| ≤ (a-2)/2
    exact (abs_add_le _ _).trans (by
      have h := abs_add_le ((a+1)*(k-1)) (-(3*(v-1)))
      linarith only [h,h₁,h₂,h₃,ha])
  have hV : D.V (0,r) = r*v := by
    dsimp [v]
    field_simp [hr.ne']
  have hW : W = A*r+(a*r/c.gamma)*δ := by
    dsimp only [W,A,δ,E]
    unfold polarW
    rw [hV]
    change a / c.gamma * ((a+1)*r*k-3*(r*v)) + a/4*(r*v)*r^2*f^2 -
      a*r^2*f/2*(r*u) = _
    field_simp [hγ.ne']
    ring
  have hHalf : (a*r/c.gamma)*((a-2)/2) = A*r/2 := by dsimp [A]; ring
  have hErr : |(a*r/c.gamma)*δ| ≤ A*r/2 := by
    have hS : 0 ≤ a*r/c.gamma := div_nonneg (mul_nonneg (by linarith) hr.le) hγ.le
    rw [abs_mul,abs_of_nonneg hS,← hHalf]
    exact mul_le_mul_of_nonneg_left hAbs hS
  have hWmin : A*r/2 ≤ W := by rw [hW]; linarith only [(abs_le.mp hErr).1]
  have hWmax : W ≤ (3/2)*(A*r) := by rw [hW]; linarith only [(abs_le.mp hErr).2]
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ A*r/2).trans hWmin
  have hu' : (r*u)^2 ≤ A := by
    apply (le_div_iff₀ hγ).mpr
    linarith only [hAngular, (show c.gamma*(r*u)^2 ≤ 24 from hu)]
  have hDet : (polarM D a r).det = A*r^2*(r*u)^2+W^2 := by
    rw [← polarDetPoly_eval D r a (by linarith only [hAngular])]
    simp only [polarDetPoly,angularFactorPoly,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    unfold W polarW
    dsimp [A,k,u,f]
    ring
  have hScale : (polarA c a)^4 * r^2 = (A*r)^2 := by
    rw [show (polarA c a)^4 = ((polarA c a)^2)^2 by ring,
      show (polarA c a)^2 = A from Real.sq_sqrt hA.le]
    ring
  rw [mul_assoc 4]
  change (polarA c a)^4*r^2/4 ≤ (polarM D a r).det ∧
    (polarM D a r).det ≤ 4 * ((polarA c a)^4*r^2)
  rw [hScale,hDet]
  have hSqL := pow_le_pow_left₀ (by positivity : 0 ≤ A*r/2) hWmin 2
  have hSqU := pow_le_pow_left₀ hWpos hWmax 2
  have hScalar := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ A*r^2)
  constructor
  · nlinarith only [hSqL, (show 0 ≤ A*r^2*(r*u)^2 by positivity)]
  · nlinarith only [hSqU,hScalar]

end QG.Scalar.Laboratory
