import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSpin
import QG.Scalar.Scattering.Collision.Angular.PairScreen

/-! Orthogonal two-polarization coordinates of a physical TT screen. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel
open scoped InnerProductSpace

open private spatialModeLinear from QG.Scalar.Scattering.Collision.Angular.PairScreen

/-- Unit trace-free tensor arrays in an orthonormal transverse pair. -/
def mixedRestSpinMatrix (p : Bool) (a b : Space3) : Mat3 := Matrix.of fun i j =>
  if p then (a i * a j - b i * b j) / Real.sqrt 2
  else (a i * b j + b i * a j) / Real.sqrt 2

def mixedRestSpinMode (p : Bool) (a b : Space3) : Mode :=
  spatialPolarization (mixedRestSpinMatrix p a b)

private theorem inner_coords (a b : Space3) :
    ⟪a, b⟫_ℝ = ∑ i : Axis, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem screen_coordinate_sum (a b n : Space3) (h : Orthonormal ℝ ![a,b,n])
    (i j : Axis) :
    a i * a j + b i * b j + n i * n j = kr i j := by
  let B := (basisOfOrthonormalOfCardEqFinrank h (by simp [Space3])).toOrthonormalBasis
    (by simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using h)
  have hb : (B : Axis → Space3) = ![a,b,n] := by
    simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
  have hh := congrArg (fun v : Space3 => v i) (B.sum_repr' (axis j))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hh
  have hj (v : Space3) : ⟪v, axis j⟫_ℝ = v j := by
    rw [real_inner_comm]
    simp [axis, EuclideanSpace.inner_single_left]
  change (∑ k : Axis, ⟪(B : Axis → Space3) k, axis j⟫_ℝ * ((B : Axis → Space3) k) i) =
    axis j i at hh
  simp only [hj, hb, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hh
  simpa [axis, PiLp.single_apply, kr, mul_comm, add_assoc] using hh

/-- The actual projected Cartesian slot decomposes into the two normalized
screen tensors. The coefficients are their corresponding Cartesian entries. -/
theorem mixedRestBorn_screen_decompose (a b n : Space3) (h : Orthonormal ℝ ![a,b,n])
    (s : ℝ) (hs : s ≠ 0) (i j : Axis) :
    basisMode (s • n) (.inl (i,j)) =
      mixedRestSpinMatrix true a b i j • mixedRestSpinMode true a b +
        mixedRestSpinMatrix false a b i j • mixedRestSpinMode false a b := by
  have hn : ‖n‖ = 1 := by simpa using h.1 (2 : Fin 3)
  have hp (u v : Axis) : Project (s • n) u v = a u * a v + b u * b v := by
    have hsum := screen_coordinate_sum a b n h u v
    simp only [Project, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, hn,
      mul_one, sq_abs]
    change kr u v - s * n u * (s * n v) / s ^ 2 = _
    rw [show s * n u * (s * n v) / s ^ 2 = n u * n v by field_simp]
    linarith
  let T := TTproject (s • n) (symmetricBasis i j)
  have hT : T = mixedRestSpinMatrix true a b i j • mixedRestSpinMatrix true a b +
      mixedRestSpinMatrix false a b i j • mixedRestSpinMatrix false a b := by
    ext u v
    simp only [T, ttBasis_apply, ttBasisCoeff, hp, Matrix.add_apply, Matrix.smul_apply,
      mixedRestSpinMatrix, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    simp only [hs2]
    ring
  change spatialModeLinear T =
    mixedRestSpinMatrix true a b i j • spatialModeLinear (mixedRestSpinMatrix true a b) +
      mixedRestSpinMatrix false a b i j • spatialModeLinear (mixedRestSpinMatrix false a b)
  rw [hT, map_add, map_smul, map_smul]

private theorem outer_contract (a b c d : Space3) :
    (∑ i : Axis, ∑ j : Axis, (a i * b j) * (c i * d j)) =
      ⟪a,c⟫_ℝ * ⟪b,d⟫_ℝ := by
  simp only [inner_coords]
  simp_rw [show ∀ i j : Axis, (a i * b j) * (c i * d j) = (a i * c i) * (b j * d j) by
    intro i j; ring, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The two ordered Cartesian rows have unit Frobenius norm and zero cross
contraction. -/
theorem mixedRestBorn_spin_orthonormal (a b n : Space3) (h : Orthonormal ℝ ![a,b,n]) :
    (∑ i : Hel, mixedRestSpinMatrix true a b i.1 i.2 ^ 2) = 1 ∧
    (∑ i : Hel, mixedRestSpinMatrix false a b i.1 i.2 ^ 2) = 1 ∧
    (∑ i : Hel, mixedRestSpinMatrix true a b i.1 i.2 *
      mixedRestSpinMatrix false a b i.1 i.2) = 0 := by
  have hg := orthonormal_iff_ite.mp h
  have haa : ⟪a,a⟫_ℝ = 1 := by simpa using hg (0 : Fin 3) 0
  have hbb : ⟪b,b⟫_ℝ = 1 := by simpa using hg (1 : Fin 3) 1
  have hab : ⟪a,b⟫_ℝ = 0 := by simpa using hg (0 : Fin 3) 1
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  have ha : ‖a‖ = 1 := by simpa using h.1 (0 : Fin 3)
  have hb : ‖b‖ = 1 := by simpa using h.1 (1 : Fin 3)
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by nlinarith only [hr]
  have hplus (i j : Axis) : ((a i * a j - b i * b j) / Real.sqrt 2) ^ 2 =
      ((a i * a j) * (a i * a j) + (b i * b j) * (b i * b j) -
        2 * ((a i * a j) * (b i * b j))) / 2 := by
    rw [div_pow, hr]
    ring
  have hcross (i j : Axis) : ((a i * b j + b i * a j) / Real.sqrt 2) ^ 2 =
      ((a i * b j) * (a i * b j) + (b i * a j) * (b i * a j) +
        2 * ((a i * b j) * (b i * a j))) / 2 := by
    rw [div_pow, hr]
    ring
  constructor
  · simp only [Hel, Fintype.sum_prod_type, mixedRestSpinMatrix, Matrix.of_apply, ite_true,
      hplus, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, outer_contract]
    norm_num [haa, hbb, ha, hb, hab]
  constructor
  · simp only [Hel, Fintype.sum_prod_type, mixedRestSpinMatrix, Matrix.of_apply,
      Bool.false_eq_true, ite_false, hcross, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, outer_contract]
    norm_num [haa, hbb, ha, hb, hab, hba]
  · simp only [Hel, Fintype.sum_prod_type, mixedRestSpinMatrix, Matrix.of_apply,
      ite_true, Bool.false_eq_true, ite_false, div_mul_div_comm, hs2]
    simp_rw [sub_mul, mul_add, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [outer_contract]
    norm_num [haa, hbb, ha, hb, hab, hba]

end QG.Scalar.Scattering
