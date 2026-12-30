import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! Rest-frame kinematics of the ordered scalar–graviton test row. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem angle_norm (n : Angle) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using n.property

theorem opposite_total (m : ℝ) (hm : 0 < m) (n : Angle) :
    total (opposite m n.val) = (m, 0) := by
  apply Prod.ext
  · simp only [total, Fin.sum_univ_two, opposite, Matrix.cons_val_zero, Matrix.cons_val_one,
      nullVec, Prod.fst_add, norm_smul, angle_norm, Real.norm_eq_abs, mul_one]
    rw [abs_of_pos (half_pos hm), abs_of_neg (by linarith : -m / 2 < 0)]
    linarith
  · simp [total, Fin.sum_univ_two, opposite, nullVec, neg_div, neg_smul]

theorem invariantMass_rest (m : ℝ) (hm : 0 ≤ m) : invariantMass (m, 0) = m := by
  unfold invariantMass
  rw [show -minkowski (m, 0) (m, 0) = m ^ 2 by simp [minkowski, pow_two]]
  exact Real.sqrt_sq hm

theorem rest_at_rest (m : ℝ) (hm : 0 < m) (q : Four) : rest (m, 0) q = q := by
  simp [rest, boostTo, invariantMass_rest m hm.le, hm.ne']

private theorem ordered_lead (i : Hel) : lead (![sc, .inl i] : Spins 2) = 0 := by
  simp [lead, sc]

private theorem ordered_not_allScalar (i : Hel) : ¬ allScalar (![sc, .inl i] : Spins 2) := by
  intro h
  simpa [sc] using h 1

private theorem direction_opposite_first (m : ℝ) (hm : 0 < m) (n : Angle) :
    unitDirection (opposite m n.val 0) = n.val := by
  change unitDirection ((m / 2) • n.val) = n.val
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hm), angle_norm, mul_one,
    inv_smul_smul₀ (half_pos hm).ne']

theorem pairCos_ordered (m : ℝ) (hm : 0 < m) (u v : Angle) (i j : Hel) :
    pairCos (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i] =
      ⟪u.val, v.val⟫_ℝ := by
  simp only [pairCos, opposite_total m hm, rest_at_rest m hm, ordered_lead, nullVec,
    direction_opposite_first m hm]

theorem orderedSG_reduction (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t)
    (v u : Angle) (i j : Hel) :
    let m := c.mass * Real.sqrt t
    let b := ⟪u.val, v.val⟫_ℝ
    let r := (1 - b) / 2
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
    let z := 4 * w / v₀
    let y := hStar * w
    let α := A.zeta (w / A.edge)
    let Q := if w ≤ A.edge then edgeQ A.χ w v₀ else 0
    orderedSG c A t v u i j =
      treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i] *
        (α * Q * (A.u y / y) + (1 - α) * (A.u z / z) : ℝ) := by
  dsimp only
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  have hξ : c.G * invariantMass (total (opposite m u.val)) ^ 2 / c.hbar = t := by
    rw [opposite_total m hm, invariantMass_rest m hm.le]
    dsimp [m, Constants.mass]
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le), Real.sq_sqrt ht.le]
    field_simp [c.gravity.ne', c.quantum.ne']
  unfold orderedSG pairKernel
  dsimp only
  rw [hξ, pairCos_ordered m hm u v i j]
  simp [ordered_not_allScalar j]
  ring

theorem central_pair_parameters (t b : ℝ) (hb : b = 0) :
    let r := (1 - b) / 2
    let d := r * (1 - r)
    let w := t * Real.sqrt (1 - d)
    let v := d / (1 - d) ^ (3 / 2 : ℝ)
    4 * w / v = 9 * t ∧ hStar * w = 9 * t := by
  subst b
  have hd : (1 - (0 : ℝ)) / 2 * (1 - (1 - (0 : ℝ)) / 2) = 1 / 4 := by norm_num
  dsimp only
  rw [hd, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have hroot : 0 < Real.sqrt (3 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrpow : (3 / 4 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (3 / 4) * (3 / 4) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one (by norm_num : (3 / 4 : ℝ) ≠ 0), ← Real.sqrt_eq_rpow]
  constructor
  · rw [hrpow]
    calc
      4 * (t * Real.sqrt (3 / 4)) / ((1 / 4) / (Real.sqrt (3 / 4) * (3 / 4))) =
          12 * t * Real.sqrt (3 / 4) ^ 2 := by
        field_simp [hroot.ne']
        ring
      _ = 9 * t := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 / 4 : ℝ))]; ring
  · have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
    rw [hStar, Real.sqrt_div (by norm_num : 0 ≤ (3 : ℝ)), hs4]
    calc
      6 * Real.sqrt 3 * (t * (Real.sqrt 3 / 2)) = 3 * t * Real.sqrt 3 ^ 2 := by ring
      _ = 9 * t := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]; ring

end QG.Scalar.Scattering
