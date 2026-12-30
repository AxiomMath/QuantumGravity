import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel

/-! Frobenius contraction in the projected Cartesian spin slots. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- Contracting a real screen tensor with a projected Cartesian slot
returns the corresponding Cartesian entry. -/
theorem mixedRest_screen_slot (k : Space3) (F : Mat3)
    (hs : ∀ a b, F a b = F b a) (ht : ∑ a, F a a = 0)
    (hp : ∀ b, ∑ a, k a * F a b = 0) (i j : Axis) :
    (∑ a, ∑ b, TTproject k (symmetricBasis i j) a b * F a b) = F i j := by
  have hleft (i b : Axis) : (∑ a, Project k a i * F a b) = F i b := by
    have he (a : Axis) : Project k a i * F a b =
        F a b * kr i a - (k i / ‖k‖ ^ 2) * (k a * F a b) := by
      change (kr a i - k a * k i / ‖k‖ ^ 2) * F a b = _
      rw [show kr a i = kr i a by simp [kr, eq_comm]]
      ring
    simp_rw [he, Finset.sum_sub_distrib, sum_mul_kr, ← Finset.mul_sum, hp, mul_zero, sub_zero]
  have hright (a j : Axis) : (∑ b, Project k b j * F a b) = F a j := by
    simp_rw [hs a _]
    exact hleft j a
  have hterm (i j : Axis) :
      (∑ a, ∑ b, Project k a i * Project k b j * F a b) = F i j := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hright]
    exact hleft i j
  have htrace : (∑ a, ∑ b, Project k a b * F a b) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [hleft, ht]
  have htrace' :
      (∑ a, ∑ b, Project k a b * Project k i j * F a b) = 0 := by
    have hm (a b : Axis) : Project k a b * Project k i j * F a b =
        Project k i j * (Project k a b * F a b) := by ring
    simp_rw [hm, ← Finset.mul_sum, htrace, mul_zero]
  simp_rw [ttBasis_apply, ttBasisCoeff, div_mul_eq_mul_div, sub_mul, add_mul,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, htrace', sub_zero]
  rw [hterm, hterm, hs j i]
  ring

/-- The finite Cartesian spin sum of a two-polarization diagonal with
equal magnitude and opposite signs. All four arrays are real. -/
theorem mixedRest_spin_sum_two_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ι → ℝ) (r s : κ → ℝ)
    (hp : ∑ i, p i ^ 2 = 1) (hq : ∑ i, q i ^ 2 = 1)
    (hr : ∑ j, r j ^ 2 = 1) (hs : ∑ j, s j ^ 2 = 1) (hrs : ∑ j, r j * s j = 0)
    (a : ℝ) :
    (∑ i, ∑ j, ‖((a * (p i * r j - q i * s j) : ℝ) : ℂ)‖ ^ 2) = 2 * a ^ 2 := by
  have hinner (i : ι) :
      (∑ j, ‖((a * (p i * r j - q i * s j) : ℝ) : ℂ)‖ ^ 2) =
        a ^ 2 * (p i ^ 2 + q i ^ 2) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have he (j : κ) : (a * (p i * r j - q i * s j)) ^ 2 =
        a ^ 2 * (p i ^ 2 * r j ^ 2 + q i ^ 2 * s j ^ 2 -
          (2 * p i * q i) * (r j * s j)) := by ring
    simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hr, hs, hrs, mul_zero, sub_zero, mul_one]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, hp, hq]
  ring

/-- With the crossed tree in its real screen coordinates, the sum over
the projected Cartesian slots has the canonical coefficient. The premise
is the tree entry formula in those coordinates. -/
theorem mixedRestBorn_spin_sum_of_crossed_entry (c : Constants) (v u : Angle)
    (hb : ⟪u.val, v.val⟫_ℝ < 1)
    (p q r s : Hel → ℝ)
    (hp : ∑ i, p i ^ 2 = 1) (hq : ∑ i, q i ^ 2 = 1)
    (hr : ∑ j, r j ^ 2 = 1) (hs : ∑ j, s j ^ 2 = 1) (hrs : ∑ j, r j * s j = 0)
    (hentry : ∀ i j,
      treeEntry c (opposite 1 u.val) (opposite 1 v.val) ![sc, .inl j] ![sc, .inl i] =
        ((c.vertex ^ 2 / 4 * ((1 + ⟪u.val, v.val⟫_ℝ) / (1 - ⟪u.val, v.val⟫_ℝ)) *
          (p i * r j - q i * s j) : ℝ) : ℂ)) :
    (∑ i, ∑ j, ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j‖ ^ 2) =
      128 * Real.pi ^ 2 * (1 + ⟪u.val, v.val⟫_ℝ) ^ 2 := by
  let b := ⟪u.val, v.val⟫_ℝ
  have hb' : 1 - b ≠ 0 := ne_of_gt (sub_pos.mpr hb)
  have hnormal : c.mass ^ 2 * (c.vertex ^ 2 / 4) = 8 * Real.pi := by
    rw [Constants.mass, Constants.vertex,
      Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le),
      Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) c.gravity.le) c.quantum.le)]
    field_simp [c.gravity.ne', c.quantum.ne']
    ring
  have he (i j : Hel) :
      (1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j =
        ((8 * Real.pi * (1+b) * (p i * r j - q i * s j) : ℝ) : ℂ) := by
    rw [show ⟪v.val, u.val⟫_ℝ = b from real_inner_comm u.val v.val]
    unfold mixedRestBornKernel
    rw [hentry]
    simp only [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    change (1-b) * (c.mass ^ 2 * (c.vertex ^ 2 / 4 * ((1+b) / (1-b)) *
      (p i * r j - q i * s j))) = _
    calc
      _ = (c.mass ^ 2 * (c.vertex ^ 2 / 4)) * ((1+b) * (p i * r j - q i * s j)) := by
        field_simp [hb']
      _ = _ := by rw [hnormal]; ring
  simp only [he]
  rw [mixedRest_spin_sum_two_rows p q r s hp hq hr hs hrs]
  change 2 * (8 * Real.pi * (1+b)) ^ 2 = _
  ring

end QG.Scalar.Scattering
