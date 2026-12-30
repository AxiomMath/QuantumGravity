import QG.ScalarModel.NullProfiles

/-! Rescale the radial energy and inverse bounds for a degree tail. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationDegreeScale (I : Band) {b w L C : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hL : 0 < L) (hC : 0 < C) :
    ∃ R > (0:ℝ), ∀ {N Q η q z u h v E : ℝ}, 1 ≤ N → 0 ≤ Q → 0 ≤ η →
      q ≤ (η/N)^2 * Q → z ≤ (η/N)^2 * Q →
      h^2 ≤ 2*L*q → E ≤ L/(w*(b/N))*q + L*(w*(b/N))/I.A^2*z →
      u ≤ C*h → v^2 ≤ C*(b*E) →
      u ≤ R*η*Real.sqrt Q ∧ v ≤ R*η*Real.sqrt Q := by
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  let K := L/w + L*w*b^2/I.A^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let R := max (C * Real.sqrt (2*L)) (Real.sqrt (C*K))
  refine ⟨R, (show 0 < C * Real.sqrt (2*L) by positivity).trans_le (le_max_left _ _), ?_⟩
  intro N Q η q z u h v E hN hQ hη hq hz hh hE hu hv
  let x := η * Real.sqrt Q
  have hx : 0 ≤ x := mul_nonneg hη (Real.sqrt_nonneg _)
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  have hTail : (η/N)^2 * Q = x^2/N^2 := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt hQ, div_pow]
    ring
  have hDiv (r : ℕ) : x^2/N^r ≤ x^2 := div_le_self (sq_nonneg _) (one_le_pow₀ hN)
  have hRoot {a t : ℝ} (ha : 0 ≤ a) (ht : t^2 ≤ a*x^2) : t ≤ Real.sqrt a * x := by
    simpa only [Real.sqrt_mul ha, Real.sqrt_sq hx] using Real.le_sqrt_of_sq_le ht
  have hh' : h ≤ Real.sqrt (2*L) * x :=
    hRoot (by positivity) (hh.trans (mul_le_mul_of_nonneg_left
      (hq.trans (hTail.le.trans (hDiv 2))) (by positivity)))
  have hEnergy : b*E ≤ K*x^2 := calc
    b*E ≤ b * (L/(w*(b/N))*q + L*(w*(b/N))/I.A^2*z) := mul_le_mul_of_nonneg_left hE hb.le
    _ ≤ b * (L/(w*(b/N))*((η/N)^2 * Q) + L*(w*(b/N))/I.A^2*((η/N)^2 * Q)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_le_mul_of_nonneg_left hz (by positivity))) hb.le
    _ = L/w * (x^2/N) + L*w*b^2/I.A^2 * (x^2/N^3) := by
      rw [hTail]
      field_simp [hb.ne', hw.ne', hNPos.ne', hA.ne']
    _ ≤ L/w * x^2 + L*w*b^2/I.A^2 * x^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hDiv 1) (by positivity))
        (mul_le_mul_of_nonneg_left (hDiv 3) (by positivity))
    _ = K*x^2 := by dsimp only [K]; rw [add_mul]
  have hv' : v ≤ Real.sqrt (C*K) * x :=
    hRoot (mul_nonneg hC.le hK) (hv.trans ((mul_le_mul_of_nonneg_left hEnergy hC.le).trans_eq
      (mul_assoc C K (x^2)).symm))
  suffices u ≤ R*x ∧ v ≤ R*x by simpa only [x, mul_assoc] using this
  refine ⟨?_, hv'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)⟩
  calc
    u ≤ C*h := hu
    _ ≤ (C * Real.sqrt (2*L)) * x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh' hC.le
    _ ≤ R*x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx

end QG.Scalar.Measurements.Stations
