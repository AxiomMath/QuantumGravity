import QG.Scalar.Geometry.Spacetime.ADMLegendre
import QG.Scalar.Geometry.Spacetime.ADMSpatialAlgebra

/-! Lower both indices in the canonical momentum force, then express its
kinetic term using the spatial second fundamental form. -/

noncomputable section
open QG.ScalarModel QG.Geometry Matrix
open scoped Classical Matrix

namespace QG.Scalar.Geometry.ADM

open Hamiltonian

theorem normalizedMomentum_secondForm {h P : Mat3} (hh : h.PosDef) (γ : ℝ) :
    let K := canonicalSecondForm γ h P
    (γ / Real.sqrt h.det) • (h * P * h) = K - ((h⁻¹ * K).trace) • h := by
  let K := canonicalSecondForm γ h P
  let a := γ / Real.sqrt h.det
  have htr : (h⁻¹ * K).trace = -(a * dot3 h P / 2) := by
    rw [canonicalSecondForm_mixed γ hh]
    have ht : (P * h).trace = dot3 h P := by
      rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq, Matrix.trace_mul_comm]
    simp only [Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, ht]
    have h₁ : (1 : Mat3).trace = 3 := by simp
    rw [h₁]
    ring
  change a • (h * P * h) = K - ((h⁻¹ * K).trace) • h
  rw [htr]
  unfold K canonicalSecondForm
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, a]
  ring

private theorem lower_raised (h B D : Mat3) (hB : h * B = 1)
    (hB' : B * h = 1) (hs : B.IsSymm) :
    h * raised B D * h = D := by
  rw [raised_mul hs]
  calc
    _ = (h * B) * D * (B * h) := by noncomm_ring
    _ = _ := by simp only [hB, hB', Matrix.one_mul, Matrix.mul_one]

theorem loweredPressure {h P : Mat3} (hh : h.PosDef) (hP : P.IsSymm) (γ w : ℝ) (d : Axis → ℝ) :
    let v := Real.sqrt h.det
    let B := h⁻¹
    let K := canonicalSecondForm γ h P
    let θ := (B * K).trace
    let q := (B * (K * B * K)).trace
    (γ / v) • (h * pressure γ h P w d * h) =
      (2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • h +
        γ • ((((B * dyad d d).trace - (w / v)^2) / 4) • h - (1/2 : ℝ) • dyad d d) := by
  dsimp only
  let v := Real.sqrt h.det
  let a := γ / v
  let B := h⁻¹
  let K := canonicalSecondForm γ h P
  let θ := (B * K).trace
  let q := (B * (K * B * K)).trace
  let S := a • (h * P * h)
  let D := dyad d d
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hx : h * B = 1 := Matrix.mul_nonsing_inv _ hunit
  have hy : B * h = 1 := Matrix.nonsing_inv_mul _ hunit
  have hb : B.IsSymm := (isHermitian_iff_isSymm.mp hh.1).inv
  have hS : S = K - θ • h := normalizedMomentum_secondForm hh γ
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have ha : a * v = γ := div_mul_cancel₀ _ hv
  have hQ : a^2 * square h P = q - θ^2 := by
    have h := canonicalSecondForm_trace hh hP γ 1
    dsimp only at h
    simp only [one_smul, one_mul, neg_mul] at h
    have hq : (B * (K * B * K)).trace = ((B * K) * (B * K)).trace := by
      simp only [Matrix.mul_assoc]
    rw [show q = _ from hq]
    change θ^2 - ((B * K) * (B * K)).trace = -(a^2 * square _ P) at h
    linarith only [h]
  have ht : a * dot3 h P = -2 * θ := by
    have hm := canonicalSecondForm_mixed γ hh (P := P)
    have hEq := congrArg Matrix.trace hm
    change θ = _ at hEq
    have htr : (P * h).trace = dot3 h P := by
      rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq, Matrix.trace_mul_comm]
    simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul] at hEq
    change θ = a * (_ - dot3 h P / 2 * 3) at hEq
    linarith only [hEq]
  have hG : gradPair B d = (B * D).trace := by rw [gradPair_eq, dot3_trace, hb.eq]
  have hZ : (a^2) • (h * (P * h * P) * h) = S * B * S := by
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have he : h * (P * h * P) * h = h * P * h * B * (h * P * h) := by
      calc
        _ = h * P * h * (B * h) * P * h := by rw [hy, Matrix.mul_one]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [he, pow_two]
  have hSB : S * B * S = K * B * K - (2 * θ) • K + θ^2 • h := by
    rw [hS]
    have hL : h * B * K = K := by rw [hx, Matrix.one_mul]
    have hR : K * B * h = K := by rw [Matrix.mul_assoc, hy, Matrix.mul_one]
    have hH : h * B * h = h := by rw [hx, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, hL, hR, hH]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change a • (h * pressure γ h P w d * h) =
    (2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • h +
      γ • ((((B * D).trace - (w / v)^2) / 4) • h - (1/2 : ℝ) • D)
  have hBinv : h * B * h = h := by rw [hx, Matrix.one_mul]
  change a • (h * (a • ((2 : ℝ) • (P * h * P) - dot3 h P • P -
      (square h P / 2) • B) + v • (((gradPair B d - (w/v)^2) / 4) • B -
      (1/2 : ℝ) • raised B D)) * h) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub, hBinv, lower_raised h B D hx hy hb, hG,
    smul_smul]
  have h₂ : a * (a * 2) = 2 * a^2 := by ring
  have h₃ : a * (a * dot3 h P) = a * (-2 * θ) := by rw [ht]
  have h₄ : a * (a * (square h P / 2)) = (q - θ^2) / 2 := by
    rw [show a * (a * (square h P / 2)) = (a^2 * square h P)/2 by ring, hQ]
  rw [h₂, h₃, h₄]
  rw [← smul_smul, hZ, hSB]
  have h₅ : (a * (-2 * θ)) • (h * P * h) = (-2 * θ) • S := by
    change _ = (-2 * θ) • (a • (h * P * h))
    rw [smul_smul, mul_comm]
  rw [h₅, hS]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (((((B * D).trace - (w / v)^2) / 4) * h i j -
    (1/2) * D i j)) * ha


theorem loweredStress (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (r : Space3) (hh : (z.metric c p r).PosDef) (hP : (z.momentum c p r).IsSymm) :
    let h := z.metric c p r
    let B := h⁻¹
    let K := canonicalSecondForm c.gamma h (z.momentum c p r)
    let θ := (B * K).trace
    let q := (B * (K * B * K)).trace
    let R := Matrix.of (ricci3 (z.metric c p) r)
    let H := CurvatureChange.hessian (z.metric c p) N r
    let d := fun i => partialD z.phi i r
    let D := dyad d d
    let b := z.pi r / Real.sqrt h.det
    (c.gamma / Real.sqrt h.det) • (h * Hamiltonian.stress c z p N r * h) =
      N r • R - H + ((B * H).trace - N r * (B * R).trace / 2) • h +
        N r • ((2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • h) +
        (N r * c.gamma) • ((((B * D).trace - b^2) / 4) • h - (1/2 : ℝ) • D) := by
  dsimp only
  let h := z.metric c p r
  let B := h⁻¹
  let v := Real.sqrt h.det
  let a := c.gamma / v
  let R : Mat3 := Matrix.of (ricci3 (z.metric c p) r)
  let H := CurvatureChange.hessian (z.metric c p) N r
  let X := Hamiltonian.pressure c.gamma h (z.momentum c p r) (z.pi r) (fun i => partialD z.phi i r)
  let Y := CurvatureChange.load (z.metric c p) N r
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hb : B.IsSymm := (isHermitian_iff_isSymm.mp hh.1).inv
  have hx : h * B = 1 := Matrix.mul_nonsing_inv _ hunit
  have hy : B * h = 1 := Matrix.nonsing_inv_mul _ hunit
  have hhb : h * B * h = h := by rw [hx, Matrix.one_mul]
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have ha : a * (v / c.gamma) = 1 := by dsimp [a]; field_simp
  have hGt : dot3 B H = (B * H).trace := by rw [dot3_trace, hb.eq]
  have hRt : scalar3 (z.metric c p) r = (B * R).trace := by
    change dot3 B R = _
    rw [dot3_trace, hb.eq]
  have hY : h * Y * h =
      N r • R - H + ((B * H).trace - N r * (B * R).trace / 2) • h := by
    change h * (N r • (raised B R - (scalar3 (z.metric c p) r / 2) • B) +
      (dot3 B H • B - raised B H)) * h = _
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, lower_raised h B R hx hy hb, lower_raised h B H hx hy hb,
      hhb, hGt, hRt, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change a • (h * ((v / c.gamma) • Y + N r • X) * h) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [smul_smul, ha, one_smul, smul_comm a (N r), hY, loweredPressure hh hP]
  simp only [smul_add, smul_smul]
  abel

end QG.Scalar.Geometry.ADM
