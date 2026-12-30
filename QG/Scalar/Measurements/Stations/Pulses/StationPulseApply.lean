import QG.ScalarModel.Shares
import Mathlib.Tactic.Module

/-! Applying the cut error to the weighted pulse columns. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

private theorem stationPulseApply_leg {H : Hilbert} {σ r : ℝ} {a b d : ℂ}
    (u x y z : H.E)
    (ha : ‖a‖ ≤ 30 * σ) (hb : ‖b‖ ≤ 30 * σ^2) (hd : ‖d‖ ≤ 1000 * σ^2)
    (hu : ‖u‖ ≤ r) (hx : σ * ‖x‖ ≤ r) (hy : σ^2 * ‖y‖ ≤ r) (hz : σ^2 * ‖z‖ ≤ r) :
    ‖u + a • x + b • y + d • z‖ ≤ 1061 * r := by
  have hScale {c : ℂ} {s k : ℝ} {w : H.E}
      (hc : ‖c‖ ≤ k * s) (hw : s * ‖w‖ ≤ r) (hk : 0 ≤ k) : ‖c • w‖ ≤ k * r := calc
    ‖c • w‖ = ‖c‖ * ‖w‖ := norm_smul _ _
    _ ≤ (k * s) * ‖w‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = k * (s * ‖w‖) := mul_assoc _ _ _
    _ ≤ k * r := mul_le_mul_of_nonneg_left hw hk
  calc
    ‖u + a • x + b • y + d • z‖ ≤ ‖u + a • x + b • y‖ + ‖d • z‖ := norm_add_le _ _
    _ ≤ ‖u + a • x‖ + ‖b • y‖ + ‖d • z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖u‖ + ‖a • x‖ + ‖b • y‖ + ‖d • z‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ r + 30 * r + 30 * r + 1000 * r :=
      add_le_add (add_le_add (add_le_add hu (hScale ha hx (by norm_num)))
        (hScale hb hy (by norm_num))) (hScale hd hz (by norm_num))
    _ = _ := by ring

/-- The weighted cut errors on the two sets of columns control their sum. -/
theorem stationPulseApply {H : Hilbert} (E : Op H) (p q xp xm yp ym zp zm : H.E)
    (t : ℝ) (f a b d : ℂ) {σ r : ℝ} (hr : 0 ≤ r)
    (hf : ‖f‖ = 1) (ha : ‖a‖ ≤ 30*σ) (hb : ‖b‖ ≤ 30*σ^2) (hd : ‖d‖ ≤ 1000*σ^2)
    (hp : ‖E p - ((-(2*(t:ℂ))) • xm - (2*(t:ℂ)^2) • ym +
      (2*Complex.I*(t:ℂ)^2) • zp)‖ ≤ r)
    (hq : ‖E q - ((2*(t:ℂ)) • xp + (2*(t:ℂ)^2) • yp -
      (2*Complex.I*(t:ℂ)^2) • zm)‖ ≤ r)
    (hx : σ * ‖E xp - (-(2*(t:ℂ))) • zm‖ ≤ r)
    (hx' : σ * ‖E xm - (2*(t:ℂ)) • zp‖ ≤ r)
    (hy : σ^2 * ‖E yp‖ ≤ r) (hy' : σ^2 * ‖E ym‖ ≤ r)
    (hz : σ^2 * ‖E zp‖ ≤ r) (hz' : σ^2 * ‖E zm‖ ≤ r) :
    let v := conj f • (p + a • xp + b • yp + d • zp) +
      (q - conj a • xm - conj b • ym + conj d • zm)
    let l := 2*(t:ℂ)*f
    let m := 2*(t:ℂ)^2*f
    let n := 2*Complex.I*(t:ℂ)^2 - l*conj a
    ‖E v - (conj f • (l • xp + m • yp + n • zp) +
      (-(conj l • xm) - conj m • ym + conj n • zm))‖ ≤ 2122*r := by
  intro v l m n
  let α : ℂ := 2 * (t : ℂ)
  let β : ℂ := 2 * (t : ℂ)^2
  let γ : ℂ := 2 * Complex.I * (t : ℂ)^2
  let P := (-α) • xm - β • ym + γ • zp
  let Q := α • xp + β • yp - γ • zm
  let X := (-α) • zm
  let Y := α • zp
  let e₁ := E p - P + a • (E xp - X) + b • E yp + d • E zp
  let e₂ := E q - Q + (-conj a) • (E xm - Y) + (-conj b) • E ym + conj d • E zm
  have he₁ : ‖e₁‖ ≤ 1061 * r :=
    stationPulseApply_leg (E p - P) (E xp - X) (E yp) (E zp) ha hb hd hp hx hy hz
  have hca : ‖-conj a‖ ≤ 30 * σ := by simpa only [norm_neg, Complex.norm_conj] using ha
  have hcb : ‖-conj b‖ ≤ 30 * σ^2 := by simpa only [norm_neg, Complex.norm_conj] using hb
  have hcd : ‖conj d‖ ≤ 1000 * σ^2 := by simpa only [Complex.norm_conj] using hd
  have he₂ : ‖e₂‖ ≤ 1061 * r :=
    stationPulseApply_leg (E q - Q) (E xm - Y) (E ym) (E zm) hca hcb hcd hq hx' hy' hz'

  have hUnit : conj f * f = 1 := by rw [Complex.conj_mul', hf, Complex.ofReal_one, one_pow]
  have hl : conj f * l = α := by
    change conj f * (α * f) = α
    rw [mul_left_comm, hUnit, mul_one]
  have hm : conj f * m = β := by
    change conj f * (β * f) = β
    rw [mul_left_comm, hUnit, mul_one]
  have hn : conj f * n = conj f * γ - α * conj a := by
    change conj f * (γ - l * conj a) = _
    rw [mul_sub, ← mul_assoc (conj f) l (conj a), hl]
  have hConjL : conj l = conj f * α := by
    simp only [l, α, map_mul, map_ofNat, Complex.conj_ofReal]
    ring
  have hConjM : conj m = conj f * β := by
    simp only [m, β, map_mul, map_ofNat, map_pow, Complex.conj_ofReal]
    ring
  have hConjN : conj n = -γ - (conj f * α) * a := by
    change conj (γ - l * conj a) = _
    rw [map_sub, map_mul (starRingEnd ℂ) l (conj a), hConjL, Complex.conj_conj]
    simp only [γ, map_mul, map_ofNat, map_pow, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hExpected :
      conj f • (l • xp + m • yp + n • zp) +
        (-(conj l • xm) - conj m • ym + conj n • zm) =
      conj f • (P + a • X) + (Q + (-conj a) • Y) := by
    simp only [smul_add, smul_smul, hl, hm, hn, hConjL, hConjM, hConjN, P, Q, X, Y, smul_sub]
    module
  have hError :
      E v - (conj f • (l • xp + m • yp + n • zp) +
        (-(conj l • xm) - conj m • ym + conj n • zm)) = conj f • e₁ + e₂ := by
    rw [hExpected]
    simp only [v, map_add, map_smul, map_sub, e₁, e₂]
    module
  rw [hError]
  calc
    ‖conj f • e₁ + e₂‖ ≤ ‖conj f • e₁‖ + ‖e₂‖ := norm_add_le _ _
    _ = ‖e₁‖ + ‖e₂‖ := by rw [norm_smul, Complex.norm_conj, hf, one_mul]
    _ ≤ 1061 * r + 1061 * r := add_le_add he₁ he₂
    _ ≤ 2122 * r := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) hr

end QG.Scalar.Measurements.Stations
