import QG.Scalar.Measurements.Stations.Pulses.StationMomentControl

/-! Ordered actions of the shifted logarithm, its central value and both Taylor errors. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {ι : Type} [Fintype ι]
    {E : Submodule ℂ H.E} {R : AxisIndex ι → Module.End ℂ H.E}
    {W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ}

/-- Charge a single insertion and retain every ordered continuation. -/
def StationMomentStep (E : Submodule ℂ H.E) (R : AxisIndex ι → Module.End ℂ H.E)
    (W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (A : Module.End ℂ H.E) (r : ℝ) : Prop :=
  ∀ {n : ℕ} {u : H.E} {b : ℝ}, StationMomentControl E R W (n+1) u b →
    StationMomentControl E R W n (A u) (b*r)

theorem stationPulseHalf {C D : Module.End ℂ H.E} {r : ℝ}
    (hc : StationMomentStep E R W C r) (hd : StationMomentStep E R W D r) :
    StationMomentStep E R W ((2:ℂ)⁻¹ • (C-D)) r := by
  intro n u b hu
  refine (((hc hu).sub (hd hu)).smul (2:ℂ)⁻¹).mono ?_
  rw [norm_inv, Complex.norm_ofNat]
  linarith

private theorem pulseFactors_add (R : AxisIndex ι → Module.End ℂ H.E)
    (M P Q : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (μ s : ℝ) :
    stationMomentShift R (M + s • P + s^2 • Q) μ =
      stationMomentShift R M μ + (s:ℂ) • stationMomentRaw R P +
        ((s:ℂ)^2) • stationMomentRaw R Q := by
  simp only [stationMomentShift, stationMomentRaw, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, add_smul,
    mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  abel

private theorem pulseFactors_bounds {K ε σ r s m p q : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (hσ : 0 < σ)
    (hs : |s| ≤ σ) (hr : σ*r = 3*K*ε)
    (hm : σ*m ≤ K*ε) (hp : σ^2*p ≤ K*ε^2) (hq : σ^3*q ≤ K*ε^4)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) :
    m ≤ r ∧ m + |s| * p + |s|^2*q ≤ r ∧
    |s| * p + |s|^2*q ≤ σ*r^2 ∧ |s|^2*q ≤ σ^2*r^3 := by
  have hk : 0 ≤ K := zero_le_one.trans hK
  have h₂ : ε^2 ≤ ε := sq_le hε hsmall
  have h₄ : ε^4 ≤ ε^2 := pow_le_pow_of_le_one hε hsmall (by decide)
  have h₃ : ε^4 ≤ ε^3 := pow_le_pow_of_le_one hε hsmall (by decide)
  have hs₁ : σ*(|s| * p) ≤ K*ε^2 := by
    refine le_trans ?_ hp
    rw [← mul_assoc, pow_two]
    gcongr
  have hs₂ : σ*(|s|^2*q) ≤ K*ε^4 := by
    refine le_trans ?_ hq
    rw [← mul_assoc, pow_succ' σ 2]
    gcongr
  have hK₂ : K ≤ K^2 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 2 by decide)
  have hK₃ : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by decide)
  refine ⟨(mul_le_mul_iff_right₀ hσ).mp ?_,(mul_le_mul_iff_right₀ hσ).mp ?_,
    (mul_le_mul_iff_right₀ hσ).mp ?_,(mul_le_mul_iff_right₀ hσ).mp ?_⟩
  · rw [hr]
    linarith only [hm,mul_nonneg hk hε]
  · rw [hr, mul_add, mul_add]
    linarith only [hm,hs₁,hs₂,mul_le_mul_of_nonneg_left h₂ hk,
      mul_le_mul_of_nonneg_left h₄ hk]
  · rw [show σ*(σ*r^2) = (σ*r)^2 by ring,hr,mul_add]
    linarith only [hs₁,hs₂,mul_le_mul_of_nonneg_left h₄ hk,
      mul_le_mul_of_nonneg_right hK₂ (sq_nonneg ε),sq_nonneg (K*ε)]
  · rw [show σ*(σ^2*r^3) = (σ*r)^3 by ring,hr]
    linarith only [hs₂,mul_le_mul_of_nonneg_left h₃ hk,
      mul_le_mul_of_nonneg_right hK₃ (pow_nonneg hε 3),
      pow_nonneg (mul_nonneg hk hε) 3]

/-- The same unit cost r works at every insertion, including after a flag switch.
The two errors gain respectively one and two further powers of σ r. -/
theorem stationPulseFactors (E : Submodule ℂ H.E) (R : AxisIndex ι → Module.End ℂ H.E)
    (W M P Q : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    (hm : Mᵀ = M) (hp : Pᵀ = P) (hq : Qᵀ = Q) (μ : ℝ)
    {K ε σ r s : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1) (hσ : 0 < σ)
    (hs : |s| ≤ σ) (hr : σ*r = 3*K*ε)
    (hM : σ * stationMomentCost W M μ ≤ K*ε)
    (hP : σ^2 * stationMomentCost W P 0 ≤ K*ε^2)
    (hQ : σ^3 * stationMomentCost W Q 0 ≤ K*ε^4) :
    let C := stationMomentShift R M μ
    let D := stationMomentRaw R P
    let A := stationMomentShift R (M + s • P + s^2 • Q) μ
    StationMomentStep E R W C r ∧ StationMomentStep E R W A r ∧
    StationMomentStep E R W (A - C) (σ*r^2) ∧
    StationMomentStep E R W (A - (C + (s:ℂ) • D)) (σ^2*r^3) := by
  intro C D A
  let B := stationMomentRaw R Q
  have he : A = C + (s:ℂ) • D + (s:ℂ)^2 • B := pulseFactors_add R M P Q μ s
  obtain ⟨h₀,h₁,h₂,h₃⟩ := pulseFactors_bounds hK hε hsmall hσ hs hr hM hP hQ
    (add_nonneg (norm_nonneg _) (abs_nonneg _)) (add_nonneg (norm_nonneg _) (abs_nonneg _))
  have hraw {n : ℕ} {u : H.E} {b : ℝ} (hu : StationMomentControl E R W (n+1) u b)
      (N : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (hn : Nᵀ = N) (l : ℕ) :
      StationMomentControl E R W n ((s:ℂ)^l • stationMomentRaw R N u)
        (b * (|s|^l * stationMomentCost W N 0)) := by
    have h := (hu.step N 0 hn).smul ((s:ℂ)^l)
    simpa only [stationMomentShift, Complex.ofReal_zero, zero_smul, sub_zero, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, mul_left_comm b] using h
  have hsum {n : ℕ} {u : H.E} {b : ℝ} (hu : StationMomentControl E R W (n+1) u b) :
      StationMomentControl E R W n (((s:ℂ) • D + (s:ℂ)^2 • B) u)
        (b * (|s| * stationMomentCost W P 0 + |s|^2*stationMomentCost W Q 0)) := by
    rw [mul_add]
    simpa only [pow_one, LinearMap.add_apply, LinearMap.smul_apply, D, B] using
      (hraw hu P hp 1).add (hraw hu Q hq 2)
  refine ⟨?_,?_,?_,?_⟩
  · intro n u b hu
    exact (hu.step M μ hm).mono (mul_le_mul_of_nonneg_left h₀
      ((norm_nonneg u).trans hu.base.2))
  · intro n u b hu
    rw [he, add_assoc]
    apply ((hu.step M μ hm).add (hsum hu)).mono
    rw [← mul_add, ← add_assoc]
    exact mul_le_mul_of_nonneg_left h₁ ((norm_nonneg u).trans hu.base.2)
  · intro n u b hu
    rw [he, add_assoc, add_sub_cancel_left]
    exact (hsum hu).mono (mul_le_mul_of_nonneg_left h₂ ((norm_nonneg u).trans hu.base.2))
  · intro n u b hu
    rw [he, add_sub_cancel_left]
    exact (hraw hu Q hq 2).mono (mul_le_mul_of_nonneg_left h₃ ((norm_nonneg u).trans hu.base.2))

end QG.Scalar.Measurements.Stations
