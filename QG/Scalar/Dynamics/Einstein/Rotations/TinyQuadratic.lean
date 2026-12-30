import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Boson.GraphEstimates

/-! Uniform bounds for the comoving Wick quadratic on the shifted joint graphs. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open private Shear.weighted_norm_continuous from QG.Boson.GraphEstimates

set_option autoImplicit false

private theorem sqrt_log_power_le (n : ℕ) :
    ∃ D > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      Real.sqrt ((1 + Real.log L)^n) ≤ D * L^(1/4 : ℝ) := by
  let δ : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hExponent : δ * n ≤ (1/4 : ℝ) := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(1 + δ⁻¹)^n, by positivity, fun {L} hL => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hBase : 1 ≤ 1 + Real.log L := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hLog : 1 + Real.log L ≤ (1 + δ⁻¹) * L^δ := by
    rw [add_mul, one_mul, mul_comm δ⁻¹, ← div_eq_mul_inv]
    exact add_le_add (Real.one_le_rpow hL hδ.le) (Real.log_le_rpow_div hL₀.le hδ)
  calc
    _ ≤ (1 + Real.log L)^n := Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hBase))
    _ ≤ ((1 + δ⁻¹) * L^δ)^n := pow_le_pow_left₀ (zero_le_one.trans hBase) hLog n
    _ = (1 + δ⁻¹)^n * L^(δ * n) := by rw [mul_pow, Real.rpow_mul_natCast hL₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExponent)
      (by positivity)

/-- On compact Schwartz label sets the comoving quadratic action is uniformly
bounded on each shifted joint graph for `|t| ≤ L^(1/2)`. Its difference from
the identity gains `|t| L^(-3/4)` at the cost of one joint graph order. -/
theorem tiny_quadratic_joint_action {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (m : ℕ) {K : Set Label} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ a ∈ K, ∀ {L : ℝ} (hL : 1 ≤ L) (t : ℝ), |t| ≤ L^(1/2 : ℝ) →
      let E := S.jointEnergy c.hbar 1
      let Q := (A.form (shift (dilate L (amplitude c.hbar a)))).quadraticPart.pullback
        (dilationFrame (zero_lt_one.trans_le hL))
      (∀ {v w : H.E}, Graph (E.power m) v w → E.graphBound m (Q.action S B t v) (C * ‖w‖)) ∧
      (∀ {v w : H.E}, Graph (E.power ((m+1 : ℕ) : ℝ)) v w →
        E.graphBound m (Q.action S B t v - v) (C * |t| * L^(-3/4 : ℝ) * ‖w‖)) := by
  have hScale := S.jointScale (s := 1) c.quantum zero_le_one
  obtain ⟨D, hD, hControl⟩ := QG.Scalar.Laboratory.areaWick_quadratic_graphControl A S B c.quantum hScale
  obtain ⟨J, hJ, hLog⟩ := sqrt_log_power_le (2*(m+1)+5)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (Shear.weighted_norm_continuous c (2*(m+1)+1)).continuousOn
  let A₀ := D m * J * max 1 M
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity [hD m, le_max_left (1 : ℝ) M]
  refine ⟨Real.exp A₀ * max 1 A₀, by positivity [le_max_left (1 : ℝ) A₀], ?_⟩
  intro a ha L hL t ht E Q
  let f := amplitude c.hbar a
  let κ (j : ℕ) := D j * Real.sqrt ((1 + Real.log L)^(2*(j+1)+5)) / L *
    normAmp (weightAmp (labelWeight (2*(j+1)+1)) f)
  have hQ : Q.GraphControl S B E κ := hControl hL (amplitude_valid c.quantum a)
    (fun j => weighted_amplitude_valid j c.quantum a)
  have hL₀ := zero_lt_one.trans_le hL
  have hLabel₀ : 0 ≤ normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) := Real.sqrt_nonneg _
  have hLabel : normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) ≤ max 1 M := by
    have h := hM a ha
    change ‖normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)‖ ≤ M at h
    rw [Real.norm_of_nonneg hLabel₀] at h
    exact h.trans (le_max_right _ _)
  have hκ : κ m ≤ A₀ * L^(-3/4 : ℝ) := by
    calc
      κ m ≤ D m * (J * L^(1/4 : ℝ)) / L * max 1 M := by
        dsimp only [κ]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLog hL) (hD m).le) hL₀.le) hLabel hLabel₀
          (by positivity [hD m])
      _ = A₀ * L^(-3/4 : ℝ) := by
        rw [show (-3/4 : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hL₀, Real.rpow_one]
        dsimp only [A₀]
        ring
  have hTime : κ m * |t| ≤ A₀ := by
    calc
      _ ≤ (A₀ * L^(-3/4 : ℝ)) * L^(1/2 : ℝ) :=
        mul_le_mul hκ ht (abs_nonneg _) (by positivity)
      _ = A₀ * L^(-1/4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hL₀]
        norm_num
      _ ≤ A₀ := mul_le_of_le_one_right hA₀.le
        (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  have hExp := Real.exp_le_exp.mpr hTime
  constructor
  · intro v w hw
    obtain ⟨z, hz, hzN⟩ := hQ.action_bound hScale.nonnegative m t hw
    refine ⟨z, hz, hzN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (hExp.trans (le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left _ _))) (norm_nonneg _)
  · intro v w hw
    obtain ⟨z, hz, hzN⟩ := hQ.action_sub_bound hScale.nonnegative m t hw
    refine ⟨z, hz, hzN.trans ?_⟩
    calc
      _ ≤ |t| * Real.exp A₀ * (max 1 A₀ * L^(-3/4 : ℝ)) * ‖w‖ := by
        have hBound : κ m ≤ max 1 A₀ * L^(-3/4 : ℝ) := hκ.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL₀.le _))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hExp (abs_nonneg _)) hBound (hQ.nonneg m)
            (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))) (norm_nonneg _)
      _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
