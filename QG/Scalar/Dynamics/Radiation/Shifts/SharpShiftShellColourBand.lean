import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourFillingBand
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside

/-! The complete same-colour blocks meeting the first band fit in its
prescribed widened frequency interval. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

private theorem shell_colour_block_enlargement {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop,
      let N := ⌈Real.log d / Real.log 2⌉₊
      let M := 2*Nat.sqrt N
      144*(3+(N : ℝ)+M)*(2 : ℝ)^M ≤ d^η := by
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := 1+(Real.log 2)⁻¹
  let a := 4*Real.log 2/η
  let A := 144*(3+3*k)
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have ha : 0 < a := by dsimp only [a]; positivity
  let b := η/2
  have hb : 0 < b := half_pos hη
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (k*a^2),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*A/b^2)]
    with d hd hLog hLarge hPoly
  intro N M
  have hd₀ := zero_lt_one.trans_le hd
  have hLog₀ : 0 ≤ Real.log d := zero_le_one.trans hLog
  let l := Real.log d
  have hN : (N : ℝ) ≤ k*l := by
    have hCeil := (Nat.ceil_lt_add_one (div_nonneg hLog₀ hLog₂.le)).le
    change (N : ℝ) ≤ l / Real.log 2 + 1 at hCeil
    calc
      _ ≤ l / Real.log 2 + 1 := hCeil
      _ ≤ l / Real.log 2 + l := add_le_add le_rfl hLog
      _ = _ := by dsimp only [k]; ring
  have hkl : 1 ≤ k*l := one_le_mul_of_one_le_of_one_le hk hLog
  have hRootN : (Nat.sqrt N : ℝ) ≤ Real.sqrt (k*l) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (zero_le_one.trans hkl)).mpr
    exact (show (Nat.sqrt N : ℝ)^2 ≤ (N : ℝ) by exact_mod_cast Nat.sqrt_le' N).trans hN
  have hM : (M : ℝ) ≤ 2*Real.sqrt (k*l) := by
    dsimp only [M]
    push_cast
    exact mul_le_mul_of_nonneg_left hRootN (by norm_num)
  have hSqrt : Real.sqrt (k*l) ≤ k*l := by
    exact (Real.sqrt_le_iff).mpr ⟨zero_le_one.trans hkl, le_self_pow₀ hkl (by norm_num)⟩
  have hLin : 144*(3+(N : ℝ)+M) ≤ A*l := by
    dsimp only [A]
    have hM' := hM.trans (mul_le_mul_of_nonneg_left hSqrt (by norm_num))
    nlinarith only [hN, hM', hLog]
  have hPoly' : A*l ≤ d^(η/2) := by
    have h := (div_le_iff₀ (by positivity : 0 < b^2)).mp hPoly
    have hBound := mul_le_mul_of_nonneg_right h hLog₀
    calc
      A*l ≤ (b*l)^2/2 := by nlinarith only [hBound]
      _ ≤ Real.exp (b*l) := by
        have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hb.le hLog₀)
        linarith only [h, mul_nonneg hb.le hLog₀]
      _ = _ := by rw [Real.rpow_def_of_pos hd₀]; exact congrArg Real.exp (mul_comm b l)
  have hRoot : Real.sqrt (k*l) ≤ l/a := by
    refine (Real.sqrt_le_iff).mpr ⟨div_nonneg hLog₀ ha.le, ?_⟩
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0 < a^2)).mpr
    have h := mul_le_mul_of_nonneg_right hLarge hLog₀
    nlinarith only [h]
  have hExp : (2 : ℝ)^M ≤ d^(η/2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_def_of_pos hd₀]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ Real.log 2*(2*Real.sqrt (k*l)) := mul_le_mul_of_nonneg_left hM hLog₂.le
      _ ≤ Real.log 2*(2*(l/a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRoot (by norm_num)) hLog₂.le
      _ = _ := by dsimp only [l, a]; field_simp [hLog₂.ne']; ring
  calc
    _ ≤ d^(η/2)*d^(η/2) :=
      mul_le_mul (hLin.trans hPoly') hExp (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hd₀, add_halves]

/-- The seed is given in ordinary radii. After selecting entire blocks,
its frequencies fit in the prescribed enlargement and its radii satisfy
the incident ceiling of the active-shell estimate. -/
theorem shell_colour_filling_enclosure {n : ℕ} (c : Constants) (w : SplittingWindows n c)
    {C α β η : ℝ} (hC : 1 ≤ C) (hα : α < 1) (hβα : β ≤ α) (hη : 0 < η)
    (hUpper : (14/100 : ℝ) ≤ β-η) :
    ∀ᶠ d : ℝ in atTop, ∀ i : Fin 2,
      let seed := Icc ((d^(-α)/C)/c.length) ((C*d^(-β))/c.length)
      let B := colourFillingRadii w.d w.J i seed
      let I := {e : ℝ | e/c.length ∈ B}
      Icc (d^(-α)/C) (C*d^(-β)) ⊆ I ∧
      I ⊆ Icc (d^(-(α+η))/C) (C*d^(-(β-η))) ∧
      ∀ e ∈ B, e ≤ (C/c.length)*d^(-14/100 : ℝ) := by
  have hC₀ := zero_lt_one.trans_le hC
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), shell_colour_block_enlargement hη,
    shell_impulse_eventual_rpow_le (A := 7) (B := 1/(C*c.length)) (p := -1) (q := -α)
      (by linarith) (by positivity)] with d hd hBlock hSeed
  intro i seed B I
  have hd₀ := zero_lt_one.trans_le hd
  let lo := (d^(-α)/C)/c.length
  let hi := (C*d^(-β))/c.length
  let N := ⌈Real.log d / Real.log 2⌉₊
  let M := 2*Nat.sqrt N
  let K := 144*(3+(N : ℝ)+M)*(2 : ℝ)^M
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKd : K ≤ d^η := hBlock
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hhi : lo ≤ hi := by
    apply div_le_div_of_nonneg_right _ hLength.le
    calc
      d^(-α)/C ≤ d^(-α) := div_le_self (by positivity) hC
      _ ≤ d^(-β) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
      _ ≤ C*d^(-β) := le_mul_of_one_le_left (by positivity) hC
  have hN : d ≤ (2 : ℝ)^N := by
    rw [← Real.exp_log hd₀, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using (div_le_iff₀ hLog₂).mp (Nat.le_ceil (Real.log d / Real.log 2))
  have hCeil : 6/(2 : ℝ)^N < lo := calc
    _ ≤ 6/d := div_le_div_of_nonneg_left (by norm_num) hd₀ hN
    _ < 7/d := div_lt_div_of_pos_right (by norm_num) hd₀
    _ ≤ _ := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hSeed
      exact hSeed.trans_eq (by dsimp only [lo]; ring)
  have hBound : B ⊆ Icc (lo/K) (hi*K) :=
    colourFillingRadii_enclosure w.d w.J w.stage i hlo hhi N hCeil
  have hMin : (d^(-(α+η))/C)/c.length ≤ lo/K := by
    calc
      _ = lo/d^η := by
        dsimp only [lo]
        rw [show -(α+η) = -α-η by ring, Real.rpow_sub hd₀]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left hlo.le hK hKd
  have hMax : hi*K ≤ (C*d^(-(β-η)))/c.length := by
    calc
      _ ≤ hi*d^η := mul_le_mul_of_nonneg_left hKd (hlo.le.trans hhi)
      _ = _ := by
        dsimp only [hi]
        rw [show (C*d^(-β))/c.length*d^η = (C/c.length)*(d^(-β)*d^η) by ring,
          ← Real.rpow_add hd₀, show -β+η = -(β-η) by ring]
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact colourFillingRadii_contains w.d w.J i seed
      ⟨div_le_div_of_nonneg_right he.1 hLength.le, div_le_div_of_nonneg_right he.2 hLength.le⟩
  · intro e he
    have h := hBound he
    exact ⟨(div_le_div_iff_of_pos_right hLength).mp (hMin.trans h.1),
      (div_le_div_iff_of_pos_right hLength).mp (h.2.trans hMax)⟩
  · intro e he
    calc
      e ≤ _ := (hBound he).2.trans hMax
      _ = (C/c.length)*d^(-(β-η)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by linarith))
        (by positivity)

end QG.Scalar.Dynamics.Radiation
