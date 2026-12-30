import QG.Oscillator.Comparison

/-! Relative operator and form bounds, uniform over the full strength interval
and each bounded set of lower-order coefficients. -/
noncomputable section
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

/-- Absorb one less power by choosing a large positive shift. -/
theorem absorb_power (j : ℕ) {K c ε : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 ≤ x → K * x^j ≤ ε * (c * x^(j+1) + R) := by
  let t := K / (ε * c)
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨1 + K * t^j / ε, by positivity, fun x hx => ?_⟩
  rw [mul_add ε, mul_add ε, mul_div_cancel₀ _ he.ne']
  rcases le_total x t with h | h
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h j) hK).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  · have hb : K ≤ x * (ε * c) := (div_le_iff₀ (by positivity : 0 < ε * c)).mp h
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hx j)).trans ?_
    rw [show x * (ε * c) * x^j = ε * (c * x^(j+1)) by ring]
    exact le_add_of_nonneg_right (by positivity)

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- At every output order k, a degree ≤ 2j polynomial costs j powers of 1+N. -/
theorem polyQuant_power_bound (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*j) → ∀ p,
      ‖core hh U (weight hh U (powerWeight k) (polyQuant hbar q p))‖ ≤
        C * coeffNorm q * ‖core hh U (weight hh U (powerWeight (k+j)) p)‖ := by
  simpa only [← mul_add, halfWeight_even] using polyQuant_bound hh U (2*k) (2*j)

theorem polyQuant_norm_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*j) → ∀ p,
      ‖core hh U (polyQuant hbar q p)‖ ≤
        C * coeffNorm q * ‖core hh U (weight hh U (powerWeight j) p)‖ := by
  have h0 : powerWeight (n := n) 0 = fun _ => 1 := by funext m; simp [powerWeight]
  simpa only [h0, weight_one, Module.End.one_apply, Nat.zero_add] using
    polyQuant_power_bound hh U 0 j

/-- One common shift works at every w and every lower polynomial of the specified size. -/
theorem relative_bounds (hn : 0 < n) (b : Series) {d : ℕ} (hd : Even d)
    {L ε : ℝ} (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (w : Wall) (q : SymbolPoly n), (∀ a ∈ q, a.2.length ≤ d) →
      coeffNorm q ≤ L → ∀ p : CorePoly n,
      let x := core hh U p
      let y := core hh U (polyQuant hbar q p)
      let z := core hh U (weight hh U (wallWeight hbar b d w) p) + (R : ℂ) • x
      ‖y‖ ≤ ε * ‖z‖ ∧ ‖⟪x,y⟫_ℂ‖ ≤ ε * (⟪x,z⟫_ℂ).re := by
  obtain ⟨c, _, hc, _, hw⟩ := wall_comparison hh hn b d
  obtain ⟨C, hC, hop⟩ := polyQuant_norm_bound hh U (d/2)
  obtain ⟨D, hD, hform⟩ := polyQuant_form_bound hh U (d/2)
  let K := max C D * L
  have hK : 0 ≤ K := mul_nonneg (hC.le.trans (le_max_left _ _)) hL
  obtain ⟨R, hR, hscalar⟩ := absorb_power (d/2) hK hc he
  refine ⟨R, hR, fun w q hq hLq p => ?_⟩
  have hdeg : ∀ a ∈ q, a.2.length ≤ 2*(d/2) := by rwa [Nat.two_mul_div_two_of_even hd]
  let a := wallWeight (n := n) hbar b d w
  have hsmall (m : Occupation n) : K * powerWeight (d/2) m ≤ ε * (a m + R) :=
    (hscalar (1 + level m) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hw w m).1 R) he.le)
  dsimp only
  rw [← weight_shift]
  constructor
  · refine (hop q hdeg p).trans ?_
    have hCK : C * coeffNorm q ≤ K :=
      mul_le_mul (le_max_left _ _) hLq (coeffNorm_nonneg _) (hC.le.trans (le_max_left _ _))
    refine (mul_le_mul_of_nonneg_right hCK (norm_nonneg _)).trans ?_
    have hs := weight_norm_scaled_le hh U (s := K) (t := ε) (a := powerWeight (d/2))
      (b := fun m => a m + R) he.le (fun m => by
        rw [abs_of_nonneg (mul_nonneg hK (powerWeight_pos _ _).le)]
        exact hsmall m) p
    rwa [abs_of_nonneg hK] at hs
  · refine (hform q hdeg p).trans ?_
    have hDK : D * coeffNorm q ≤ K :=
      mul_le_mul (le_max_right _ _) hLq (coeffNorm_nonneg _) (hD.le.trans (le_max_right _ _))
    refine (mul_le_mul_of_nonneg_right hDK (sq_nonneg _)).trans ?_
    rw [← powerWeight_form, weight_form, weight_form, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsmall m) (sq_nonneg _)

/-- Core estimates at smallness one half, in terms of the actual full polynomial. -/
theorem wall_estimates (hn : 0 < n) (b : Series) {d : ℕ} (hd : Even d)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (w : Wall) (q : SymbolPoly n), (∀ a ∈ q, a.2.length ≤ d) →
      coeffNorm q ≤ L → ∀ p : CorePoly n,
      let x := core hh U p
      let t := core hh U (polyQuant hbar (addWall b d w q) p)
      let a := core hh U (weight hh U (wallWeight hbar b d w) p)
      ‖t - a‖ ≤ 1/2 * ‖a + (R : ℂ) • x‖ ∧
      -R * ‖x‖^2 ≤ (⟪x,t⟫_ℂ).re ∧
      ‖core hh U (weight hh U (powerWeight (d/2+1)) p)‖ ≤ C * (‖t‖ + ‖x‖) := by
  obtain ⟨R, hR, h⟩ := relative_bounds hh U hn b hd hL (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨c, _, hc, _, hw⟩ := wall_comparison hh hn b d
  refine ⟨R, 2 * (1+R) / c, hR, by positivity, fun w q hq hLq p => ?_⟩
  let x := core hh U p
  let t := core hh U (polyQuant hbar (addWall b d w q) p)
  let a := core hh U (weight hh U (wallWeight hbar b d w) p)
  let y := core hh U (polyQuant hbar q p)
  let z := a + (R : ℂ) • x
  have ht : t = y + a := wall_quant_core hh U b d w q p
  have hsum : t + (R : ℂ) • x = y + z := by rw [ht, add_assoc]
  obtain ⟨h1, h2⟩ := h w q hq hLq p
  change ‖y‖ ≤ 1/2 * ‖z‖ at h1
  change ‖⟪x,y⟫_ℂ‖ ≤ 1/2 * (⟪x,z⟫_ℂ).re at h2
  refine ⟨by change ‖t - a‖ ≤ _; rwa [ht, add_sub_cancel_right], ?_, ?_⟩
  · have hp : 0 ≤ (⟪x,t + (R : ℂ) • x⟫_ℂ).re := by
      rw [hsum, inner_add_right, Complex.add_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm ⟪x,y⟫_ℂ)).1, norm_nonneg ⟪x,y⟫_ℂ]
    rw [inner_add_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul, show (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]] at hp
    change -R * ‖x‖ ^ 2 ≤ (⟪x,t⟫_ℂ).re
    linarith
  · have hs := weight_norm_scaled_le hh U (s := c) (t := 1) (a := powerWeight (d/2+1))
      (b := fun m => wallWeight hbar b d w m + R) zero_le_one (fun m => by
        rw [abs_of_nonneg (mul_nonneg hc.le (powerWeight_pos _ _).le), one_mul]
        exact (hw w m).1.trans (le_add_of_nonneg_right hR.le)) p
    rw [abs_of_pos hc, one_mul, weight_shift] at hs
    have hn : ‖z‖ ≤ 2 * (‖t‖ + R * ‖x‖) := by
      have hl := norm_sub_le (t + (R : ℂ) • x) y
      rw [hsum, add_sub_cancel_left, ← hsum] at hl
      have hu := norm_add_le t ((R : ℂ) • x)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le] at hu
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
    refine hs.trans (hn.trans ?_)
    change 2 * (‖t‖ + R * ‖x‖) ≤ 2 * (1 + R) * (‖t‖ + ‖x‖)
    nlinarith [mul_nonneg hR.le (norm_nonneg t), norm_nonneg x]

end QG.Oscillator
