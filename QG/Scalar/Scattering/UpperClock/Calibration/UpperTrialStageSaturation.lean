import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

/-! Choose the upper trial saturation at a fixed stage before any
physical dyadic radius is used. -/

noncomputable section
open Filter MeasureTheory Set Polynomial QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialSoftStage_margin from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a)

/-- A single real polynomial saturates the normalized Wick operators
for every radial scale in the stage. Its finite scalar jets match the
identity on the original small interval. -/
theorem exists_trialStageTaylor_saturation (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    {b : ℝ} (hb : 0 < b) :
    ∃ (C : ℝ) (p : ℝ[X]), 1 ≤ C ∧ p.eval 0 = 0 ∧
      (∀ y ∈ Icc (-C) C, |p.eval y| ≤ 2*b*a^3) ∧
      (∀ k ≤ j, ∀ y ∈ Icc (-(b*a^3)) (b*a^3),
        |iteratedDeriv k p.eval y - iteratedDeriv k id y| ≤ Real.exp (-8*(j : ℝ)^4)*b*a^3) ∧
      (∀ r : ℝ, ∀ hr : 1 ≤ r, ‖trialStageTaylorWick x F j hj ha hr L hL ps‖ ≤ C) := by
  obtain ⟨C, hC, hN⟩ := exists_trialStageTaylorWick_uniform_bound x F j hj ha L hL ps
  have hB : 0 < b*a^3 := mul_pos hb (pow_pos ha _)
  have hε : 0 < Real.exp (-8*(j : ℝ)^4)*b*a^3 := by positivity
  obtain ⟨p, hp₀, hbound, hjets⟩ := exists_trialSaturation hB (le_max_left (b*a^3) C) hε j
  exact ⟨max (b*a^3) C, p, hC.trans (le_max_right _ _), hp₀,
    by simpa only [mul_assoc] using hbound, hjets,
    fun r hr => (hN r hr).trans (le_max_right _ _)⟩

include ha in
/-- Once the degree and the fixed-stage upper momentum radius are known,
a single lower threshold makes the full saturation word fit between
the physical `2ar` and `4ar` cuts at every larger radius. -/
theorem exists_trialStageTaylor_headroom (N : ℕ) (p : ℝ[X]) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      c.mass*(2*a*r) + (p.natDegree : ℝ) *
        (c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r) ≤ c.mass*(4*a*r) := by
  let T := (p.natDegree : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length))
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let K := c.mass * (2*a)
  have hK : 0 < K := mul_pos hm (mul_pos (by norm_num) ha)
  let R₀ := max 1 (max T K⁻¹)
  refine ⟨R₀, le_max_left _ _, fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hTr : T ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hKr : K⁻¹ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have h₁ : T/r ≤ 1 := (div_le_iff₀ hr₀).mpr (by simpa using hTr)
  have h₂ : 1 ≤ K*r := by
    have h := mul_le_mul_of_nonneg_left hKr hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at h
  have he : (p.natDegree : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r) =
      T/r := by simp only [T, mul_div_assoc]
  rw [he]
  have h := h₁.trans h₂
  dsimp [K] at h
  linarith only [h, show c.mass*(4*a*r) = c.mass*(2*a*r) + c.mass*(2*a)*r by ring]

variable {M : UpperMesh} (d : Design c M) {m : ℕ} (A : Data x d.windows a m)

private theorem trialDyadicTaylorWick_norm_le_normalized (i : ℕ) (L : ℝ)
    (hL : 0 < L) (ps : List TrialRealTaylorTerm) :
    ‖trialDyadicTaylorWick x d A i L hL ps‖ ≤ ‖trialNormalizedTaylorWick x d A i L hL ps‖ := by
  let P := x.F.energy.P (Iic (c.mass * (4*a*scale i)))
  let U := x.F.scaling (scale i)
  let N := trialNormalizedTaylorWick x d A i L hL ps
  change ‖P * carry U N * P‖ ≤ ‖N‖
  have hI : IsIdempotentElem P := by
    show P*P = P
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hI, x.F.energy.symm _ measurableSet_Iic⟩
  calc
    _ ≤ ‖P * carry U N‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖carry U N‖) * 1 := mul_le_mul (norm_mul_le _ _) hP (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) hP).trans (carryBound U N)

include hj in
/-- Choose the saturation before the dyadic starts in this stage, and
apply it on every active dyad with the same normalized coefficients.
The same threshold ensures exact cancellation of internal energy cuts. -/
theorem exists_trialStageSoftShell (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) {b : ℝ} (hb : 0 < b)
    (ϑ : Canonical.LogMass.Cutoff) :
    ∃ (R₀ : ℝ) (p : ℝ[X]), 1 ≤ R₀ ∧ p.eval 0 = 0 ∧
      (∀ k ≤ j, ∀ y ∈ Icc (-(b*a^3)) (b*a^3),
        |iteratedDeriv k p.eval y - iteratedDeriv k id y| ≤ Real.exp (-8*(j : ℝ)^4)*b*a^3) ∧
      ∀ i : ℕ, d.windows.stage (scale i) = j → m ≤ i → R₀ ≤ scale i →
        let r := scale i
        let N₀ := trialDyadicTaylorWick x d A i L hL ps
        let T := trialSoftShell x d A i p N₀
        let P := trialSoftEnergyProjection x a i
        IsSelfAdjoint T ∧ P*T = T ∧ T*P = T ∧ A.active*T = T ∧ T*A.active = T ∧
          ‖T‖ ≤ 8*b*a*r ∧ decaysOnFree x T ∧
          Polynomial.aeval N₀ p * x.F.energy.P (Iic (c.mass*(2*a*r))) =
            Polynomial.aeval (carry (x.F.scaling r) (trialNormalizedTaylorWick x d A i L hL ps)) p *
              x.F.energy.P (Iic (c.mass*(2*a*r))) := by
  obtain ⟨C, p, _, hp₀, hp, hjet, hnorm⟩ := exists_trialStageTaylor_saturation x A.profiles j hj A.a_pos L hL ps hb
  obtain ⟨R₀, hR₀, hR⟩ := exists_trialStageTaylor_headroom (c := c) j A.a_pos N p
  refine ⟨R₀, p, hR₀, hp₀, hjet, ?_⟩
  intro i hi hm hri
  obtain ⟨hNM, _, hDecay⟩ := trialDyadicTaylorWick_spec x d A i L hL ps ϑ
  have hBound : ‖trialDyadicTaylorWick x d A i L hL ps‖ ≤ C := by
    refine (trialDyadicTaylorWick_norm_le_normalized x d A i L hL ps).trans ?_
    rw [trialNormalizedTaylorWick_eq_stage]
    subst j
    exact hnorm _ _
  obtain ⟨hs, h₁, h₂, ha₁, ha₂, hNorm, hD⟩ := trialSoftShell_spec x d A hm p hNM hDecay hp₀
    hb.le hBound hp (trialSoftStage_margin A.stage_min i)
  refine ⟨hs, h₁, h₂, ha₁, ha₂, hNorm, hD, ?_⟩
  apply trialDyadicTaylorWick_saturation x d A i L hL ps N hN
  rw [hi]
  exact hR (scale i) hri

end QG.Scalar.Scattering
