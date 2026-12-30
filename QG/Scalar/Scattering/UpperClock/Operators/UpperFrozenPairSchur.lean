import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! Small-mass Schur bounds retaining the lab-energy denominator. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private invariantMass_le_lab_energy pair_lab_power_log_bound
  from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

set_option maxHeartbeats 800000 in
/-- An invariant-mass ceiling alone gives the small-mass gain in both
absolute pair Schur integrals with the lab-energy normalization. -/
theorem exists_pair_energy_normalized_small_mass_schur (A : CollisionData) (c : Constants) :
    ∃ d > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ (adjusted : Bool) (i j : Spins 2) (P : Four), P ∈ futureCone → invariantMass P ≤ D → ∀ a : Angle,
        let M := pairEnergyNormalizedKernel (pairKernel A c adjusted)
        let S := K * (D * (1 + |Real.log D|)^6)
        (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S ∧
        (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S := by
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨e, he, N, hN, hns⟩ := pairKernel_nonscalar_schur_small A c hC
  obtain ⟨T, hT, hs⟩ := scalar_pairKernel_fibre_rows_small A c
  let ε := min e (min 1 (A.edge / 2))
  have hε : 0 < ε := lt_min he.1 (lt_min one_pos (half_pos A.small.2.1))
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos c.gravity c.quantum)
  let d := Real.sqrt ε / B
  have hd : 0 < d := div_pos (Real.sqrt_pos.mpr hε) hB
  let W := max N T
  have hW : 0 ≤ W := hN.trans (le_max_left _ _)
  let L : ℝ := 2^6 * (Nat.factorial 6 : ℝ) * Real.sqrt (2 * Real.exp 1)
  let U := 3 + |Real.log (2 / B^2)|
  let K := W * (L * B^2 * U^6)
  refine ⟨d, hd, K, by dsimp only [K, L, U]; positivity, ?_⟩
  intro D hD adjusted i j P hP hmD a M S
  let m := invariantMass P
  let t := c.G * m^2 / c.hbar
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have ht : 0 < t := by dsimp only [t]; positivity [c.gravity, c.quantum]
  have htEq : t = (B * m)^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.gravity.le c.quantum.le)]
    dsimp only [t]
    ring
  have hBD : B * D ≤ Real.sqrt ε := by
    have h := (le_div_iff₀ hB).mp hD.2
    exact (mul_comm B D).le.trans h
  have hBD₁ : B * D ≤ 1 := hBD.trans (Real.sqrt_le_one.mpr
    ((min_le_left _ _ : ε ≤ e).trans he.2))
  have hte : t ≤ ε := by
    rw [htEq, ← Real.sq_sqrt hε.le]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
      hmD hB.le).trans hBD) _
  let p := boostedRestPair P
  let ℓ := t * (1 + Real.log (2/t))^6
  have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; positivity
  have hrow :
      (∫⁻ b, ‖pairKernel A c adjusted (p a) (p b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (W * ℓ) ∧
      (∫⁻ b, ‖pairKernel A c adjusted (p b) (p a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (W * ℓ) := by
    by_cases hall : allScalar i ∧ allScalar j
    · have hb := hs P hP ⟨ht, hte.trans (min_le_right _ _)⟩ adjusted i j hall.1 hall.2 a
      have hle : ENNReal.ofReal (T * t * (1 + Real.log (2/t))^6) ≤ ENNReal.ofReal (W * ℓ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ
      exact ⟨hb.1.trans hle, hb.2.trans hle⟩
    · have hb := hns P hP (htree P hP) (hte.trans (min_le_left _ _)) adjusted i j hall a
      have hle := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left N T) hℓ)
      exact ⟨hb.1.trans hle, hb.2.trans hle⟩
  have hℓE : ℓ ≤ (L * B^2 * U^6 * (D * (1 + |Real.log D|)^6)) * P.1 := by
    dsimp only [ℓ]
    rw [htEq]
    exact (pair_lab_power_log_bound hB hm le_rfl hmD hBD₁).trans
      (mul_le_mul_of_nonneg_left (invariantMass_le_lab_energy hP) (by positivity [hD.1]))
  have hp (b : Angle) : total (p b) = P := total_boostedRestPair P hP b
  have hpmeas : Measurable p := by
    simpa only [Function.comp_def, p] using
      measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
  have hmeas := measurable_pairKernel A c adjusted i j
  have hr : Measurable (fun b => pairKernel A c adjusted (p a) (p b) i j) := by
    have h := (hmeas.comp (measurable_prodMk_left (x := p a))).comp hpmeas
    simpa only [Function.comp_def] using h
  have hc : Measurable (fun b => pairKernel A c adjusted (p b) (p a) i j) := by
    have h := (hmeas.comp (measurable_prodMk_right (y := p a))).comp hpmeas
    simpa only [Function.comp_def] using h
  have hS : S = W * (L * B^2 * U^6 * (D * (1 + |Real.log D|)^6)) := by dsimp only [S, K]; ring
  constructor
  · change (∫⁻ b, ‖pairKernel A c adjusted (p a) (p b) i j / ((total (p a)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
    simp only [hp a, hS]
    exact lintegral_enorm_div_energy_le
      (F := fun b => pairKernel A c adjusted (p a) (p b) i j) hr hE hW hℓE hrow.1
  · change (∫⁻ b, ‖pairKernel A c adjusted (p b) (p a) i j / ((total (p b)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
    simp only [hp, hS]
    exact lintegral_enorm_div_energy_le
      (F := fun b => pairKernel A c adjusted (p b) (p a) i j) hc hE hW hℓE hrow.2

end QG.Scalar.Scattering
