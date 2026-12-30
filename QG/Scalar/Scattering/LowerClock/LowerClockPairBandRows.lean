import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! Summable absolute Schur bounds for the actual adjusted pair bands. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

private theorem norm_pairBand_le (d : Data) (A : CollisionData) (c : Constants)
    (k : ℕ) (p q : Shell 2) (i j : Spins 2) :
    ‖block d A c (2*k+1) 2 2 p q i j‖ₑ ≤ ‖pairKernel A c true p q i j‖ₑ := by
  rw [block_original]
  simp only [originalLaw, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (d.nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (norm_nonneg _) (lowerClock_angular_le_one d _ _))

/-- With the canonical angle measure, both row orientations have summable
band bounds while retaining a positive power of the invariant mass scale. -/
theorem lowerClock_pairBands_fibre_rows (d : Data) (A : CollisionData) (c : Constants) :
    ∃ e ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)), ∃ C ≥ (0 : ℝ),
      ∀ (k : ℕ) (P : Four), P ∈ futureCone →
        let t := c.G * invariantMass P ^ 2 / c.hbar
        t ≤ e → ∀ (a : Angle) (i j : Spins 2),
          let M := block d A c (2*k+1) 2 2
          let S := ENNReal.ofReal (C * Real.sqrt t / ((k : ℝ) + 1)^2)
          (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ S ∧
          (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ S := by
  obtain ⟨C₀, hC₀, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨e, he, N, hN, hns⟩ := pairKernel_nonscalar_schur_small A c hC₀
  obtain ⟨T, hT, hsc⟩ := scalar_pairKernel_fibre_rows_small A c
  obtain ⟨F, -, hindex⟩ := lowerClock_pair_band_index d A c
  let E := min e (min 1 (A.edge / 2))
  let W := max T N
  let L : ℝ := 2^10 * (Nat.factorial 10 : ℝ) * Real.sqrt (2 * Real.exp 1)
  let C := W * F^2 * L
  have hW : 0 ≤ W := hT.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp only [C, L]; positivity
  refine ⟨E, ⟨lt_min he.1 (lt_min one_pos (half_pos A.small.2.1)), min_le_right _ _⟩,
    C, hC, ?_⟩
  intro k P hP t ht a i j M S
  let J := 1 + Real.log (2 / t)
  have ht₀ : 0 < t := by dsimp only [t]; positivity [c.gravity, c.quantum, invariantMass_pos_of_future P hP]
  have ht' : t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) := ⟨ht₀, ht.trans (min_le_right _ _)⟩
  have ht₁ : t ≤ 1 := ht'.2.trans (min_le_left _ _)
  by_cases hk : (k : ℝ) + 1 ≤ F * J^2
  · let ℓ := t * J^6
    have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; positivity
    have hbase :
        (∫⁻ b, ‖pairKernel A c true (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * ℓ) ∧
        (∫⁻ b, ‖pairKernel A c true (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * ℓ) := by
      by_cases hall : allScalar i ∧ allScalar j
      · have h := hsc P hP ht' true i j hall.1 hall.2 a
        have hle : ENNReal.ofReal (T * t * J^6) ≤ ENNReal.ofReal (W * ℓ) := by
          rw [mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ)
        exact ⟨h.1.trans hle, h.2.trans hle⟩
      · have h := hns P hP (htree P hP) (ht.trans (min_le_left _ _)) true i j hall a
        have hle := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right T N) hℓ)
        exact ⟨h.1.trans hle, h.2.trans hle⟩
    have hs : ENNReal.ofReal (W * ℓ) ≤ S := by
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1)^2)).2
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hk 2
      calc
        W * ℓ * ((k : ℝ) + 1)^2 ≤ W * ℓ * (F * J^2)^2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hW hℓ)
        _ = W * F^2 * Real.sqrt t * (Real.sqrt t * J^10) := by
          dsimp only [ℓ]
          nth_rw 1 [← Real.sq_sqrt ht₀.le]
          ring
        _ ≤ W * F^2 * Real.sqrt t * L :=
          mul_le_mul_of_nonneg_left (sqrt_mul_one_add_log_two_div_pow_le ⟨ht₀, ht₁⟩ 10)
            (by positivity)
        _ = C * Real.sqrt t := by dsimp only [C]; ring
    exact ⟨((lintegral_mono fun b => norm_pairBand_le d A c k _ _ i j).trans hbase.1).trans hs,
      ((lintegral_mono fun b => norm_pairBand_le d A c k _ _ i j).trans hbase.2).trans hs⟩
  · have hz (a b : Angle) : M (boostedRestPair P a) (boostedRestPair P b) i j = 0 :=
      not_ne_iff.mp fun hn => hk (hindex k P hP a b i j ht' hn)
    simp only [hz, enorm_zero, lintegral_zero, zero_le, and_self]

/-- The Cartesian weighted marginal constants are linear in the lab energy
cut and summable in the band index. Both bounds use the canonical measures. -/
theorem lowerClock_pairBands_weightedMarginals (d : Data) (A : CollisionData)
    {c : Constants} {x : Realized c} (p : Packets x) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioc 0 E, ∀ (k : ℕ) (i j : Spins 2),
      let R := pairSchurCartesianBound c (C * D / ((k : ℝ) + 1)^2)
      ShellWeightedMarginalAt p (block d A c (2*k+1) 2 2) D i j R R := by
  obtain ⟨e, he, C, hC, hrows⟩ := lowerClock_pairBands_fibre_rows d A c
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos c.gravity c.quantum)
  let E := Real.sqrt e / B
  refine ⟨E, div_pos (Real.sqrt_pos.mpr he.1) hB, C * B, mul_nonneg hC hB.le, ?_⟩
  intro D hD k i j
  apply pairWeightedMarginalAt_of_fibreSchur p _ i j
    (div_nonneg (mul_nonneg (mul_nonneg hC hB.le) hD.1.le) (sq_nonneg _))
  · have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    have hangular : Measurable (fun z : Shell 2 × Shell 2 =>
        (d.angular k (pairDistance z.1 z.2 i j) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((d.smooth k 0).continuous.measurable.comp hdist)
    simp only [block_original, originalLaw]
    exact hangular.mul (measurable_pairKernel A c true i j)
  · intro P hP hPD a
    let t := c.G * invariantMass P ^ 2 / c.hbar
    have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
    have hE₀ : 0 < P.1 := (norm_nonneg _).trans_lt hP
    have hmP : invariantMass P ≤ P.1 := by
      apply (sq_le_sq₀ hm.le hE₀.le).1
      rw [invariantMass_sq_of_future P hP]
      exact sub_le_self _ (sq_nonneg _)
    have ht : t = (B * invariantMass P)^2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg c.gravity.le c.quantum.le)]
      dsimp only [t]
      ring
    have hED : B * D ≤ Real.sqrt e := by
      rw [mul_comm]
      exact (le_div_iff₀ hB).1 hD.2
    have htm : B * invariantMass P ≤ B * D :=
      mul_le_mul_of_nonneg_left (hmP.trans hPD) hB.le
    have hte : t ≤ e := by
      rw [ht, ← Real.sq_sqrt he.1.le]
      exact pow_le_pow_left₀ (by positivity) (htm.trans hED) 2
    have h := hrows k P hP hte a i j
    have hs : C * Real.sqrt t / ((k : ℝ) + 1)^2 ≤ C * B * D / ((k : ℝ) + 1)^2 := by
      rw [ht, Real.sqrt_sq (by positivity), mul_assoc C B D]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htm hC) (sq_nonneg _)
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal hs), h.2.trans (ENNReal.ofReal_le_ofReal hs)⟩

end QG.Scalar.Scattering
