import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMark

/-! The cubic small-energy price of each physical marked lift and its adjoint. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private originalMark_entry_bound from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMark

private theorem fixedTotalMarkedSmall_price (C Z : ℝ≥0∞)
    {D : ℝ} (hD : 0 ≤ D) (b : ℕ) :
    Real.sqrt ((C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b))).toReal * Z.toReal) =
      Real.sqrt (C.toReal * Z.toReal) * (D * (1 + |Real.log D|) ^ b) := by
  have hℓ : 0 ≤ 1 + |Real.log D| := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_right_comm C.toReal,
    Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    show 2 * b = b * 2 by omega, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD,
    Real.sqrt_sq (pow_nonneg hℓ b)]

private theorem fixedTotalMarkedSmall_forward (M : BlockLaw) {C : ℝ≥0∞} {D : ℝ}
    (hD : 0 ≤ D) (b : ℕ) {J : ℝ} (hJ : 0 ≤ J)
    {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP)
    (hEntry : ∀ (i : Spins 2) (j : Spins 3),
      (Real.sqrt ((2+(0+n)).factorial * (2+(1+n)).factorial : ℝ) /
        (n.factorial * Real.sqrt ((2:ℕ).factorial * (3:ℕ).factorial : ℝ))) *
        ‖∫ z, fixedTotalEntry M 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)
            i j z ∂fixedTotalSpectatorMeasure 0 1 n P‖ ≤
          J * (Real.sqrt ((C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b))).toReal *
              (phaseTwo univ).toReal) * P.1 ^ 2 *
              Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖)) :
    let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
      (J * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
    ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
      K * D ^ 3 * (1 + |Real.log D|) ^ b *
        Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖ := by
  intro K
  refine (fixedTotalMarkedLifted_bound_of_entries M P n _ _ _ hEntry).trans ?_
  rw [fixedTotalMarkedSmall_price C (phaseTwo univ) hD b]
  have h₀ : 0 ≤ P.1 := (norm_nonneg _).trans hP.le
  have h₂ := pow_le_pow_left₀ h₀ hPD 2
  calc
    _ ≤ ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
        (J * (Real.sqrt (C.toReal * (phaseTwo univ).toReal) *
          (D * (1 + |Real.log D|) ^ b) * D ^ 2 * Real.sqrt ((n+1 : ℕ) : ℝ) *
          ‖u (0+n)‖ * ‖v (1+n)‖)) := by gcongr
    _ = _ := by unfold K; ring

theorem exists_fixedTotalOriginalMark_small_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ D → ∀ n (u v : FixedTotalOccupationSum P hP),
      let M := originalMarkBlock A c
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * D ^ 3 * (1 + |Real.log D|) ^ (3 : ℕ) * Real.sqrt ((n+1 : ℕ) : ℝ)
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨δ, hδ, C, hC, hrow⟩ := exists_fixedTotalOriginalMark_small_square_row A c hA
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
    (1 * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
  refine ⟨δ, hδ, K, by unfold K; positivity, ?_⟩
  intro D hD P hP hPD n u v M U V price
  have hW : C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (6 : ℕ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hf (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        price * ‖u (0+n)‖ * ‖v (1+n)‖ :=
    fixedTotalMarkedSmall_forward M hD.1.le 3 (J := 1) (by norm_num) hP hPD n u v
      (fun i j => by simpa only [one_mul] using
        (originalMark_entry_bound A c hW (hrow D hD) hP hPD n u v i j).2)
  refine ⟨hf u v, ?_⟩
  rw [fixedTotalLifted_adjoint M (symmetric_originalMarkBlock A c) P 0 1 n V U, Complex.norm_conj]
  exact hf v u

theorem exists_fixedTotalAddedMark_small_bound (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ D → ∀ n (u v : FixedTotalOccupationSum P hP),
      let M := addedMarkBlock A c
      let U := fixedTotalOccupationSumWave u
      let V := fixedTotalOccupationSumWave v
      let price := K * D ^ 3 * (1 + |Real.log D|) ^ b * Real.sqrt ((n+1 : ℕ) : ℝ)
      ‖fixedTotalLifted M P 0 1 n U V‖ ≤ price * ‖u (0+n)‖ * ‖v (1+n)‖ ∧
      ‖fixedTotalLifted M P 1 0 n U V‖ ≤ price * ‖v (0+n)‖ * ‖u (1+n)‖ := by
  obtain ⟨δ, hδ, C, hC, b, hrow⟩ := exists_fixedTotalAddedMark_small_square_row A c hA
  let K := ((Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)) *
    (3 * Real.sqrt (C.toReal * (phaseTwo univ).toReal))
  refine ⟨δ, hδ, K, by unfold K; positivity, b, ?_⟩
  intro D hD P hP hPD n u v M U V price
  have hW : C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hf (u v : FixedTotalOccupationSum P hP) :
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        price * ‖u (0+n)‖ * ‖v (1+n)‖ :=
    fixedTotalMarkedSmall_forward M hD.1.le b (J := 3) (by norm_num) hP hPD n u v
      (fun i j => (fixedTotalAddedMark_entry_bound A c hA hW (hrow D hD) hP hPD n u v i j).2)
  refine ⟨hf u v, ?_⟩
  rw [fixedTotalLifted_adjoint M (symmetric_addedMarkBlock A c) P 0 1 n V U, Complex.norm_conj]
  exact hf v u

end QG.Scalar.Scattering
