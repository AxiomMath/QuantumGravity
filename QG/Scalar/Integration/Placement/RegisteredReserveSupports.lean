import QG.Scalar.Integration.Emission.RegisteredHardLegProjection
import QG.Scalar.Integration.Placement.RegisteredSparePatch

/-! Spectral support tests for the auxiliary reserve generators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH
open Canonical.BodyPlacement (Supported)
open Canonical.BindingRanges (Vacancy)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open RegisteredEmission (legEvent legProjection legProjection_wave)
open Scattering (wave_extensionality)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {v : x.H.E}

private theorem frequency_nonneg (c : Constants) (k : Space3) : 0 ≤ frequency c k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem energy_nonneg {n : ℕ} (k : Shell n) : 0 ≤ Body.energy c k :=
  Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)

private theorem small_count_hard_leg {n : ℕ} (hPos : 0 < n) (hCount : n ≤ 20)
    (k : Shell n) : ∃ i, (1/20 : ℝ) * Body.energy c k ≤ frequency c (k i) := by
  by_contra! hSoft
  have : Nonempty (Fin n) := ⟨⟨0, hPos⟩⟩
  have hSum : Body.energy c k < ∑ _i : Fin n, (1/20 : ℝ) * Body.energy c k := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hSoft i)
  have hUpper : (∑ _i : Fin n, (1/20 : ℝ) * Body.energy c k) ≤ Body.energy c k := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (n : ℝ) * ((1/20 : ℝ) * Body.energy c k) ≤ 20 * ((1/20 : ℝ) * Body.energy c k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCount)
          (mul_nonneg (by norm_num) (energy_nonneg k))
      _ = Body.energy c k := by ring
  exact (not_lt_of_ge hUpper) hSum

/-- Strictly soft legs exclude the hard projection and the scalar
five- and six-particle vacancy waves. -/
theorem soft_support_exclusions
    (soft : Supported x v (fun _ k _ => ∀ i, frequency c (k i) < (1/40) * Body.energy c k)) :
    legProjection x (1/40) v = 0 ∧ NoScalarVacancyWaves x v := by
  constructor
  · apply wave_extensionality x.F
    intro n
    have zeroWave : x.F.wave n 0 =ᵐ[volume] 0 := by
      simpa only [zero_smul, formSectors] using (formSectors x).wave_smul n 0 (0 : x.H.E)
    filter_upwards [legProjection_wave x (1/40) n v, soft n, zeroWave] with
      k hProjection hSoft hZero
    rw [hProjection, hZero]
    split_ifs with hLeg
    · obtain ⟨i, hi⟩ := hLeg
      funext σ
      exact not_ne_iff.mp (fun hNonzero => (hSoft σ hNonzero i).not_ge hi)
    · rfl
  · intro n hn
    filter_upwards [soft n] with k hSoft
    obtain ⟨i, hi⟩ := small_count_hard_leg (by omega : 0 < n) (by omega : n ≤ 20) k
    have hShare : (1/40 : ℝ) * Body.energy c k ≤ frequency c (k i) :=
      (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg k)).trans hi
    exact not_ne_iff.mp (fun hNonzero => (hSoft _ hNonzero i).not_ge hShare)

/-- A vacancy wave is supported on the five- and six-particle sectors,
where one leg necessarily has at least a twentieth of the total energy. -/
theorem vacancy_hardFraction {I : Set ℝ} (P : Vacancy x I) (hv : P.reads v) :
    HardFraction x (1/20) v := by
  intro n
  by_cases hCount : n = 5 ∨ n = 6
  · exact Eventually.of_forall fun k _ _ =>
      small_count_hard_leg (by omega : 0 < n) (by omega : n ≤ 20) k
  · filter_upwards [hv.1 n (by omega) (by omega)] with k hZero σ hNonzero
    exact (hNonzero (congrFun hZero σ)).elim

/-- At total energy at least twenty, a leg with a twentieth of the
energy contributes to every high-mode sum with threshold at most one. -/
theorem hard_share_high_mode_budget {n : ℕ} (k : Shell n) (hEnergy : 20 ≤ Body.energy c k)
    (hHard : ∃ i, (1/20 : ℝ) * Body.energy c k ≤ frequency c (k i))
    {t b : ℝ} (ht : t ≤ 1) (hb : b ≤ 1/20) :
    b * Body.energy c k ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) ∧
      Body.energy c k ≤ (Body.energy c k) ^ (9/8 : ℝ) := by
  obtain ⟨i, hi⟩ := hHard
  have hActive : t ≤ frequency c (k i) := ht.trans (by linarith only [hEnergy, hi])
  let high (j : Fin n) := if t ≤ frequency c (k j) then frequency c (k j) else 0
  have hHigh (j : Fin n) : 0 ≤ high j := by
    dsimp only [high]
    split_ifs
    · exact frequency_nonneg c (k j)
    · exact le_rfl
  constructor
  · change b * Body.energy c k ≤ ∑ j, high j
    calc
      b * Body.energy c k ≤ (1/20 : ℝ) * Body.energy c k :=
        mul_le_mul_of_nonneg_right hb (energy_nonneg k)
      _ ≤ frequency c (k i) := hi
      _ = high i := (ite_eq_left hActive).symm
      _ ≤ ∑ j, high j := Finset.single_le_sum (fun j _ => hHigh j) (Finset.mem_univ i)
  · have hPow := Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Body.energy c k by linarith only [hEnergy]) (show (1 : ℝ) ≤ 9/8 by norm_num)
    simpa only [Real.rpow_one] using hPow

end QG.Scalar.Integration.RegisteredPrincipalVacancies
