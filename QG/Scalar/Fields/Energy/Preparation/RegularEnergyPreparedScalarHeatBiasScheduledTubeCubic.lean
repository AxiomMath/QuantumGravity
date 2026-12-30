import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRate
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRank

/-! A fixed degree bound for the literal registered stage price. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeAntiWickCoherent
open QG.Scalar.Integration

private theorem scheduledTube_choose_sum (n : ℕ) (hn : n ≤ 4) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) ≤ 16 := by
  exact_mod_cast ((Nat.sum_range_choose n).trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hn))

private theorem scheduledTube_cutoff_majorant (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [HasContDiffBump E]
    {a B C : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (haB : a⁻¹ ≤ B) (hC : 0 ≤ C)
    (D : ℕ → ℝ) (hD : ∀ n ≤ 4, 0 ≤ D n ∧ D n ≤ C)
    (hKernel : ∀ n ≤ 4, regularHeatCutoffKernelPrice E n ≤ B) {n : ℕ} (hn : n ≤ 4) :
    0 ≤ regularHeatCutoffExtensionPrice E a D n ∧
      regularHeatCutoffExtensionPrice E a D n ≤ 16 * B ^ (5 : ℕ) * C := by
  unfold regularHeatCutoffExtensionPrice
  have hInv := inv_nonneg.mpr ha.le
  have hB₀ := zero_le_one.trans hB
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hInv _) (regularHeatCutoffKernelPrice_nonneg E i)))
      (hD _ ((Nat.sub_le _ _).trans hn)).1), ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B ^ (4 : ℕ) * B) * C := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      have hP := (pow_le_pow_left₀ hInv haB i).trans (pow_le_pow_right₀ hB hi')
      refine mul_le_mul ?_ (hD _ ((Nat.sub_le _ _).trans hn)).2
        (hD _ ((Nat.sub_le _ _).trans hn)).1 (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hP (hKernel _ hi') (regularHeatCutoffKernelPrice_nonneg E i) (by positivity))
        (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (B ^ (4 : ℕ) * B) * C := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := by
      rw [pow_succ B 4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (scheduledTube_choose_sum n hn) (by positivity)) hC

/-- The inverse thickness of the actual closed collar is subpower when
its radius is the inverse eighth power of the bandwidth and its rank
is subpower. This applies to the installed physical mesh coordinates. -/
theorem regularHeatScheduledTube_inverse_eighth_collar_subpower {s : Schedule}
    (S : ∀ j, Stage s j)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) :
    subpower atTop r (fun j =>
      ((1 / s.band j ^ (8 : ℕ)) / (16 * ((S j).modes.d + 1 : ℝ)))⁻¹) 0 := by
  intro ε hε
  let α := ε / 10
  have hα : 0 < α := by dsimp [α]; positivity
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hRank α hα, (s.slow s.band (by simp)).2.1 α hα,
    ((tendsto_rpow_atTop hα).comp hr).eventually_ge_atTop 32] with j hRank hBand hLarge
  have hr₀ : 0 < r j := by unfold r; positivity
  have hb₀ := (s.slow s.band (by simp)).2.2 j
  have hRank₀ : (0 : ℝ) ≤ (S j).modes.d := Nat.cast_nonneg _
  rw [zero_add, abs_of_nonneg hRank₀] at hRank
  rw [zero_add, abs_of_pos hb₀] at hBand
  have hLarge' : (32 : ℝ) ≤ r j ^ α := hLarge
  have hRank' : ((S j).modes.d : ℝ) + 1 ≤ 2 * r j ^ α := by linarith
  rw [zero_add, abs_of_nonneg (by positivity), inv_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ 16 * (2 * r j ^ α) * (r j ^ α) ^ (8 : ℕ) := by gcongr
    _ = 32 * r j ^ α * (r j ^ α) ^ (8 : ℕ) := by ring
    _ ≤ r j ^ α * r j ^ α * (r j ^ α) ^ (8 : ℕ) := by gcongr
    _ = r j ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, ← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
      congr 1
      dsimp [α]
      ring

/-- A stagewise bound on the individual fourth-order inputs gives a
polynomial majorant for the exact registered price. Both cutoff-kernel
profiles are included explicitly along with the ratio derivatives.
The contraction of the installed mesh map removes its operator norm. -/
theorem regularHeatScheduledTube_stagePrice_majorant {s : Schedule} {j : ℕ}
    (S : Stage s j) {a b B C K : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : 1 ≤ B)
    (haB : a⁻¹ ≤ B) (hbB : b⁻¹ ≤ B) (hC : 0 ≤ C) (hCB : C ≤ B)
    (hRank : (S.modes.d : ℝ) + 1 ≤ B) (M D : ℕ → ℝ)
    (hM : ∀ n ≤ 4, 0 ≤ M n ∧ M n ≤ B) (hD : ∀ n ≤ 4, 0 ≤ D n ∧ D n ≤ B)
    (hK₁ : ∀ n ≤ 4, regularHeatCutoffKernelPrice (Coeff S) n ≤ B)
    (hK₂ : ∀ n ≤ 4, regularHeatCutoffKernelPrice (MeshSpace S.modes) n ≤ B)
    (hProbe : (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
      (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
        (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2 ≤ K) :
    0 ≤ regularHeatNativeDerivativePrice S a b M D 4 ∧
      regularHeatScheduled_stagePrice S a b M D C ≤
        (4096 * (8 * Real.exp 1 / 6 + 1 / 2) * 4 ^ (4 : ℕ) * K) * B ^ (18 : ℕ) := by
  let P (m : ℕ) := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M i * D (m - i)
  let Q (m : ℕ) := regularHeatCutoffExtensionPrice (Coeff S) a P m * ‖regularHeatMeshProjection S‖ ^ m
  let G := 8 * Real.exp 1 / 6 + 1 / 2
  have hP (m : ℕ) (hm : m ≤ 4) : 0 ≤ P m ∧ P m ≤ 16 * B ^ (2 : ℕ) := by
    constructor
    · apply Finset.sum_nonneg
      intro i hi
      have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM _ hi').1)
        (hD _ ((Nat.sub_le _ _).trans hm)).1
    · calc
        _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B ^ (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
          calc
            _ = (m.choose i : ℝ) * (M i * D (m - i)) := by ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              rw [pow_two]
              exact mul_le_mul (hM _ hi').2 (hD _ ((Nat.sub_le _ _).trans hm)).2
                (hD _ ((Nat.sub_le _ _).trans hm)).1 (zero_le_one.trans hB)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (scheduledTube_choose_sum m hm) (sq_nonneg _)
  have hQ (m : ℕ) (hm : m ≤ 4) : 0 ≤ Q m ∧ Q m ≤ 256 * B ^ (7 : ℕ) := by
    obtain ⟨h₀, h₁⟩ := scheduledTube_cutoff_majorant (Coeff S) ha hB haB
      (by positivity : 0 ≤ (16 : ℝ) * B ^ (2 : ℕ)) P hP hK₁ hm
    exact ⟨mul_nonneg h₀ (pow_nonneg (norm_nonneg _) _),
      ((mul_le_of_le_one_right h₀ (pow_le_one₀ (norm_nonneg _)
        (regularHeatMeshProjection_norm_le_one S))).trans h₁).trans_eq (by ring)⟩
  obtain ⟨hPrice₀, hPrice⟩ := scheduledTube_cutoff_majorant (MeshSpace S.modes) hb hB hbB
    (by positivity : 0 ≤ (256 : ℝ) * B ^ (7 : ℕ)) Q hQ hK₂ (le_refl 4)
  change 0 ≤ regularHeatNativeDerivativePrice S a b M D 4 at hPrice₀
  have hFourth : regularHeatNativeDerivativePrice S a b M D 4 ≤ 4096 * B ^ (12 : ℕ) :=
    hPrice.trans_eq (by ring)
  have hDim₀ : 0 ≤ (S.modes.d : ℝ) := Nat.cast_nonneg _
  have hHeat₀ : 0 ≤ preparedHeatConstant S.modes := by unfold preparedHeatConstant; positivity
  have hHeat : preparedHeatConstant S.modes ≤ G * B ^ (2 : ℕ) := by
    unfold preparedHeatConstant
    calc
      _ ≤ 8 * Real.exp 1 * B ^ (2 : ℕ) / 6 + B ^ (2 : ℕ) / 2 := by
        gcongr
        linarith
      _ = _ := by dsimp [G]; ring
  let P₀ : ℝ := (S.count : ℝ) ^ 2 * ∑ i : Fin S.count,
    (2 * Real.pi) ^ 3 * (lpNorm (fun k => S.probe i k sc) ⊤ volume) ^ 2 *
      (lpNorm (fun k => S.probe i k sc) 2 volume) ^ 2
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hK : 0 ≤ K := hP₀.trans hProbe
  refine ⟨hPrice₀, ?_⟩
  calc
    regularHeatScheduled_stagePrice S a b M D C =
        regularHeatNativeDerivativePrice S a b M D 4 * preparedHeatConstant S.modes *
          (P₀ * (4 ^ (4 : ℕ) * C ^ (4 : ℕ))) := by
      unfold regularHeatScheduled_stagePrice P₀
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ (4096 * B ^ (12 : ℕ)) * (G * B ^ (2 : ℕ)) * (K * (4 ^ (4 : ℕ) * B ^ (4 : ℕ))) := by
      gcongr
    _ = _ := by dsimp [G]; ring

/-- One subpower allowance for the explicitly listed stage factors gives
the cubic price on every late active physical label. The probe factor
is `K` for a fixed family of probes and the row measure stays Lebesgue. -/
theorem regularHeatScheduledTube_cubic_of_stage_factors {s : Schedule} (S : ∀ j, Stage s j)
    (a b B C : ℕ → ℝ) (M D : ℕ → ℕ → ℝ) (K : ℝ)
    (hSlow : subpower atTop r B 0)
    (hInput : ∀ᶠ j in atTop, 0 < a j ∧ 0 < b j ∧ 1 ≤ B j ∧
      (a j)⁻¹ ≤ B j ∧ (b j)⁻¹ ≤ B j ∧ 0 ≤ C j ∧ C j ≤ B j ∧
      ((S j).modes.d : ℝ) + 1 ≤ B j ∧
      (∀ n ≤ 4, (0 ≤ M j n ∧ M j n ≤ B j) ∧ (0 ≤ D j n ∧ D j n ≤ B j) ∧
        regularHeatCutoffKernelPrice (Coeff (S j)) n ≤ B j ∧
        regularHeatCutoffKernelPrice (MeshSpace (S j).modes) n ≤ B j) ∧
      ((S j).count : ℝ) ^ 2 * ∑ i : Fin (S j).count,
        (2 * Real.pi) ^ 3 * (lpNorm (fun k => (S j).probe i k sc) ⊤ volume) ^ 2 *
          (lpNorm (fun k => (S j).probe i k sc) 2 volume) ^ 2 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ y : Amp,
      Amplitude (toAmp units y) → normAmp (toAmp units y) ≤ C j →
      regularHeatScheduled_registeredPrice (S j) (a j) (b j) (M j) (D j) R y ≤ 64 * R ^ 3 := by
  have hStage := hInput.mono fun j ⟨ha, hb, hB, haB, hbB, hC, hCB, hRank, hBounds, hProbe⟩ =>
    regularHeatScheduledTube_stagePrice_majorant (S j) ha hb hB haB hbB hC hCB hRank (M j) (D j)
      (fun n hn => (hBounds n hn).1) (fun n hn => (hBounds n hn).2.1)
      (fun n hn => (hBounds n hn).2.2.1) (fun n hn => (hBounds n hn).2.2.2) hProbe
  apply regularHeatScheduled_registeredPrice_cubic S a b M D C (hStage.mono fun _ h => h.1)
  let G : ℝ := 4096 * (8 * Real.exp 1 / 6 + 1 / 2) * 4 ^ (4 : ℕ) * K
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hStage, hSlow (1 / 18) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hr).eventually_ge_atTop G] with j hStage hB hG
  have hr₀ : 0 < r j := by unfold r; positivity
  have hG' : G ≤ r j ^ (2 : ℕ) := by simpa only [Function.comp_apply, Real.rpow_ofNat] using hG
  rw [zero_add] at hB
  have hPow : B j ^ (18 : ℕ) ≤ r j := calc
    _ = |B j| ^ (18 : ℕ) := by rw [Even.pow_abs (by decide : Even (18 : ℕ))]
    _ ≤ (r j ^ (1 / 18 : ℝ)) ^ (18 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) hB _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le,
        show (1 / 18 : ℝ) * (18 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact hStage.2.trans (calc
    G * B j ^ (18 : ℕ) ≤ r j ^ (2 : ℕ) * r j :=
      mul_le_mul hG' hPow (by positivity) (sq_nonneg _)
    _ = _ := by ring)

end QG.Scalar.Fields
