import QG.Scalar.Fields.Returns.Closing.RareReturnMatchedClosingExit
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSchedule
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-! The selected square-block boundary and its width majorant. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapLogPrefix_covers gapLogPrefix_subpower gapWidth_le_stage
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_const radialSubpower_mul
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-- A common even colour boundary. Its square grows as a fixed power
of the canonical logarithmic prefix. -/
def rareReturn_scheduledClosingBoundary (d : ℕ) (L : ℝ) : ℕ :=
  2*(d+rareReturn_gapLogPrefix L+1)

def rareReturn_scheduledClosingWidth (d : ℕ) (L : ℝ) : ℝ :=
  5+(rareReturn_scheduledClosingBoundary d L : ℝ)^2

theorem rareReturn_scheduledClosing_annularLog_subpower {r : ℝ} (hr : 0 < r) :
    subpower atTop id (rareReturn_annularLog r) 0 := by
  have h := radial_shear_ceiling_subpower (B := 1) (by norm_num) hr
  have he (L : ℝ) : max 1 (rareReturn_annularLog r L) = rareReturn_annularLog r L :=
    max_eq_right (le_max_left _ _)
  simpa only [one_mul, he] using h

/-- Both stabilized input windows and the exact finite gap cutoff hold
on this boundary. The row width is computed on the actual square
prefix, with a quadratic logarithmic majorant. -/
theorem rareReturn_scheduledClosing_boundary (D : RareGapCut) (d : ℕ) (hD : D.first = d)
    (T : ℕ → ℝ) (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop,
      let M := rareReturn_scheduledClosingBoundary d L
      let W := rareReturn_scheduledClosingWidth d L
      1 ≤ L ∧ M % 2 = 0 ∧ d ≤ M^2 ∧
      L/r ≤ cutDyad D.first (M^2-d) ∧
      6/(2 : ℝ)^M < r/(2*L*rareReturn_annularLog r L) ∧
      1 ≤ W ∧
      ∀ (i : Fin 2) n, n ∈ wickVertexDyadic_colourBlockPrefix d i M →
        gapStageWidth D (cutDyad D.first n) ≤ W := by
  have hLog := rareReturn_scheduledClosing_annularLog_subpower hr 1 (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (max (12/r) (1/r)),
    hLog] with L hL hLarge hLogL
  dsimp only
  let M := rareReturn_scheduledClosingBoundary d L
  let W := rareReturn_scheduledClosingWidth d L
  let N := rareReturn_gapLogPrefix L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hH : 1 ≤ rareReturn_annularLog r L := le_max_left _ _
  have hHpos : 0 < rareReturn_annularLog r L := zero_lt_one.trans_le hH
  have hHL : rareReturn_annularLog r L ≤ L := by
    simpa only [id_eq, zero_add, Real.rpow_one, abs_of_pos hHpos] using hLogL
  have hMN : M = 2*(d+N+1) := rfl
  have hM : d+N ≤ M := by omega
  have hMpos : 1 ≤ M := by omega
  have hMpow : M ≤ M^2 := by nlinarith
  have hN : N ≤ M^2-d := by omega
  have hPrefix : L^2 ≤ (2 : ℝ)^N := by
    let D' : RareGapCut := { D with first := 0 }
    simpa only [cutDyad, D', Nat.add_zero] using gapLogPrefix_covers D' hLpos
  have hFull : L^2 ≤ cutDyad D.first (M^2-d) :=
    hPrefix.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hRatio : L/r ≤ L^2 := by
    rw [div_le_iff₀ hr]
    have ht := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hLarge)
    nlinarith only [mul_le_mul_of_nonneg_right ht.le hLpos.le]
  have hTailPow : L^4 ≤ (2 : ℝ)^M := by
    calc
      _ = (L^2)^2 := by ring
      _ ≤ ((2 : ℝ)^N)^2 := pow_le_pow_left₀ (sq_nonneg _) hPrefix 2
      _ = (2 : ℝ)^(N*2) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTail : 6/(2 : ℝ)^M < r/(2*L*rareReturn_annularLog r L) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hLarge' : 12 < L*r := (div_lt_iff₀ hr).mp ((le_max_left _ _).trans_lt hLarge)
    have hLs : L ≤ L^2 := by nlinarith
    have hSq : 12 < L^2*r := hLarge'.trans_le (mul_le_mul_of_nonneg_right hLs hr.le)
    calc
      _ ≤ 12*L^2 := by nlinarith only [mul_le_mul_of_nonneg_left hHL hLpos.le]
      _ < r*L^4 := by nlinarith only [mul_lt_mul_of_pos_right hSq (sq_pos_of_pos hLpos)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTailPow hr.le
  have hEven : M % 2 = 0 := by simp [hMN]
  have hdM : d ≤ M^2 := by omega
  have hW : 1 ≤ W := by
    change 1 ≤ 5+(M : ℝ)^2
    nlinarith only [sq_nonneg (M : ℝ)]
  refine ⟨hL,hEven,hdM,hRatio.trans hFull,hTail,hW,?_⟩
  intro i n hn
  have hn' := (wickVertexDyadic_mem_colourBlockPrefix.mp hn).1
  have hnM : n+d < M^2 := by simpa only [Nat.add_comm] using Nat.sqrt_lt'.mp hn'
  have hDyad : cutDyad D.first n = (2 : ℝ)^(n+d) := by simp only [cutDyad,hD]
  have hStage' := rareReturn_gapStage_le_log D T h₃ hGrow hStage
    (t := cutDyad D.first n) (by rw [hDyad]; exact one_le_pow₀ (by norm_num))
  have hLog₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hDyad, Real.log_pow, mul_div_cancel_right₀ _ hLog₂] at hStage'
  have hCast : ((n+d : ℕ) : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast hnM.le
  have hw := gapWidth_le_stage D (cutDyad D.first n)
  rw [← hDyad] at hStage'
  change gapStageWidth D (cutDyad D.first n) ≤ 5+(M : ℝ)^2
  linarith only [hw,hStage',hCast]

theorem rareReturn_scheduledClosing_width_subpower (d : ℕ) :
    subpower atTop id (fun L => (rareReturn_scheduledClosingBoundary d L : ℝ)^2) 0 ∧
    subpower atTop id (rareReturn_scheduledClosingWidth d) 0 := by
  have hM : subpower atTop id (fun L => (rareReturn_scheduledClosingBoundary d L : ℝ)) 0 := by
    simp only [rareReturn_scheduledClosingBoundary, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    exact radialSubpower_mul (radialSubpower_const 2)
      (freePrice_add (freePrice_add (radialSubpower_const d) gapLogPrefix_subpower)
        (radialSubpower_const 1))
  have hSq : subpower atTop id (fun L => (rareReturn_scheduledClosingBoundary d L : ℝ)^2) 0 := by
    simpa only [pow_two] using radialSubpower_mul hM hM
  exact ⟨hSq,freePrice_add (radialSubpower_const 5) hSq⟩

end QG.Scalar.Fields
