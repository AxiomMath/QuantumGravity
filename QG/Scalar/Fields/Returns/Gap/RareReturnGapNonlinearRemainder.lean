import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
import QG.Scalar.Fields.Returns.Closing.RareReturnSecondDerivative

/-! Compare a centered free remainder with the exact signed exit remainder. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private subpower_add_const from QG.Scalar.Fields.Returns.Closing.RareReturnSecondDerivative
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

variable {c : Constants} {x : Realized c}

/-- A compensated comparison of the physical exit with its centered free
remainder only needs bounds in the half-order comoving graph. The free
Taylor price and the compensated installation price have distinct sources.
The report uses the exact nonlinear one-particle amplitude and the actual
exit derivative, and supplies the same phase for all the required powers. -/
theorem rareReturn_gapNonlinear_of_free_remainder
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (e : Canonical.Background x) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) {single : x.H.E}
    (hsingle : S.wave 1 single =ᵐ[volume] rareSingleSector r)
    (hsingle₀ : ∀ m, m ≠ 1 → S.wave m single =ᵐ[volume] 0)
    (freeRem : ℕ → x.H.E)
    (hFree : ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2) (freeRem n) (|E n| * (b n^2 + |b n| * countScale L b n)))
    (hTransfer :
      let d := closingPulse c T z hz
      ∃ (C : ℝ) (I : ℕ → ℝ), subpower atTop L I 0 ∧ ∀ᶠ n in atTop,
        ∃ v₀ q : ℂ, ‖q‖ = 1 ∧
          let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
          let s := countScale L b n
          x.F.energy.graphBound (1/2)
            (q • V - v₀ • x.F.o - ((s : ℂ) • single + (b n : ℂ) • rareReturn_exitDerivative w d (L n)) -
              freeRem n) (C * s^2 + |I n| * (|b n| / L n + |b n| * s))) :
    let d := closingPulse c T z hz
    ∃ (C : ℝ) (E : ℕ → ℝ), subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      ∃ v₀ q : ℂ, ‖q‖ = 1 ∧ ∃ u₁ : x.H.E,
        (S.wave 1 u₁ =ᵐ[volume]
          rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
        (∀ m, m ≠ 1 → S.wave m u₁ =ᵐ[volume] 0) ∧
        let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
        let s := countScale L b n
        ∀ j ∈ Set.Icc (0 : ℝ) 1,
          x.F.energy.graphBound (j/2)
            (q • V - v₀ • x.F.o - (u₁ + (b n : ℂ) • rareReturn_exitDerivative w d (L n)))
            (C * s ^ 2 + E n * (|b n| / L n + b n ^ 2 + |b n| * s)) := by
  let d := closingPulse c T z hz
  obtain ⟨A, K, hK, hA, hA₀, hRate⟩ :=
    rareReturnSingle_of_returnWave S hF e d hr L b hsmall hsingle hsingle₀
  obtain ⟨E, hE, hRem⟩ := hFree
  obtain ⟨C, I, hI, hCompared⟩ := hTransfer
  have hPrice : subpower atTop L (fun n => (|E n| + |I n|) + K) 0 := by
    have h := subpower_add_const hsmall.1 (subpower_zero_add hsmall.1 hE hI) hK
    have hAbs (n : ℕ) : abs (|E n| + |I n|) = |E n| + |I n| :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa only [hAbs] using h
  refine ⟨C, _, hPrice, ?_⟩
  filter_upwards [hA, hRate 1 (by norm_num), hRem, hCompared,
    hsmall.1.eventually (eventually_gt_atTop 0)] with n hAₙ hRₙ hRemₙ hCompₙ hLₙ
  obtain ⟨v₀, q, hq, u, hu, hun⟩ := hCompₙ
  obtain ⟨y, hy, hyn⟩ := hRemₙ
  obtain ⟨a, ha, han⟩ := hRₙ
  let s := countScale L b n
  let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
  have hAgraph : Graph (x.F.energy.power (1/2))
      (q • V - v₀ • x.F.o - (A n + (b n : ℂ) • rareReturn_exitDerivative w d (L n))) (u + y - a) := by
    have hSum := graphMem.mpr ((x.F.energy.power (1/2)).graph.sub_mem
      ((x.F.energy.power (1/2)).graph.add_mem (graphMem.mp hu) (graphMem.mp hy)) (graphMem.mp ha))
    convert hSum using 1
    simp only [Prod.fst_add, V, d]
    abel
  have hS : 0 ≤ s := mul_nonneg hLₙ.le (sq_nonneg _)
  have hAll := norm_sub_le (u + y) a
  rw [abs_of_nonneg hS] at han
  have hNorm : ‖u + y - a‖ ≤ C * s^2 + ((|E n| + |I n|) + K) *
      (|b n| / L n + b n^2 + |b n| * s) := by
    calc
      _ ≤ ‖u‖ + ‖y‖ + ‖a‖ := hAll.trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (C * s^2 + |I n| * (|b n| / L n + |b n| * s)) +
          |E n| * (b n^2 + |b n| * s) + K * |b n| * s := add_le_add (add_le_add hun hyn) han
      _ ≤ _ := by
        nlinarith only [mul_nonneg (abs_nonneg (I n)) (sq_nonneg (b n)),
          mul_nonneg (abs_nonneg (E n)) (div_nonneg (abs_nonneg (b n)) hLₙ.le),
          mul_nonneg hK (div_nonneg (abs_nonneg (b n)) hLₙ.le), mul_nonneg hK (sq_nonneg (b n))]
  refine ⟨v₀, q, hq, A n, hAₙ, hA₀ n, fun j hj => ?_⟩
  obtain ⟨p, hp, hpn⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (show j/2 ≤ 1/2 by linarith [hj.2]) hAgraph
  exact ⟨p, hp, hpn.trans hNorm⟩

end QG.Scalar.Fields
