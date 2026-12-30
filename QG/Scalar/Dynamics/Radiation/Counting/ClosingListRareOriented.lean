import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRare

/-! The oriented two-kick expansion from the scheduled opening and the
actual registered graph comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private normalizedLeading closingRareScale_pos graphBound_add_rare graphBound_smul_rare
  graphBound_radius_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

variable {c : Constants} {x : Realized c}

/-- The canonical single return column, on the very same Fock carrier as
the two-particle opening. -/
def closingList_pulseSingle (S : Sectors x.H) {r : Amp} (hr : Amplitude r) : x.H.E :=
  (exists_rareSingleVector S hr).choose

theorem closingList_pulseSingle_spec (S : Sectors x.H) {r : Amp} (hr : Amplitude r) :
    (S.wave 1 (closingList_pulseSingle S hr) =ᵐ[volume] rareSingleSector r) ∧
    ∀ m, m ≠ 1 → S.wave m (closingList_pulseSingle S hr) =ᵐ[volume] 0 :=
  (exists_rareSingleVector S hr).choose_spec

/-- One phase and both dated leading columns, before choosing a graph order. -/
def ClosingListPulseOriented (w : Field x) (S : Sectors x.H) (d : History) (r : Amp)
    (L b : ℕ → ℝ) : Prop :=
  ∃ q v u, ClosingListRareColumns S d r v u ∧ (∀ n, ‖q n‖ = 1) ∧
    ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound p (closingRareDifference w d L b q n - normalizedLeading L b v u n) δ

/-- The restored half-order exit bound at the true derivative implies the
oriented expansion. The vanishing relative error is measured against |b|+s. -/
theorem closingList_rareOriented_of_halfOrder (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (d : History) (hd : closing c d) (D : RareGapCut)
    {r : Amp} (hr : Amplitude r) {L b : ℕ → ℝ} (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hOpening : ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n) - rareReturn_filteredPairColumn S d hd D (L n))
        (E n / L n))
    (hExit : ∃ (C : ℝ) (F ε : ℕ → ℝ), subpower atTop L F 0 ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ q : ℂ, ‖q‖ = 1 ∧
        x.F.energy.graphBound (1/2)
          (q • closingSpectralRun w d (L n) (b n) x.F.o - x.F.o -
            ((countScale L b n : ℂ) • closingList_pulseSingle S hr +
              (b n : ℂ) • rareReturn_exitDerivative w d (L n)))
          (C * countScale L b n ^ 2 + |F n| * (|b n| / L n + b n^2 + |b n| * countScale L b n) +
            |ε n| * (|b n| + |countScale L b n|))) :
    ClosingListPulseOriented w S d r L b := by
  classical
  obtain ⟨E, hE, hOpen⟩ := hOpening
  obtain ⟨C, F, ε, hFprice, hε, hExit⟩ := hExit
  let v := closingList_pulseSingle S hr
  obtain ⟨hv, hv₀⟩ := closingList_pulseSingle_spec S hr
  obtain ⟨u, hu, hu₀⟩ := exists_rarePairVector S c d hd
  let U n := rareReturn_filteredPairColumn S d hd D (L n)
  let A n := closingSpectralRun w d (L n) (b n) x.F.o
  let J n := rareReturn_exitDerivative w d (L n)
  let s := countScale L b
  let price n := C * s n ^ 2 + |F n| * (|b n| / L n + b n^2 + |b n| * s n) + |ε n| * (|b n| + |s n|)
  let Good (n : ℕ) (q : ℂ) := ‖q‖ = 1 ∧ x.F.energy.graphBound (1/2)
    (q • A n - x.F.o - ((s n : ℂ) • v + (b n : ℂ) • J n)) (price n)
  let q (n : ℕ) := if h : ∃ q, Good n q then h.choose else 1
  have hUnit (n : ℕ) : ‖q n‖ = 1 := by
    by_cases h : ∃ q, Good n q
    · simpa only [q, dite_eq_left h] using h.choose_spec.1
    · simp only [q, dite_eq_right h, norm_one]
  have hPhase : ∀ᶠ n in atTop, Good n (q n) := by
    filter_upwards [hExit] with n hn
    have h : ∃ q, Good n q := hn
    simpa only [q, dite_eq_left h] using h.choose_spec
  refine ⟨q, v, u, ⟨hv, hv₀, hu, hu₀⟩, hUnit, ?_⟩
  intro p hp δ hδ
  have hOrder : 2*p ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨hAm, hGm, hAb, hGb, hAl, hGl⟩ := rareScalarFilters_spec x D L hsmall.1
  obtain ⟨Z, hZ, hZlim⟩ := filteredRarePair_energy_graph_tendsto S c d hd hOrder
    (fun n => rareShearFilter x.θ.boundary.cut.cut (L n))
    (fun n => rareGapFilter x.θ.boundary.cut.cut D (L n)) hAm hGm hAb hGb hAl hGl U u
    (fun n => (rareReturn_filteredPairColumn_spec S d hd D (L n)).1)
    (fun n => (rareReturn_filteredPairColumn_spec S d hd D (L n)).2) hu hu₀
  have hPos := (freeOrbit x.F c.quantum).positive
  have hEnvelope := subpower_zero_add hsmall.1 hFprice hE
  have hRate := rare_error_rate_with_errors hsmall hs hEnvelope
    (by simpa only [norm_zero, abs_zero, add_zero] using hZlim.norm.add hε.abs)
    (by simpa only [abs_zero] using hε.abs) C δ hδ
  filter_upwards [hOpen, hPhase, hRate, closingRareScale_pos hsmall,
    hsmall.1.eventually_gt_atTop (0 : ℝ)] with n hn hqn hRate hρ hLn
  obtain ⟨y, hy, hyN⟩ := hqn.2
  obtain ⟨z, hz, hzN⟩ := hn
  obtain ⟨y', hy', hy'N⟩ := powerMono hPos hp.2.le hy
  obtain ⟨z', hz', hz'N⟩ := powerMono hPos hp.2.le hz
  have hZp : Graph (x.F.energy.power p) (U n - u) (Z n) := by
    rw [hF, show p = (2*p)/2 by ring]
    exact hZ n
  have hOpenB : x.F.energy.graphBound p (J n-U n) (|E n| / L n) :=
    ⟨z', hz', hz'N.trans (hzN.trans (div_le_div_of_nonneg_right (le_abs_self _) hLn.le))⟩
  have hPairB := graphBound_smul_rare (x := x) (b n : ℂ)
    (graphBound_add_rare hOpenB (show x.F.energy.graphBound p (U n - u) ‖Z n‖ from ⟨Z n, hZp, le_rfl⟩))
  rw [show J n-U n+(U n-u) = J n-u by abel] at hPairB
  have hBoth := graphBound_add_rare
    (show x.F.energy.graphBound p _ (price n) from ⟨y', hy', hy'N.trans hyN⟩) hPairB
  have hAdd : q n • A n-x.F.o-((s n : ℂ) • v+(b n : ℂ) • J n) + (b n : ℂ) • (J n-u) =
      q n • A n-x.F.o-((s n : ℂ) • v+(b n : ℂ) • u) := by
    rw [smul_sub]
    abel
  rw [hAdd, Complex.norm_real, Real.norm_eq_abs] at hBoth
  have hBase : |b n| / L n ≤ |b n| / L n + b n^2 + |b n| * s n := by
    dsimp [s, countScale]
    linarith only [sq_nonneg (b n), mul_nonneg (abs_nonneg (b n))
      (mul_nonneg hLn.le (sq_nonneg (b n)))]
  have hRadius : price n + |b n| * (|E n| / L n + ‖Z n‖) ≤ δ * closingRareScale L b n := by
    refine le_trans ?_ hRate
    let base := |b n| / L n + b n^2 + |b n| * s n
    calc
      _ = (C * s n ^ 2 + |F n| * base) + |E n| * (|b n| / L n) +
          ‖Z n‖ * |b n| + |ε n| * (|b n| + |s n|) := by dsimp only [price, base]; ring
      _ ≤ (C * s n ^ 2 + |F n| * base) + |E n| * base +
          ‖Z n‖ * |b n| + |ε n| * (|b n| + |s n|) := by
        exact add_le_add (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBase (abs_nonneg (E n)))) le_rfl) le_rfl
      _ = _ := by dsimp only [s, base]; ring
  have hNorm := graphBound_smul_rare (x := x) ((closingRareScale L b n : ℂ)⁻¹)
    (graphBound_radius_rare hBoth hRadius)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    inv_mul_eq_div, mul_div_cancel_right₀ _ hρ.ne', smul_sub] at hNorm
  exact hNorm

end QG.Scalar.Dynamics.Radiation
