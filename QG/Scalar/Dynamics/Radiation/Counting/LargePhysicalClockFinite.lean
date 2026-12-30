import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedWeights
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalClock
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointReached

/-! Uniform insertion prices at the fitted endpoint for words of bounded length. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c}

/-- The raw time comparison at every physical suffix reached within order k. -/
def ClockReachedTime (f : Factors x) (S : Sectors x.H) (L b : ℝ)
    (y grad : Amp) (fitted : ℝ) (ψ : x.H.E) (k : ℕ) (H : ℝ) : Prop :=
  let J := fittedFrame f S L b y
  let C : Four := L • (fitted, flux y)
  let A := chargeCoordinateSpectrum x.C.charge
    (T := fun p : Four => (b ^ 2)⁻¹ • (p - C)) (by fun_prop)
  ∀ (m : ℕ) (ys : List Index) {v : x.H.E}, m + ys.length < k →
    fieldGraphs A ψ ys (J v) → ClockRawTimeComparison f S L b y grad fitted v m H

/-- For a fixed order, one vertical constant suffices on both clock ranges.
The insertion error on each reached suffix uses its raw time radius. -/
theorem fittedClock_insertions (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    {e : Canonical.Background x} {d : History} {L b : ℕ → ℝ} {y grad : ℕ → Amp}
    {F : ℝ → Amp → ℝ} {r : Amp} {l : Filter ℕ} (hl : l ≤ atTop)
    (hsmall : SmallSignal L b) (hEnd : FittedEndpoint e d L b y grad F)
    (hr : Canonical.ReturnWave e d r) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in l,
      let E := (S.fock c.hbar).energy
      let J := fittedFrame f S (L n) (b n) (y n)
      let C : Four := L n • (F (L n) (y n), flux (y n))
      let A := chargeCoordinateSpectrum x.C.charge
        (T := fun p : Four => (b n ^ 2)⁻¹ • (p - C)) (by fun_prop)
      let Y i := clockVertical S (tangentChargeLabel c (b n) (y n) (grad n) i)
      ∀ (ψ : x.H.E) (H K' ε : ℝ), 0 ≤ H → K ≤ K' →
        (L n * b n ^ 2)⁻¹ + (b n ^ 2)⁻¹ * H ≤ ε →
        ClockReachedTime f S (L n) (b n) (y n) (grad n) (F (L n) (y n)) ψ k H →
        ClockInsertions E J A Y (J.symm ψ) k K' ε := by
  classical
  choose M hM hWeights using fun m => hEnd.weights hr hsmall.2 m
  choose B hB hVertical using fittedClock_vertical_price (c := c) S
  let K := ∑ m ∈ Finset.range k, B m * M m
  have hPriceNonneg (m : ℕ) : 0 ≤ B m * M m := mul_nonneg (hB m).le (hM m)
  refine ⟨K, Finset.sum_nonneg (fun m _ => hPriceNonneg m),
    Filter.Eventually.filter_mono hl ?_⟩
  have hAll := (Finset.range k).eventually_all.mpr (fun m _ => hWeights m)
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
  filter_upwards [hAll, hWeights 0, hsmall.1.eventually_gt_atTop (0 : ℝ), hb]
    with n hAll hOne hL hb
  intro E J C A Y ψ H K' ε hH hK' hε hReached
  have hLabel₁ i := (hOne.2.2.2 i).1
  constructor
  · intro m hm i v z hz
    have hm' := Finset.mem_range.mpr hm
    obtain ⟨_, hGrad, hGradN, hLabelM⟩ := hAll m hm'
    obtain ⟨q, w, hq, hw, hwN⟩ :=
      hVertical m (b n) (y n) (grad n) hGrad hGradN hLabel₁ hLabelM i hz
    have hTerm : B m * M m ≤ K :=
      Finset.single_le_sum (fun j _ => hPriceNonneg j) hm'
    exact ⟨q, w, hq, hw,
      hwN.trans (mul_le_mul_of_nonneg_right (hTerm.trans hK') (norm_nonneg z))⟩
  · intro m i ys hLen v z hGraph hz
    have hm : m < k := by omega
    obtain ⟨hg, hGrad, _, hLabelM⟩ := hAll m (Finset.mem_range.mpr hm)
    change fieldGraphs A (J (J.symm ψ)) ys (J v) at hGraph
    rw [J.apply_symm_apply] at hGraph
    have hRaw := hReached m ys hLen hGraph
    obtain ⟨a, q, ha, hq, w, hw, hwN⟩ :=
      fittedClock_pointwise_step f S hF m hL hb (y n) (grad n) (F (L n) (y n))
        (hEnd.1.1 n) hg hGrad hLabel₁ (fun j => (hLabelM j).1) hH hz hRaw i
    refine ⟨a, q, ha, hq, w, hw, hwN.trans ?_⟩
    have hCount : 0 ≤ (L n * b n ^ 2)⁻¹ := by positivity
    have hRawPrice : 0 ≤ (b n ^ 2)⁻¹ * H := by positivity
    calc
      _ ≤ ((L n * b n ^ 2)⁻¹ + (b n ^ 2)⁻¹ * H) * (1 + ‖z‖) := by
        nlinarith only [hCount, mul_nonneg hRawPrice (norm_nonneg z)]
      _ ≤ ε * (1 + ‖z‖) := mul_le_mul_of_nonneg_right hε (by positivity)

end QG.Scalar.Dynamics.Radiation
