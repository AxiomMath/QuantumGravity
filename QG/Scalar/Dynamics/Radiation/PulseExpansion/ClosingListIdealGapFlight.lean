import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGap
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapFlightPhase
import QG.Scalar.Scattering.DatedPackets.DatedGapFilter

/-! The filtered signed-time vertex is the eventual finite shell difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private gapFilter_prefix from QG.Scalar.Scattering.DatedPackets.DatedGapFilter
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {L : ℝ}

/-- On a fixed annulus only a finite prefix of the scheduled shells enters
the signed-time vertex, even after the amplitude is freely flown. -/
theorem pulseGapFlight_prefix (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (hL : 0 < L) {f : Amp} (hf : Annular f) (T : ℝ) :
    let K (n : ℕ) (g : Amp) (z : Space3 × Space3) :=
      (rareReturn_gapShell cut D n (L⁻¹ • z) : ℂ) * pulseGapDensity c g z
    let G (z : Space3 × Space3) := (rareGapFilter cut D L z : ℂ) * pulseGapFlight c T f z
    Integrable G ∧ ∀ᶠ N : ℕ in atTop,
      Complex.I * ((∑ n ∈ Finset.range N, ∫ z, K n f z) -
        (∑ n ∈ Finset.range N, ∫ z, K n (freeFlight T f) z)) = ∫ z, G z := by
  intro K G
  obtain ⟨δ, R, hδ, _, hSupp⟩ := hf.2.2
  let r := L⁻¹ * δ
  have hr : 0 < r := mul_pos (inv_pos.mpr hL) hδ
  have hSuppT (k : Space3) (hk : ‖k‖ ∉ Icc δ R) : freeFlight T f k = 0 := by
    funext j
    simp [freeFlight, hSupp k hk]
  have hGrowth := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have hEvent : ∀ᶠ N : ℕ in atTop, r⁻¹ ≤ cutDyad D.first N :=
    (hGrowth.eventually_ge_atTop r⁻¹).mono fun N hN =>
      hN.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hPrefix (N : ℕ) (hN : r⁻¹ ≤ cutDyad D.first N) {g : Amp}
      (hg : ∀ k, ‖k‖ ∉ Icc δ R → g k = 0) (z : Space3 × Space3) :
      (rareGapFilter cut D L z : ℂ) * pulseGapDensity c g z =
        ∑ n ∈ Finset.range N, K n g z := by
    by_cases hz : ‖z.1‖ ∈ Icc δ R
    · have hz' : r ≤ ‖(L⁻¹ • z).1‖ := by
        rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
        exact mul_le_mul_of_nonneg_left hz.1 (inv_pos.mpr hL).le
      have hFilter : rareGapFilter cut D L z = rareGapFilter cut D 1 (L⁻¹ • z) := by
        simp only [rareGapFilter, inv_one, one_smul]
      simp only [hFilter, gapFilter_prefix cut D hr N hN _ hz', Complex.ofReal_sum,
        Finset.sum_mul, K]
    · have hzero : pulseGapDensity c g z = 0 := by
        simp [pulseGapDensity, hg z.1 hz]
      simp [K, hzero]
  have hEq (N : ℕ) (hN : r⁻¹ ≤ cutDyad D.first N) :
      G =ᵐ[volume] fun z => Complex.I * ((∑ n ∈ Finset.range N, K n f z) -
        (∑ n ∈ Finset.range N, K n (freeFlight T f) z)) := by
    filter_upwards [rareSplitGap_pos_ae] with z hz
    change (rareGapFilter cut D L z : ℂ) * pulseGapFlight c T f z = _
    rw [← pulseGapFlight_density c T f z hz.ne', ← hPrefix N hN hSupp z,
      ← hPrefix N hN hSuppT z]
    ring
  have hK {g : Amp} (hg : Amplitude g) (n : ℕ) : Integrable (K n g) :=
    (pulseGapDensity_ordered S c cut D n hL hg).1
  have hSum {g : Amp} (hg : Amplitude g) (N : ℕ) :
      Integrable (fun z => ∑ n ∈ Finset.range N, K n g z) :=
    integrable_finsetSum _ fun n _ => hK hg n
  have hfT : Amplitude (freeFlight T f) := freeFlight_valid T hf.1
  obtain ⟨M, hM⟩ := hEvent.exists
  refine ⟨(((hSum hf.1 M).sub (hSum hfT M)).const_mul Complex.I).congr (hEq M hM).symm, ?_⟩
  filter_upwards [hEvent] with N hN
  rw [← integral_finsetSum _ (fun n _ => hK hf.1 n),
    ← integral_finsetSum _ (fun n _ => hK hfT n),
    ← integral_sub (hSum hf.1 N) (hSum hfT N), ← integral_const_mul]
  exact integral_congr_ae (hEq N hN).symm

end QG.Scalar.Dynamics.Radiation
