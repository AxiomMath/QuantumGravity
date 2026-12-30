import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbe
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

/-! Removing the high-momentum tail of a response probe on capped inputs. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private closingList_cutStone_weighted from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The omitted tail has arbitrarily high inverse-power decay, uniformly
over all allowed probe lengths and strengths on the capped incident space. -/
theorem cutProbe_error {c : Constants} (z : Label) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint, ∀ v, ShiftCap c (K*d) v →
      ‖(lateShear c).W completedSectors whiteBasis (probeLeg c z a) v - cutProbe c z d a v‖
        ≤ d^(-N) * ‖v‖ := by
  classical
  obtain ⟨C, hC, D, hD, hWeighted⟩ :=
    closingList_cutStone_weighted (x := base c) (lateShear c) completedSectors whiteBasis
  have hOrder : 0 ≤ N+2 := by linarith
  have ht₁ := response_label_tail (c := c) z 1 hOrder
  have ht₀ := response_label_tail (c := c) z 0 hOrder
  filter_upwards [ht₁, ht₀, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((C+D)*(1+K))] with d hTail₁ hTail₀ hd hdLarge a v hv
  let V := {k : Space3 | ‖k‖ ≤ d^(2/25 : ℝ)}
  let lo := cutProbeLeg c z d a
  let hi := {k : Space3 | d^(2/25 : ℝ) < ‖k‖}.indicator (probeLeg c z a)
  obtain ⟨hHi, hHi₁, hTailNorm₁⟩ := hTail₁ a.L a.hL a.b
  obtain ⟨_, hHi₀, hTailNorm₀⟩ := hTail₀ a.L a.hL a.b
  have hLo : Amplitude lo := cutProbeLeg_valid z d a
  have hSum : lo + hi = probeLeg c z a := by
    funext k
    by_cases hk : ‖k‖ ≤ d^(2/25 : ℝ)
    · simp [lo, hi, cutProbeLeg, hk, not_lt.mpr hk]
    · simp [lo, hi, cutProbeLeg, hk, lt_of_not_ge hk]
  have hZero : pairAmp lo hi = 0 := local_pair_zero (V := V)
    (Eventually.of_forall fun _ hk => indicator_of_notMem hk _)
    (Eventually.of_forall fun k hk => by
      have hNot : k ∉ {p : Space3 | d^(2/25 : ℝ) < ‖p‖} :=
        not_lt.mpr (show ‖k‖ ≤ d^(2/25 : ℝ) from hk)
      exact indicator_of_notMem hNot _)
  have hPhase : ordinaryPhase lo hi = 1 := real_phase (by
    rw [← pair_conj lo hi, hZero, map_zero])
  have hSplit := (lateShear c).W_mul completedSectors whiteBasis (g := hi) hLo hHi v
  rw [hPhase, one_smul, hSum] at hSplit
  have hL := zero_lt_one.trans_le a.hL
  have hStrength : |a.b| * a.L^(3/4 : ℝ) ≤ 1 := calc
    _ ≤ |a.b| * a.L := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le a.hL (by norm_num : (3/4 : ℝ) ≤ 1))
      (abs_nonneg _)
    _ ≤ a.L⁻¹ * a.L := mul_le_mul_of_nonneg_right a.hb hL.le
    _ = 1 := inv_mul_cancel₀ hL.ne'
  have hd_pos := zero_lt_one.trans_le hd
  have hK₀ := zero_le_one.trans hK
  have hDecay := Real.rpow_nonneg hd_pos.le (-(N+2))
  have hCoeff :
      C * normAmp (weightAmp (labelWeight 1) hi) +
        D * normAmp (weightAmp (labelWeight 0) hi) ≤ (C+D)*d^(-(N+2)) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hTailNorm₁.trans (mul_le_of_le_one_right hDecay hStrength)) hC)
      (mul_le_mul_of_nonneg_left (hTailNorm₀.trans (mul_le_of_le_one_right hDecay hStrength)) hD)
  obtain ⟨u, hu, huN⟩ := reached_wait_capped_power (base c).F.energy
    (freeOrbit (base c).F c.quantum).positive (mul_nonneg hK₀ hd_pos.le) zero_le_one hv
  have huPrice : ‖u‖ ≤ (1+K)*d*‖v‖ := by
    rw [Real.rpow_one] at huN
    exact huN.trans (mul_le_mul_of_nonneg_right (by
      rw [add_mul, one_mul]
      exact add_le_add_left hd _) (norm_nonneg v))
  obtain ⟨(y : completedHilbert.E), hy, hyN⟩ := hWeighted (g := hi) hHi hHi₁ hHi₀ hu
  have hMove : ‖(lateShear c).W completedSectors whiteBasis hi v - v‖ ≤ ‖y‖ := by
    have hLine := rareReturn_stone_move
      ((generators_spec (lateShear c) completedSectors whiteBasis (f := hi) hHi).1) hy 0 1
    simp only [one_smul, zero_smul, Shear.W_zero, sub_zero, abs_one, one_mul] at hLine
    exact hLine
  change ‖(lateShear c).W completedSectors whiteBasis (probeLeg c z a) v -
    (lateShear c).W completedSectors whiteBasis lo v‖ ≤ _
  rw [← hSplit, ← map_sub, LinearIsometryEquiv.norm_map]
  have hDecayStep : d^(-(N+2)) * d = d^(-(N+1)) := calc
    _ = d^(-(N+2))*d^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hd_pos]; congr 1; ring
  calc
    _ ≤ ‖y‖ := hMove
    _ ≤ ((C+D)*d^(-(N+2))) * ((1+K)*d*‖v‖) :=
      hyN.trans (mul_le_mul hCoeff huPrice (norm_nonneg u) (mul_nonneg (add_nonneg hC hD) hDecay))
    _ = ((C+D)*(1+K)) * d^(-(N+1)) * ‖v‖ := by
      calc
        _ = ((C+D)*(1+K)) * (d^(-(N+2))*d) * ‖v‖ := by ring
        _ = _ := by rw [hDecayStep]
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad hd hdLarge) (norm_nonneg v)

end QG.Scalar.Dynamics.Radiation
