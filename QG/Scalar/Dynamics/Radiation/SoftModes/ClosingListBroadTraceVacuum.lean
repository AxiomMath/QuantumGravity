import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetBands
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! A vacuum trace admits a bounded-energy column in the outgoing frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private vacuum_graphBound from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetBands
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem broad_trace_vacuum {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert}
    (hL : Tendsto L atTop atTop) (hx : ∀ n, Amplitude (x n))
    (h : BroadTransfer (base c) completedSectors L 0 (broadFrameLabel c L x) U) :
    ∀ᶠ n in atTop, ∃ w : completedHilbert.E,
      boundedEnergy (base c) ((L n)^(1/2 : ℝ)) w ∧ 3/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 ∧
        ‖U n completedSectors.vac - completedSectors.scaling (L n)
          (completedSectors.displacement (L n • x n) w)‖ ≤ 1/16 := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨k, _, hGraph⟩ := hV.graph 1 le_rfl (1/10) (by norm_num)
  obtain ⟨j, _, hPrice⟩ := hV.price (1/10) (by norm_num)
  have hPriceSmall :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 83/100)).comp hL).eventually_le_const (by norm_num : (0 : ℝ) < 1/32)
  have hTailSmall :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2/5)).comp hL).eventually_le_const (by norm_num : (0 : ℝ) < 1/32)
  have ho : (base c).o = completedSectors.vac :=
    show (base c).o = (base c).F.o from (base c).Q.vacuum
  have hInput (m : ℕ) :
      (base c).F.energy.graphBound m completedSectors.vac (1*(1:ℝ)^m) := by
    rw [← ho, one_pow, mul_one]
    exact vacuum_graphBound (x := base c) m
  filter_upwards [hL.eventually_ge_atTop 1, hGraph, hPrice, hPriceSmall, hTailSmall]
    with n hn hGraph hPrice hPriceSmall hTailSmall
  have hl : 0 < L n := zero_lt_one.trans_le hn
  have hRange : 1 ≤ (L n)^(41/100 : ℝ) := Real.one_le_rpow hn (by norm_num)
  let E : Spectrum completedHilbert := (base c).F.energy
  let d := (L n)^(1/2 : ℝ)
  let v : completedHilbert.E := V n completedSectors.vac
  let w := E.P (Iic d) v
  obtain ⟨z, hz, hzNorm⟩ := hGraph le_rfl hRange completedSectors.vac_norm.le (hInput k)
  rw [Nat.cast_one] at hz
  have hz' : Graph (E.power 1) v z := hz
  have hzNorm' : ‖z‖ ≤ (L n)^(1/10 : ℝ) := by
    simpa only [one_pow, mul_one] using hzNorm
  have hd : 0 < d := Real.rpow_pos_of_pos hl _
  have hCap : boundedEnergy (base c) d w := by
    change (E.P (Iic d) * E.P (Iic d)) v = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSplit : w + E.P (Ioi d) v = v := by
    have hComplement := response_projection_complement (x := base c) (Iic d) measurableSet_Iic v
    rw [compl_Iic] at hComplement
    exact hComplement
  have hTail : ‖v - w‖ ≤ 1/32 := by
    rw [show v - w = E.P (Ioi d) v from sub_eq_iff_eq_add.2 (by rw [add_comm]; exact hSplit.symm)]
    calc
      _ ≤ (1+d)^(-(1 : ℝ)) * ‖z‖ := softFlight_high_tail E zero_le_one hd.le hz'
      _ ≤ d^(-(1 : ℝ)) * (L n)^(1/10 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hd (le_add_of_nonneg_left zero_le_one)
          (neg_nonpos.mpr zero_le_one)) hzNorm' (norm_nonneg _) (Real.rpow_nonneg hd.le _)
      _ = (L n)^(-(2/5) : ℝ) := by
        dsimp only [d]
        rw [← Real.rpow_mul hl.le, ← Real.rpow_add hl]
        congr 1
        norm_num
      _ ≤ 1/32 := hTailSmall
  have hv : ‖v‖ = 1 :=
    ((V n).norm_map completedSectors.vac).trans completedSectors.vac_norm
  have hwLower : 3/4 ≤ ‖w‖ := by
    have hTriangle := norm_add_le (v-w) w
    rw [sub_add_cancel, hv] at hTriangle
    linarith
  have hwUpper : ‖w‖ ≤ 2 :=
    calc
      ‖w‖ ≤ ‖v‖ := by
        change ‖E.P (Iic d) v‖ ≤ ‖v‖
        exact response_projection_contract (x := base c) E measurableSet_Iic v
      _ ≤ 2 := by rw [hv]; norm_num
  let B : Unitary completedHilbert completedHilbert := pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)
  have hEntrance : pulseLabFrame (base c) completedSectors (L n) 0 completedSectors.vac =
      completedSectors.vac := by
    change completedSectors.scaling (L n) (completedSectors.displacement 0 completedSectors.vac) = _
    rw [completedSectors.displacement_zero, completedSectors.scaling_vac hl]
  have hPriceRaw := hPrice le_rfl hRange completedSectors.vac_norm.le (hInput j)
  change ‖B.symm (U n (pulseLabFrame (base c) completedSectors (L n) 0 completedSectors.vac))
      - v‖ ≤ _ at hPriceRaw
  rw [hEntrance] at hPriceRaw
  have hClose : ‖U n completedSectors.vac - B v‖ ≤ 1/32 := by
    rw [← B.apply_symm_apply (U n completedSectors.vac), ← map_sub, LinearIsometryEquiv.norm_map]
    apply le_trans hPriceRaw
    rw [Real.one_rpow, mul_one, mul_one, show (-93/100+1/10 : ℝ) = -(83/100) by norm_num]
    exact hPriceSmall
  have hFrame : B w = completedSectors.scaling (L n)
      (completedSectors.displacement (L n • x n) w) := by
    have hLabel := toAmp_toEnergy c (x n)
    have hAmp := (amplitude_congr hLabel).mpr (hx n)
    have hW := completedSectors.displacement_congr (line_valid hAmp (L n))
      (line_valid (hx n) (L n)) (hLabel.const_smul (L n))
    change completedSectors.scaling (L n)
      (completedSectors.displacement (L n • toAmp c (toEnergy c (x n))) w) = _
    rw [hW]
  refine ⟨w, hCap, hwLower, hwUpper, ?_⟩
  rw [← hFrame]
  calc
    _ ≤ ‖U n completedSectors.vac - B v‖ + ‖B v - B w‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ = ‖U n completedSectors.vac - B v‖ + ‖v - w‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ 1/16 := by linarith

end QG.Scalar.Dynamics.Radiation
