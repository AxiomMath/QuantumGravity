import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadExterior
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadExteriorScales
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadEarly
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadSpectator
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawGateNorm
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadWaveOps

/-! The exterior wave cut commutes with deep shells in the gated raw row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The exterior cut leaves only the early shells and the gate commutator
in the bracket against the original raw Newton row. -/
theorem broad_exterior_bracket {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      ∀ᶠ l : ℝ in atTop, ∀ {d q u : ℝ}, l^(99/100 : ℝ)/4 ≤ d → d ≤ 2*l →
        ∀ (I : Finset (Set ℝ)), (∀ V ∈ I, MeasurableSet V) →
          ∃ P : Op completedHilbert, BroadWaveMask (BroadExterior c l d q u I) P ∧
            let G := broadGate c d 1 2
            ∀ (t b : Bool) (n j : ℕ) (v : completedHilbert.E),
              finiteCount (base c) n v →
              let H := Y.A t b n j
              ‖P (G (H v)) - H (P (G v))‖ ≤ l^12*‖v‖ := by
  filter_upwards [broad_shell_spectator c C, broad_raw_gate_norm c C] with j₀ hSpectator hRaw
  intro W η Z visible Ec δ a Y
  obtain ⟨d₀, hRawLate⟩ := eventually_atTop.mp (hRaw Z Y)
  filter_upwards [broad_exterior_scales c W Z.window.C₂, broad_early_bracket Y,
    eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (4*d₀)]
    with l hScales hEarly hl hFloor
  intro d q u hdLo hdHi I hI
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hd : 0 < d :=
    (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl₁) _) (by norm_num)).trans_le hdLo
  have hd₀ : d₀ ≤ d := by linarith only [hdLo, hFloor]
  obtain ⟨P, hMask, hExterior⟩ := broad_exterior c l d q u hl₁ I hI
  obtain ⟨hPNorm, hPCount, hPE, _, _⟩ := broad_wave_ops c hMask
  refine ⟨P, hMask, ?_⟩
  intro G t b n j v hv H
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨hGNorm, _, _, hGCount, hGOuter, _⟩ :=
    broad_gate c hd (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 10)
  have hG3 : E.P (newtonColourBand d 3) (G v) = G v := by
    have hG2 : E.P (newtonColourBand d 2) (G v) = G v := DFunLike.congr_fun hGOuter v
    exact (congrArg (E.P (newtonColourBand d 3)) hG2.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd (by norm_num)) (G v)).trans hG2)
  have hP3 (x : completedHilbert.E) (hx : E.P (newtonColourBand d 3) x = x) :
      E.P (newtonColourBand d 3) (P x) = P x :=
    (DFunLike.congr_fun (hPE (newtonColourBand d 3) measurableSet_Icc).symm.eq x).trans
      (congrArg P hx)
  have hDeep (i : ℕ) (hi : l^4 < r (Z.window.d+i)) :
      let M := if t then Y.mask j i else 1
      let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
      Commute P (M*S*M) := by
    intro M S
    have hPS : Commute P S := by
      apply Commute.symm
      apply hExterior S
      intro B g hAdd hZero V hV
      refine hSpectator Z.scheduled Z.start Y.windows
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd.le) i B g hAdd ?_ V hV
      intro p hp
      exact hZero p ((hScales.2 (one_le_pow₀ (by norm_num)) (Z.window.stage i).1
        (Z.window.stage i).2).1 hi p hp)
    have hPM : Commute P M := broad_wave_mask_commute Y hMask t j i
    exact (hPM.mul_right hPS).mul_right hPM
  have hBracket : ‖P (H (G v)) - H (P (G v))‖ ≤ 2*l^10*‖G v‖ :=
    hEarly hdLo hdHi t b n j P hPNorm (hPCount n) hP3 hDeep
      (G v) (hGCount n v hv) hG3
  have hGate : ‖G (H v) - H (G v)‖ ≤ d*‖v‖ := (hRawLate d hd₀ t b n j v hv).1
  have hGv : ‖G v‖ ≤ ‖v‖ := (G.le_of_opNorm_le hGNorm v).trans_eq (one_mul _)
  have hSplit : P (G (H v)) - H (P (G v)) =
      P (G (H v) - H (G v)) + (P (H (G v)) - H (P (G v))) := by
    rw [map_sub, sub_add_sub_cancel]
  have hBudget : d + 2*l^10 ≤ l^12 := by
    have hPow : l ≤ l^10 := le_self_pow₀ hl₁ (by decide : (10 : ℕ) ≠ 0)
    have hFour : 4 ≤ l^2 :=
      (by norm_num : (4 : ℝ) = 2^2).le.trans (pow_le_pow_left₀ (by norm_num) hl 2)
    calc
      _ ≤ 4*l^10 := by linarith only [hdHi, hPow]
      _ ≤ l^2*l^10 := mul_le_mul_of_nonneg_right hFour (by positivity)
      _ = _ := (pow_add l 2 10).symm
  rw [hSplit]
  calc
    _ ≤ ‖P (G (H v) - H (G v))‖ + ‖P (H (G v)) - H (P (G v))‖ := norm_add_le _ _
    _ ≤ d*‖v‖ + 2*l^10*‖v‖ := add_le_add ((hMask.1 _).trans hGate)
      (hBracket.trans (mul_le_mul_of_nonneg_left hGv (by positivity)))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
