import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInsideShell
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawGateNorm
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawPrefix
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRestorePrice

/-! Intertwining on the full interior column. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The exterior projection fixes a raw generator applied to an inner
column. The limit uses the actual count row before removal of the
energy clip. -/
theorem broad_inside_row (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t b : Bool) (j : ℕ), (t = true → d/8 ≤ c.mass*r j) →
      ∀ {I}, BroadWindowTest c W Ec l d t I →
      let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
      ∀ {P}, BroadWaveMask (BroadExterior c l d q (21*broadGridLevel c l d/20) I) P →
      let G := broadGate c d 1 2
      ∀ n v, finiteCount (base c) n v → BroadInside c W l d I v →
        P (G v) = v ∧ P (G (Y.A t b n j v)) = Y.A t b n j v := by
  filter_upwards [broad_inside_shell c C,broad_raw_gate_norm c C] with j₀ shell gate
  intro W η Z visible Ec δ a Y hδ ha
  filter_upwards [shell Z Y hδ ha,broad_meeting_late c (eventually_ge_atTop 0)
    ((broad_raw_series Y).and (gate Z Y)),broad_exterior_scales c W Z.window.C₂,
    eventually_ge_atTop (1:ℝ)] with l hShell late scale hl
  intro d hd hd' t b j hj I test q P mask G n v hv inside
  have hl₀ := zero_lt_one.trans_le hl
  have hd₀ := (show 0 < l^(99/100:ℝ)/4 by positivity).trans_le hd
  have hq : 0 < q :=
    pos_of_mul_pos_right ((show 0 < 4*l*(l^2)⁻¹ by positivity).trans_le scale.1) (sq_nonneg _)
  have fix := (broad_wave_ops c mask).2.2.2.1
  have hFix : P v = v := fix v (inside.exterior hl hd₀ hd' rfl hq scale.1)
  have hG := (broad_gate c hd₀ (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ 10)).2.2.2.2.2
  have hInner := inside.energy
  have hWide := broad_band_widen hd₀ (by norm_num : (1/2:ℝ) ≤ 1) hInner
  have hGv : G v = v := (congrArg G hWide.symm).trans ((DFunLike.congr_fun hG v).trans hWide)
  obtain ⟨series,bracket⟩ := (late hd).1
  refine ⟨(congrArg P hGv).trans hFix,?_⟩
  rw [(bracket t b n j v hv).2 hInner,hGv]
  have sum := series t b j n v hv
    (broad_band_widen hd₀ (by norm_num : (1/2 : ℝ) ≤ 3) hInner)
  refine ((P.hasSum sum).congr_fun ?_).unique sum
  intro i
  by_cases hi : newtonRawKeep Z.window.d b j i
  · simp only [ite_eq_left hi]
    let M := if t then Y.mask j i else 1
    let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
    have hS : P (S (M v)) = S (M v) := fix _ (hShell hd hd' t j hj test n v hv inside i hi.2)
    have hM : Commute P M := broad_wave_mask_commute Y mask t j i
    change M (S (M v)) = P (M (S (M v)))
    exact ((DFunLike.congr_fun hM.eq (S (M v))).trans (congrArg M hS)).symm
  · simp only [ite_eq_right hi,map_zero]

end QG.Scalar.Dynamics.Radiation
