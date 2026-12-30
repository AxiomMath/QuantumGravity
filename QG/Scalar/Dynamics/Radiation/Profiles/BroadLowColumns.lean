import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadColumns
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph

/-! Energy graphs of the translated low-frequency terms on a growing ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering
open Scattering.RadialRegistration (base)

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ → ℕ} {L R D B : ℕ → ℝ} {y : ℕ → Amp}
    {δ a : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


open private broad_inputs_of_prices from QG.Scalar.Dynamics.Radiation.JointGraphs.BroadColumns

theorem broad_input_radius {l t : ℝ} (hl : 1 ≤ l) (ht : t ≤ l^(41/100:ℝ)) : t ≤ l := by
  exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hl
    (by norm_num : (41/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

theorem BroadInputs.low {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, L n ≤ idealColourCutRadius w (i n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
        BroadLowRow C w (i n) hl hf (T n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    BroadInputs (base c) L R (fun n => L n^8 * D n) (fun n => (T n (v n)).1) := by
  refine broad_inputs_of_prices (c := c) (L := L) (X := R) (D := fun n => L n^8*D n)
    (u := fun n => T n (v n)) ?_
  intro m
  have scaled := BroadInputs.scaled (c := c) (L := L) (R := R) (D := D) (v := v) hL h
    (m+3) (η := 1) one_pos
  filter_upwards [h.1,hi,hy.smooth,hw,hL.eventually (broad_low_graph C w m),scaled]
    with n hR hRow hSmooth extra price hScale
  obtain ⟨hs,hl,hf,hT⟩ := hRow
  have hl₀ := zero_le_one.trans hl
  have hGraph := price hl hR.1 (broad_input_radius hl hR.2.1) (i n) hs hSmooth.1 hf extra hT
  have hSmall := Real.rpow_le_one_of_one_le_of_nonpos (hl.trans hs)
    (by norm_num : (-3/8:ℝ) ≤ 0)
  have hCost := movingCoreBound_mono (mul_le_of_le_one_right (pow_nonneg hl₀ 7) hSmall) hGraph
  have hPrice := hScale hR.1 le_rfl
  rw [Real.rpow_one] at hPrice
  refine ⟨hR.1,hR.2.1,(broad_graph_apply (T := T n) hR.1 hCost (v n)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hPrice (pow_nonneg hl₀ _)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
