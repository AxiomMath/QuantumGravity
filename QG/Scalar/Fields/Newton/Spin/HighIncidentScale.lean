import QG.Scalar.Fields.Newton.Evolution.HighIncidentCut

/-! A single incident cutoff for all fixed cap exponents and graph orders. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants}

local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy

/-- One joint-core approximation retains the broad input prices, eventually
fits under every fixed enlargement of the incident radius, and has rapid
error at every fixed free graph order. -/
theorem high_incident_scale {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∃ w : ℕ → movingEnergyCore J,
      BroadInputs (base c) L R D (fun n => (w n).val) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, (E).P (Iic ((L n)^ε*R n)) (w n).val = (w n).val) ∧
      ∀ k m : ℕ, ∀ᶠ n in atTop,
        (E).graphBound m (v n - (w n).val) (((L n)^k)⁻¹*D n) := by
  classical
  let α (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  have hα (j : ℕ) : 0 < α j := by dsimp [α]; positivity
  choose u huBroad huCap huErr using fun j => high_incident_cut hL h (hα j)
  let Ready (n j : ℕ) :=
    (1 ≤ R n ∧ R n ≤ (L n)^(41/100:ℝ) ∧ ‖(u j n).val‖ ≤ D n) ∧
    (E).P (Iic ((L n)^(α j)*R n)) (u j n).val = (u j n).val ∧
    (∀ m : Fin (j+1), (E).graphBound (m.val:ℕ) (u j n).val (2*D n*(R n)^m.val)) ∧
    (∀ k m : Fin (j+1), (E).graphBound (m.val:ℕ) (v n - (u j n).val) (((L n)^k.val)⁻¹*D n))
  have hReady (j : ℕ) : ∀ᶠ n in atTop, Ready n j := by
    have hGraph : ∀ᶠ n in atTop, ∀ m : Fin (j+1),
        (E).graphBound (m.val:ℕ) (u j n).val (2*D n*(R n)^m.val) :=
      eventually_all.mpr fun m => (huBroad j).2 m.val
    have hError : ∀ᶠ n in atTop, ∀ k m : Fin (j+1),
        (E).graphBound (m.val:ℕ) (v n - (u j n).val) (((L n)^k.val)⁻¹*D n) :=
      eventually_all.mpr fun k => eventually_all.mpr fun m => huErr j k.val m.val
    filter_upwards [(huBroad j).1, huCap j, hGraph, hError] with n hNorm hCap hG hErr
    exact ⟨hNorm, hCap, hG, hErr⟩
  let j (n : ℕ) := Nat.findGreatest (Ready n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k, hReady k] with n hn hAvail
    exact Nat.le_findGreatest hn hAvail
  have hSelected : ∀ᶠ n in atTop, Ready n (j n) :=
    (hReady 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  refine ⟨fun n => u (j n) n, ⟨hSelected.mono (fun _ hn => hn.1), ?_⟩, ?_, ?_⟩
  · intro m
    filter_upwards [hSelected, hj.eventually_ge_atTop m] with n hn hm
    exact hn.2.2.1 ⟨m, Nat.lt_succ_of_le hm⟩
  · intro ε hε
    have hαLim : Tendsto α atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hSelected, hL.eventually_ge_atTop 1, (hαLim.comp hj).eventually_le_const hε]
      with n hn hL₁ hSmall
    change α (j n) ≤ ε at hSmall
    have hCap := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL₁ hSmall)
      (zero_le_one.trans hn.1.1)
    have hProj := outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr hCap) (u (j n) n).val
    simpa only [hn.2.1] using hProj
  · intro k m
    filter_upwards [hSelected, hj.eventually_ge_atTop (max k m)] with n hn hMax
    exact hn.2.2.2 ⟨k, Nat.lt_succ_of_le ((le_max_left k m).trans hMax)⟩
      ⟨m, Nat.lt_succ_of_le ((le_max_right k m).trans hMax)⟩

end QG.Scalar.Fields
