import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrier
import QG.Scalar.Integration.Placement.RegisteredOccupiedSandwich

/-! Carrier exclusions on wave-supported columns at the physical fitted base. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (occupiedProjection Anchor Slow)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

/-- Almost-everywhere support on the union of the two propagated shells,
with the hard group tested separately on every spin component. -/
def ShiftShellColumn (c : Constants) (C C₀ d ρ θ : ℝ) (v : completedHilbert.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, (base c).F.wave n v k σ ≠ 0 →
    ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ

private theorem shifted_shell_mask_zero {c : Constants} {C C₀ d ρ θ : ℝ}
    {v : completedHilbert.E} (hv : ShiftShellColumn c C C₀ d ρ θ v)
    {R : ∀ n, Shell n → Prop} [∀ n, DecidablePred (R n)]
    (P : Op completedHilbert)
    (hWave : ∀ n, (base c).F.wave n (P v) =ᵐ[volume]
      fun k => if R n k then (base c).F.wave n v k else 0)
    (hMiss : ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
      ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ → ¬R n k) : P v = 0 := by
  apply wave_extensionality (base c).F
  intro n
  have hZero : (base c).F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [realizedSectors, zero_smul] using
      (realizedSectors (base c)).wave_smul n 0 (0 : (base c).H.E)
  filter_upwards [hWave n, hv n, hZero] with k hP hk hz
  change (base c).F.wave n (P v) k = (base c).F.wave n 0 k
  refine hP.trans (Eq.trans ?_ hz.symm)
  change (if R n k then (base c).F.wave n v k else 0) = (0 : Spins n → ℂ)
  split_ifs with hR
  · funext σ
    by_contra hNZ
    exact hMiss k σ (hk σ hNZ) hR
  · rfl

/-- Exclusion of the carrier on a supported column makes the occupied
projection vanish and gives fixation for both signs of a sandwiched unitary. -/
theorem shifted_shell_occupied_fixes {c : Constants} (W : RadialDelay.Windows) (start : ℝ)
    {C C₀ d ρ θ : ℝ} {v : completedHilbert.E} (hv : ShiftShellColumn c C C₀ d ρ θ v)
    (hMiss : ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
      ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ → ¬CellRegion.carrier c W start k) :
    let P := occupiedProjection c W start
    P v = 0 ∧ ∀ (U : Unitary completedHilbert completedHilbert),
      (∀ u, U u - u = P (U (P u) - P u)) → U v = v ∧ U.symm v = v := by
  let P := occupiedProjection c W start
  have hOcc : P v = 0 := shifted_shell_mask_zero hv P
    (occupiedProjection_wave c W start · v) hMiss
  refine ⟨hOcc, ?_⟩
  intro U hU
  have hFix : U v = v := sub_eq_zero.mp (by
    rw [hU v]
    change P (U (P v) - P v) = 0
    rw [hOcc, map_zero, sub_zero, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

/-- For columns supported on either shell, both fitted projections vanish.
The two signs of any unitary whose displacement is sandwiched by the actual
occupied projection fix the same columns at the same cutoff. -/
theorem shifted_shell_carrier_columns (c : Constants) (W : RadialDelay.Windows) {a : ℝ} {m : ℕ}
    (A : CellRegion.Data (base c) W a m) {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀)
    (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E, ShiftShellColumn c C C₀ d ρ θ v →
      let P := occupiedProjection c W A.carrierStart
      P v = 0 ∧ A.active v = 0 ∧
      ∀ (U : Unitary completedHilbert completedHilbert),
        (∀ u, U u - u = P (U (P u) - P u)) → U v = v ∧ U.symm v = v := by
  filter_upwards [shifted_shell_carrier_exclusions c W A.stage_min A.profiles A.a_pos
    A.carrierStart m hC hC₀ hρ hρθ hθ hθ'] with d hMiss v hv
  obtain ⟨hOcc, hFix⟩ := shifted_shell_occupied_fixes W A.carrierStart hv
    (fun k σ h => (hMiss k σ h).1)
  have hActive : A.active v = 0 := shifted_shell_mask_zero hv A.active
    (A.wave · v) (fun k σ h => (hMiss k σ h).2.2.1)
  exact ⟨hOcc, hActive, hFix⟩

/-- The installed anchor and slow maps fix the shell columns in both directions. -/
theorem shifted_shell_carrier_installed (c : Constants) (W : RadialDelay.Windows) {a : ℝ} {m : ℕ}
    (A : CellRegion.Data (base c) W a m) {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀)
    (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E, ShiftShellColumn c C C₀ d ρ θ v →
      ∀ {B : ℝ} {H K F : ℕ → Op completedHilbert} {U V : Unitary completedHilbert completedHilbert},
        Anchor c W A.carrierStart H U → Slow c W A.carrierStart B K F V →
        (U v = v ∧ U.symm v = v) ∧ (V v = v ∧ V.symm v = v) := by
  filter_upwards [shifted_shell_carrier_columns c W A hC hC₀ hρ hρθ hθ hθ'] with d h
  intro v hv B H K F U V hU hV
  have hFix := (h v hv).2.2
  exact ⟨hFix U hU.sandwich, hFix V hV.sandwich⟩

end QG.Scalar.Dynamics.Radiation
