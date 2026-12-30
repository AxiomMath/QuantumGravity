import QG.Scalar.Dynamics.Radiation.ThinShells.BroadGridMiddle
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardInput

/-! Two meeting dyads have the same shell mask on the grid-certified column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows legEnergy)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
  {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}

private theorem broad_mask_symbol {m : ℕ} (u : Shell m) {B C s J : ℝ}
    (hB : (newtonColourExclusion c W Ec B).value m u = 1)
    (hC : (newtonColourExclusion c W Ec C).value m u = 1)
    (hSoftB : ∀ p, frequency c (u p) ≤ (Real.sqrt B)⁻¹)
    (hSoftC : ∀ p, frequency c (u p) ≤ (Real.sqrt C)⁻¹) :
    (newtonColourGlobal c W Ec δ a B s J).value m u =
      (newtonColourGlobal c W Ec δ a C s J).value m u := by
  have hCharge (t : ℝ) : (newtonColourCharge c B t).value m u =
      (newtonColourCharge c C t).value m u := by
    simp only [newtonColourCharge, hSoftB, hSoftC, ite_true]
  simp only [newtonColourGlobal, hB, hC, one_mul, hCharge]

private theorem broad_mask_column (Y : NewtonRows Z visible Ec δ a)
    (j k i : ℕ) {P Q : Op completedHilbert}
    (hP : ∀ m v, ∀ᵐ u ∂volume, completedSectors.wave m (P v) u =
      ((newtonColourExclusion c W Ec (r j)).value m u : ℂ) • completedSectors.wave m v u)
    (hQ : ∀ m v, ∀ᵐ u ∂volume, completedSectors.wave m (Q v) u =
      ((newtonColourExclusion c W Ec (r k)).value m u : ℂ) • completedSectors.wave m v u)
    {l : ℝ}
    (hSoftJ : ∀ p : Space3, c.hbar * ‖p‖ ≤ l^(-(53/100):ℝ) →
      frequency c p ≤ (Real.sqrt (r j))⁻¹)
    (hSoftK : ∀ p : Space3, c.hbar * ‖p‖ ≤ l^(-(53/100):ℝ) →
      frequency c p ≤ (Real.sqrt (r k))⁻¹)
    {v : completedHilbert.E} (hPv : P v = v) (hQv : Q v = v)
    (hLeg : ∀ m, ∀ᵐ u ∂volume, completedSectors.wave m v u ≠ 0 →
      ∀ p, c.hbar * ‖u p‖ ≤ l^(-(53/100):ℝ)) :
    Y.mask j i v = Y.mask k i v := by
  apply completedSectors.ext
  intro m
  have hp := hP m v
  have hq := hQ m v
  rw [hPv] at hp
  rw [hQv] at hq
  filter_upwards [Y.profiles j i m v, Y.profiles k i m v, hp, hq, hLeg m]
    with u hj hk hPJ hQK hL
  by_cases hZero : completedSectors.wave m v u = 0
  · rw [hj, hk, hZero, smul_zero, smul_zero]
  · have hExJ : (newtonColourExclusion c W Ec (r j)).value m u = 1 := by
      have hS : (((newtonColourExclusion c W Ec (r j)).value m u : ℂ) - 1) •
          completedSectors.wave m v u = 0 := by
        rw [sub_smul, one_smul, ← hPJ, sub_self]
      exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp hS).resolve_right hZero)
    have hExK : (newtonColourExclusion c W Ec (r k)).value m u = 1 := by
      have hS : (((newtonColourExclusion c W Ec (r k)).value m u : ℂ) - 1) •
          completedSectors.wave m v u = 0 := by
        rw [sub_smul, one_smul, ← hQK, sub_self]
      exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp hS).resolve_right hZero)
    rw [hj, hk, broad_mask_symbol (δ := δ) (a := a) u hExJ hExK
      (fun p => hSoftJ _ (hL hZero p)) (fun p => hSoftK _ (hL hZero p))]

/-- On a grid-certified input and shell output below the common leg cap,
replacing the meeting dyad leaves the twice-masked shell unchanged. -/
theorem broad_mask_agreement (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ {d D : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l → 0 ≤ D →
    ∀ (j k i : ℕ), d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
      d/8 ≤ c.mass*r k → c.mass*r k ≤ 8*d →
      r j^(2/3:ℝ) ≤ r (Z.window.d+i) → r k^(2/3:ℝ) ≤ r (Z.window.d+i) →
      let S := Z.window.datedShell completedSectors (Y.U D) i
      ∀ {n : ℕ} {v : completedHilbert.E}, finiteCount (base c) n v →
        BroadGrid c W Ec l d v → (base c).F.energy.P (newtonColourBand d 3) v = v →
        (∀ m, ∀ᵐ u ∂volume, completedSectors.wave m v u ≠ 0 →
          ∀ p, c.hbar * ‖u p‖ ≤ l^(-(53/100):ℝ)) →
        (∀ m, ∀ᵐ u ∂volume, completedSectors.wave m (S (Y.mask j i v)) u ≠ 0 →
          ∀ p, c.hbar * ‖u p‖ ≤ l^(-(53/100):ℝ)) →
        (Y.mask j i * S * Y.mask j i) v = (Y.mask k i * S * Y.mask k i) v := by
  filter_upwards [broad_meeting_late c (broad_grid_transfer Y hδ ha)
    (eventually_ge_atTop (2 * Z.window.C₁ * 1000)), broad_body_band c] with l hLate hBody
  intro d D hd hUpper hD j k i hjLo hjHi hkLo hkHi hjRadius hkRadius S
    n v hCount hGrid hEnergy hInputLeg hOutputLeg
  obtain ⟨hFloor, hTransfer⟩ := hLate hd
  obtain ⟨hl, t, I, hSlack, hI, hExclude, hTest⟩ := hGrid
  have hSoftJ := (hBody hd hUpper hjLo hjHi).2.1
  have hSoftK := (hBody hd hUpper hkLo hkHi).2.1
  obtain ⟨P, _, hP⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W Ec (r j)) (newtonColourExclusion_isometry c W Ec (r j))
  obtain ⟨Q, _, hQ⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W Ec (r k)) (newtonColourExclusion_isometry c W Ec (r k))
  obtain ⟨hPv, hPOut⟩ := hTransfer j hjLo P hP hl hFloor hSlack I hI hExclude n v hCount hEnergy hTest
  obtain ⟨hQv, hQOut⟩ := hTransfer k hkLo Q hQ hl hFloor hSlack I hI hExclude n v hCount hEnergy hTest
  have hInput := broad_mask_column Y j k i hP hQ hSoftJ hSoftK hPv hQv hInputLeg
  have hPs : P (S (Y.mask j i v)) = S (Y.mask j i v) := hPOut i hjRadius hD
  have hQs : Q (S (Y.mask j i v)) = S (Y.mask j i v) := by
    rw [hInput]
    exact hQOut i hkRadius hD
  have hOutput := broad_mask_column Y j k i hP hQ hSoftJ hSoftK hPs hQs hOutputLeg
  change Y.mask j i (S (Y.mask j i v)) = Y.mask k i (S (Y.mask k i v))
  rw [hOutput, hInput]

end QG.Scalar.Dynamics.Radiation
