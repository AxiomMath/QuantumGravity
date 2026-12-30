import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
import QG.Scalar.Scattering.RadialRegistration

/-! Dilation of endomorphisms on the common free-energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private movingCorePower_zero from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false

/-- The fixed Fock dilation and its inverse preserve the common free-energy core. -/
def broadCoreScale (c : Constants) {R : ℝ} (hR : 1 ≤ R) :
    movingEnergyCore (completedSectors.fock c.hbar).energy ≃ₗ[ℂ]
      movingEnergyCore (completedSectors.fock c.hbar).energy := by
  let E := (completedSectors.fock c.hbar).energy
  let U := completedSectors.scaling R
  have hR₀ := zero_lt_one.trans_le hR
  have hForward (v : movingEnergyCore E) : U v.1 ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro p
    obtain ⟨z, hz, _⟩ := sharpReturn_scaling_power c completedSectors hR₀
      (Nat.cast_nonneg p) (movingCorePower_graph E p v)
    exact graphExists.mpr ⟨z, hz⟩
  have hInverse (v : movingEnergyCore E) : U.symm v.1 ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro p
    obtain ⟨z, hz, _⟩ := sharpReturn_inverseScaling_power c completedSectors hR₀
      (Nat.cast_nonneg p) (movingCorePower_graph E p v)
    exact graphExists.mpr ⟨z, hz⟩
  exact
    { toFun := fun v => ⟨U v.1, hForward v⟩
      invFun := fun v => ⟨U.symm v.1, hInverse v⟩
      left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (U.apply_symm_apply v.1)
      map_add' := fun v w => Subtype.ext (U.map_add v.1 w.1)
      map_smul' := fun a v => Subtype.ext (U.map_smul a v.1) }

theorem broadCoreScale_apply (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy) :
    (broadCoreScale c hR v).1 = completedSectors.scaling R v.1 :=
  rfl

theorem broadCoreScale_symm_apply (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy) :
    ((broadCoreScale c hR).symm v).1 = (completedSectors.scaling R).symm v.1 :=
  rfl

/-- Undoing an energy dilation after an insertion pays its fractional
graph loss as a power of the scale. -/
theorem broad_scaled_bound (c : Constants) {R : ℝ} (hR : 1 ≤ R) {α C : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 2) (hC : 0 ≤ C) (m : ℕ)
    (T : Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy))
    (hT : ∀ i ≤ m, ∀ v : movingEnergyCore (completedSectors.fock c.hbar).energy, ∀ {z},
      Graph ((completedSectors.fock c.hbar).energy.power ((i : ℝ)+α)) v.1 z →
      ‖movingCorePower (completedSectors.fock c.hbar).energy i (T v)‖ ≤ C * ‖z‖) :
    movingCoreBound ((broadCoreScale c hR).conj T) m (m+2) (2^(m+1)*C*R^α) := by
  intro v
  let E := (completedSectors.fock c.hbar).energy
  let U := broadCoreScale c hR
  let u := U.symm v
  let w := T u
  let z := movingCorePower E (m+2) v
  have hR₀ := zero_lt_one.trans_le hR
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have hBound (i : ℕ) (hi : i ≤ m) :
      ‖movingCorePower E i w‖ ≤ C * (R^((i : ℝ)+α) * ‖z‖) := by
    have hi' : (i : ℝ)+α ≤ ((m+2 : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr hi) (by simpa only [Nat.cast_ofNat] using hα.2)
    obtain ⟨a, ha, hNorm⟩ := powerMono hE hi' (movingCorePower_graph E (m+2) v)
    obtain ⟨b, hb, hbNorm⟩ := sharpReturn_inverseScaling_power c completedSectors hR₀
      (add_nonneg (Nat.cast_nonneg i) hα.1) ha
    rw [max_eq_right hR] at hbNorm
    have hu : Graph (E.power ((i : ℝ)+α)) u.1 b := by
      rw [broadCoreScale_symm_apply c hR v] at ⊢
      exact hb
    exact (hT i hi u hu).trans (mul_le_mul_of_nonneg_left
      (hbNorm.trans (mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hR₀.le _))) hC)
  have hZero : ‖w.1‖ ≤ C * (R^α * ‖z‖) := by
    simpa only [movingCorePower_zero, Nat.cast_zero, zero_add] using hBound 0 (Nat.zero_le m)
  have hMoment : R⁻¹^(m : ℝ) * ‖movingCorePower E m w‖ ≤ C * (R^α * ‖z‖) := calc
    _ ≤ R⁻¹^(m : ℝ) * (C * (R^((m : ℝ)+α) * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (hBound m le_rfl) (Real.rpow_nonneg (inv_nonneg.mpr hR₀.le) _)
    _ = C * (R^α * ‖z‖) := by
      rw [Real.inv_rpow hR₀.le, Real.rpow_add hR₀]
      calc
        _ = C * (((R ^ (m : ℝ))⁻¹ * R ^ (m : ℝ)) * (R ^ α * ‖z‖)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hR₀ _).ne', one_mul]
  obtain ⟨y, hy, hyNorm⟩ := outgoing_scaling_absorbs_moment (x := base c)
    completedSectors hR₀ m (movingCorePower_graph E m w)
  have hGraph := movingCorePower_graph E m (U w)
  change Graph (E.power m) ((broadCoreScale c hR w).1) _ at hGraph
  rw [broadCoreScale_apply] at hGraph
  change ‖movingCorePower E m (U w)‖ ≤ (2^(m+1)*C*R^α) * ‖z‖
  rw [graphUnique hGraph hy]
  calc
    ‖y‖ ≤ (2 : ℝ)^(m : ℝ) * (‖w.1‖ + R⁻¹^(m : ℝ) * ‖movingCorePower E m w‖) := hyNorm
    _ ≤ (2 : ℝ)^(m : ℝ) * (C * (R^α * ‖z‖) + C * (R^α * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hZero hMoment) (by positivity)
    _ = _ := by rw [Real.rpow_natCast, pow_succ]; ring

end QG.Scalar.Dynamics.Radiation
