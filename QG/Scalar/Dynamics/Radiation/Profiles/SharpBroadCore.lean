import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Core bounds for scaled, unscaled, and energy-cut Fock vectors. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false

/-- A graph moment priced at a lower scale is uniformly bounded after dilation. -/
theorem broad_core_scale (c : Constants) (m : ℕ) {R X D : ℝ}
    (hR : 1 ≤ R) (hRX : R ≤ X) (v : movingEnergyCore (completedSectors.fock c.hbar).energy)
    (h : ‖v.val‖ ≤ D)
    (hg : (completedSectors.fock c.hbar).energy.graphBound m v.val (2 * D * R^m)) :
    ‖movingCorePower (completedSectors.fock c.hbar).energy m
      (broadCoreScale c (hR.trans hRX) v)‖ ≤ (3 * 2^m) * D := by
  let E := (completedSectors.fock c.hbar).energy
  have hX := zero_lt_one.trans_le (hR.trans hRX)
  have hD := (norm_nonneg _).trans h
  obtain ⟨z, hz, hzNorm⟩ := hg
  obtain ⟨y, hy, hyNorm⟩ :=
    outgoing_scaling_absorbs_moment (x := base c) completedSectors hX m hz
  have hyCore := movingCorePower_graph E m (broadCoreScale c (hR.trans hRX) v)
  rw [broadCoreScale_apply] at hyCore
  rw [graphUnique hyCore hy]
  simp only [Real.rpow_natCast] at hyNorm
  have hMoment : X⁻¹^m * ‖z‖ ≤ 2 * D := calc
    _ ≤ X⁻¹^m * (2 * D * R^m) := mul_le_mul_of_nonneg_left hzNorm (by positivity)
    _ ≤ X⁻¹^m * (2 * D * X^m) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hRX m)
          (by positivity)) (by positivity)
    _ = (2 * D) * ((X^m)⁻¹ * X^m) := by rw [inv_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hX.ne'), mul_one]
  calc
    ‖y‖ ≤ 2^m * (‖v.val‖ + X⁻¹^m * ‖z‖) := hyNorm
    _ ≤ 2^m * (D + 2 * D) := mul_le_mul_of_nonneg_left (add_le_add h hMoment) (by positivity)
    _ = _ := by ring

/-- Undoing the dilation pays the order of the energy graph at the dilation scale. -/
theorem broad_core_unscale (c : Constants) (m : ℕ) {X D : ℝ} (hX : 1 ≤ X)
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy)
    (h : ‖movingCorePower (completedSectors.fock c.hbar).energy m (broadCoreScale c hX v)‖ ≤ D) :
    (completedSectors.fock c.hbar).energy.graphBound m v.val (D * X^m) := by
  let E := (completedSectors.fock c.hbar).energy
  have hX₀ := zero_lt_one.trans_le hX
  obtain ⟨z, hz, hzNorm⟩ := sharpReturn_inverseScaling_power c completedSectors hX₀
    (Nat.cast_nonneg m) (movingCorePower_graph E m (broadCoreScale c hX v))
  rw [broadCoreScale_apply, LinearIsometryEquiv.symm_apply_apply] at hz
  rw [max_eq_right hX, Real.rpow_natCast] at hzNorm
  exact ⟨z, hz, hzNorm.trans (by
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left h (by positivity))⟩

/-- An upper energy cut maps into the common core and contracts each available graph. -/
theorem broad_core_cut (c : Constants) {T : ℝ} (u : completedHilbert.E) :
    ∃ v : movingEnergyCore (completedSectors.fock c.hbar).energy,
      v.val = (completedSectors.fock c.hbar).energy.P (Iic T) u ∧ ‖v.val‖ ≤ ‖u‖ ∧
      ∀ (m : ℕ) {D : ℝ}, (completedSectors.fock c.hbar).energy.graphBound m u D →
        (completedSectors.fock c.hbar).energy.graphBound m v.val D := by
  let E := (completedSectors.fock c.hbar).energy
  let P := E.P (Iic T)
  have hContract (w : completedHilbert.E) : ‖P w‖ ≤ ‖w‖ := by
    change ‖E.P (Iic T) w‖ ≤ ‖w‖
    rw [← boundedInd E measurableSet_Iic, ← one_mul ‖w‖]
    exact (E.bounded _).le_of_opNorm_le (boundedNorm E (indBB measurableSet_Iic)
      zero_le_one fun q => by by_cases hq : q ∈ Iic T <;> simp [ind, hq]) w
  have hCap : E.P (Iic (max 0 T)) (P u) = P u :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_max_right 0 T)).1 u
  have hCore : P u ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power E
      (completedSectors.energyScale c.quantum).nonnegative
      (le_max_left 0 T) (Nat.cast_nonneg m) hCap
    exact graphExists.mpr ⟨z, hz⟩
  refine ⟨⟨P u, hCore⟩, rfl, hContract u, ?_⟩
  intro m D h
  obtain ⟨z, hz, hzNorm⟩ := h
  exact ⟨P z, projectionGraph measurableSet_Iic (powerMeas m) hz, (hContract z).trans hzNorm⟩

end QG.Scalar.Dynamics.Radiation
