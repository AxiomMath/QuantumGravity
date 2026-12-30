import QG.Scalar.Fields.Newton.Spin.NewtonSpinMask
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries
import QG.Scalar.Fields.Newton.Spin.NewtonSpinStone
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandKernel

/-! Enlarge the spin-series annulus for a supported calibration kernel. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open Canonical.CellRegion (bandScale omega)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private spinStone_eq_of_annular_tests from QG.Scalar.Fields.Newton.Spin.NewtonSpinStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Both orientations of the calibration spin row agree on the joint core
when the active annulus is enlarged beyond the support of its kernel. -/
theorem orbit_calibration_mask {c : Constants} {j j' : ℕ} (P : BandKernel c j)
    (hAnn : unitBand j ⊆ trialPhysicalAnnulus c j' 1) :
    let S := completedSectors
    let hV := unitBand_measurable j
    let hV' := trialPhysicalAnnulus_measurable c j' 1
    let U := newtonSpinRow c (width_pos j).le P.measurable P.bound P.radius
    ∀ {t : ℝ} (ht : 0 < t) (v : movingEnergyCore (S.jointEnergy t 1)),
      newtonSpinSeries S c.hbar ht hV U v = newtonSpinSeries S c.hbar ht hV' U v ∧
      newtonSpinSeries S c.hbar ht hV U.adjoint v =
        newtonSpinSeries S c.hbar ht hV' U.adjoint v := by
  intro S hV hV' U t ht v
  have hSupport (a b) {z} (hz : P.K a b z ≠ 0) :
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j' 1) ∧
      (∀ i, z.2 i ∈ trialPhysicalAnnulus c j' 1) :=
    ⟨fun i => hAnn ((P.support a b hz).1 i), fun i => hAnn ((P.support a b hz).2 i)⟩
  have hCoherent {g : Amp} (hg : Amplitude g) (w : movingEnergyCore (S.jointEnergy t 1))
      (hw : w.val = S.expVec g) :
      newtonSpinSeries S c.hbar ht hV U w = newtonSpinSeries S c.hbar ht hV' U w := by
    apply spinStone_eq_of_annular_tests S ht
    intro q _
    have hf := amplitude_valid ht q
    rw [newtonSpinSeries_coherent S c.hbar ht hV U hf hg w hw,
      newtonSpinSeries_coherent S c.hbar ht hV' U hf hg w hw]
    dsimp only [U]
    rw [newton_spin_mask c (width_pos j).le P.measurable P.bound P.radius hV P.support hf hg,
      newton_spin_mask c (width_pos j).le P.measurable P.bound P.radius hV' hSupport hf hg]
  have hAdjoint (w : movingEnergyCore (S.jointEnergy t 1)) :
      newtonSpinSeries S c.hbar ht hV U.adjoint w =
        newtonSpinSeries S c.hbar ht hV' U.adjoint w := by
    apply spinStone_eq_of_annular_tests S ht
    intro q hq
    let e : movingEnergyCore (S.jointEnergy t 1) := ⟨_, newton_spin_bounded_mem S ht q hq⟩
    change ⟪e.val, newtonSpinSeries S c.hbar ht hV U.adjoint w⟫_ℂ =
      ⟪e.val, newtonSpinSeries S c.hbar ht hV' U.adjoint w⟫_ℂ
    rw [← newtonSpinSeries_adjoint S c.hbar ht hV U e w,
      ← newtonSpinSeries_adjoint S c.hbar ht hV' U e w, hCoherent (amplitude_valid ht q) e rfl]
  refine ⟨?_, hAdjoint v⟩
  apply spinStone_eq_of_annular_tests S ht
  intro q hq
  let e : movingEnergyCore (S.jointEnergy t 1) := ⟨_, newton_spin_bounded_mem S ht q hq⟩
  change ⟪e.val, newtonSpinSeries S c.hbar ht hV U v⟫_ℂ =
    ⟪e.val, newtonSpinSeries S c.hbar ht hV' U v⟫_ℂ
  calc
    _ = ⟪newtonSpinSeries S c.hbar ht hV U.adjoint e, v.val⟫_ℂ := by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        (newtonSpinSeries_adjoint S c.hbar ht hV U.adjoint e v).symm
    _ = ⟪newtonSpinSeries S c.hbar ht hV' U.adjoint e, v.val⟫_ℂ := by rw [hAdjoint e]
    _ = _ := by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        newtonSpinSeries_adjoint S c.hbar ht hV' U.adjoint e v

/-- Each calibration band fits in a trial annulus at reference radius one. -/
theorem orbit_calibration_annulus (c : Constants) (j : ℕ) :
    ∃ j', unitBand j ⊆ trialPhysicalAnnulus c j' 1 := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hMin : 0 < c.length * (width j)⁻¹ := mul_pos hLength (inv_pos.mpr (width_pos j))
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLow : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)^4) / 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hNat)).div_const (2 : ℝ)
  have hBand : Tendsto bandScale atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).comp hNat)
  have hHigh : Tendsto (fun n : ℕ => 2 * bandScale n ^ 16) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (16 : ℕ) ≠ 0)).comp hBand).const_mul_atTop (by norm_num)
  obtain ⟨j', hLower, hUpper⟩ :=
    ((hLow.eventually_le_const hMin).and (hHigh.eventually_ge_atTop (c.length * width j))).exists
  refine ⟨j', fun k hk => ?_⟩
  change (width j)⁻¹ ≤ ‖k‖ ∧ ‖k‖ < width j at hk
  change Real.exp (-(j' : ℝ)^4) / 2 ≤ omega c 1 k ∧ omega c 1 k ≤ 2 * bandScale j' ^ 16
  rw [omega, one_mul]
  exact ⟨hLower.trans (mul_le_mul_of_nonneg_left hk.1 hLength.le),
    (mul_le_mul_of_nonneg_left hk.2.le hLength.le).trans hUpper⟩

end QG.Scalar.Dynamics.Einstein
