import QG.Scalar.Geometry.Radial.Evolution.RadialSolve
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Apply the radial solve to the amplitude of an actual canonical representative. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

theorem energy_amp_ae (y : Amp) : toEnergy units (toAmp units y) =ᵐ[volume] y := by
  have hk : ∀ᵐ p ∂volume, (p : Space3) ≠ 0 :=
    Measure.ae_ne (volume : Measure Space3) 0
  filter_upwards [hk] with k hk
  have hr : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))).ne'
  change Real.sqrt (units.hbar * ‖k‖) • ((Real.sqrt (units.hbar * ‖k‖))⁻¹ • y k) = y k
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The canonical representative statement applies to the actual returned
amplitude, using descent of stationarity and Fourier fields under a.e. equality. -/
theorem regularSolve_toAmp_of_represents {P : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {D : ScalarModel.BH.Surface g} {y : Amp} {a : Aux}
    (h : QG.Canonical.BH.represents D y a) :
    QG.Canonical.BH.FractionSymbol.regularSolve (toAmp units y) a (conf D) := by
  apply regularSolve_of_represents (D := D)
  let z := toEnergy units (toAmp units y)
  have hz : z =ᵐ[volume] y := energy_amp_ae y
  obtain ⟨hp, hv⟩ := RegularSlices.fields_congr hz
  obtain ⟨hy, hs, ha, hφπ, hc, hstat, he⟩ := h
  have hd : Energy.data z = Energy.data y := data_congr hz
  have hm : spatialMomentum units z a = spatialMomentum units y a := by
    rw [← Energy.momentum_data, ← Energy.momentum_data, hd]
  have hsc : ScalarOnly z := by
    filter_upwards [hz, hy] with k hk hky
    simp [hk, hky]
  have hsm : SmoothEnergy z := by
    intro k
    have hW : xWeight k z =ᵐ[volume] xWeight k y := by
      filter_upwards [hz] with x hx
      simp [xWeight, weightedAmp, hx]
    have hy' : Amplitude (xWeight k y) := hs k
    refine ⟨fun i => (hy'.1 i).ae_eq (hW.symm.mono fun x hx => congrFun hx i), ?_⟩
    filter_upwards [hW, hy'.2] with x hx hsx
    rwa [hx]
  have ham : toAmp units z =ᵐ[volume] toAmp units y := by
    filter_upwards [hz] with x hx
    simp [toAmp, weightedAmp, hx]
  have hav : Amplitude (toAmp units z) := by
    refine ⟨fun i => (ha.1 i).ae_eq (ham.symm.mono fun x hx => congrFun hx i), ?_⟩
    filter_upwards [ham, ha.2] with x hx hsx
    rwa [hx]
  change QG.Canonical.BH.represents D z a
  exact ⟨hsc, hsm, hav, fun x => by simpa only [hp, hv] using hφπ x,
    by simpa only [conformal, hp, hv, hm] using hc,
    stationary_congr hz.symm hstat, he⟩

end QG.Scalar.Geometry
