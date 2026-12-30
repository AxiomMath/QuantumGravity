import QG.Scalar.Fields.Newton.Cubic.NewtonShearMargin
import QG.Scalar.Fields.Newton.Spin.NewtonWickCentre
import QG.Scalar.Fields.Newton.Spin.NewtonWickUniform
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRemainder
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPositive

/-! The physical two-copy scalar on an affine opening, including its configuration shear. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open QG.Scalar.Geometry.Dirichlet (einsteinStationary)
open QG.Scalar.Laboratory (NewtonWickCentre newtonStrongCentre)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private centre_bound_le from QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- For each positive input the Wick scalar is uniform in a neighbourhood
of its forward shear. The comparison energy is that of the original
Einstein chart, including the inverse shear at both rescaled lower edges. -/
theorem newton_sheared_wick {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A b ℓ C₀)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {z : Label} (hc : smallData (QG.Geometry.einsteinChart c).radius z)
    (hpos : 0 < normAmp (energyData c z))
    (hSize : xNorm 6 (energyData c z) ≤ (newton_shear_margin c A.a_pos).choose)
    (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ᶠ L in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → X 2 (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ R →
      xNorm 2 (toEnergy c f - newtonStrongCentre c (energyData c z)) ≤ ρ →
      NewtonWickCentre d P f L ((QG.Geometry.einsteinChart c).energy z) η := by
  have smooth := CarrierLabels.smoothLabels c z
  obtain ⟨hX,hY,hRatio⟩ := (newton_shear_margin c A.a_pos).choose_spec.2 smooth hSize
  obtain ⟨hy,hyPos⟩ := QG.Scalar.Laboratory.newton_shear_positive c (smooth 2) hpos
  have hRadius := (lt_min_iff.mp (opening_radii hSmall).2).2
  have hBall : inBall (einsteinStationary c).radius (energyData c z) :=
    ⟨smooth 2, hX.trans_lt (by linarith only [hRadius, Real.sqrt_nonneg (c.mass*a)])⟩
  apply newton_wick_uniform d P
  intro f hf hlim
  refine newton_wick_centre_of_remainder d P S hFree hP hC hb hℓ hCost hSmall
    hy hyPos hY ?_ f hf hlim η hη
  intro s hs hu
  have rem := QG.Scalar.Laboratory.newton_scaled_remainder A.a_pos hSmall smooth hX
    (hY.le.trans (centre_bound_le c a)) hRatio hs hu
  have hEq : (einsteinStationary c).E (energyData c z) =
      (QG.Geometry.einsteinChart c).energy z := (einsteinStationary c).agrees z hc hBall
  dsimp only at rem
  rw [QG.Scalar.Laboratory.newton_point_eq (dilatedEnergy_X_of_pos (zero_lt_one.trans_le hs) hy).1, hEq] at rem
  exact rem

end QG.Scalar.Fields
