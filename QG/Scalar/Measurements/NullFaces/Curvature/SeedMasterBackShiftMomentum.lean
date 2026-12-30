import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShiftAlgebra
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackFluxComponents

/-! The physical temporal momenta cancel the two mixed Einstein coefficients.
The dipole uses the polar row with angular eigenvalue two. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_radius seedMasterReduced_radial_radiusFour
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private seedMasterAnnularPiece_slices_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem timeAngular_polar (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {j : ModeIndex} (hj : j.type ≠ .odd)
    (positive : Bool) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a)
    (he : v.EvenAt P positive j a) (h₀ : j.degree ≠ 0)
    (hFlat : positive = false → j.degree < 2 → (P.realize hχ hz).φ =ᶠ[𝓝 a] 0) :
    let D := P.realize hχ hz
    v.timeAngularVector D j a + v.timeAngularScalar D a = 0 := by
  intro D
  have hr : a.2 ≠ 0 := (D.chart.2.2.2 _ ha).2.1.ne'
  have hk : P.fields.k a ≠ 0 := (D.chart.2.2.2 _ ha).1.ne'
  obtain ⟨hV,hS⟩ := v.timeAngular_algebra P hχ hz j ha hv
  apply mul_left_cancel₀ (show (2:ℝ)*a.2^2 ≠ 0 by positivity)
  rw [mul_add,hV,hS,mul_zero,ite_eq_right hj]
  have hc := he.2
  by_cases hl : positive = false ∧ j.degree < 2
  · rw [ite_eq_left hl] at hc
    obtain ⟨hs,hU,hL,hw⟩ := hc
    obtain ⟨hφr,hφu⟩ := seedMasterAnnularPiece_slices_congr (hFlat hl.1 hl.2)
    rw [hφr,hφu]
    simp [hs,hU,hL,hw,seedMasterReducedQ,radialSliceDeriv,angularSliceDeriv]
  rw [ite_eq_right hl,ite_eq_right h₀] at hc
  obtain ⟨hang,_,hRows,hTime⟩ := hc
  obtain ⟨hs,hψ,hU,hL,hw⟩ := hv
  have hQ := (P.seedMaster_backFluxComponents hχ hz hang ha
    (hs.differentiableAt (by simp)) (hψ.differentiableAt (by simp)) (hU.of_le (by decide))
    (hL.differentiableAt (by simp)) (hw.differentiableAt (by simp)) hTime).2.1
  have hClock := hRows.2.2
  rw [seedMasterReduced_radial_radiusFour (hU.differentiableAt (by simp))] at hClock
  rw [hQ,hRows.1,seedMasterReduced_radial_radius (hψ.differentiableAt (by simp))]
  rw [show (P.realize hχ hz).V = P.fields.V from rfl,
    show (P.realize hχ hz).φ = P.fields.φ from rfl]
  dsimp only [seedMasterReducedQ]
  linear_combination (norm := (field_simp [hr,hk]; ring)) (a.2/2) * hClock

/-- The separated coefficients give zero on both vector components.
At degree zero only the vanishing of the harmonic gradient is used. -/
theorem timeAngular_zero (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (positive : Bool) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a)
    (hRow : if j.type = .odd then v.OddAt (P.realize hχ hz) (angular j) a
      else v.EvenAt P positive j a)
    (hFlat : positive = false → j.degree < 2 → (P.realize hχ hz).φ =ᶠ[𝓝 a] 0) :
    let D := P.realize hχ hz
    ∀ (p : Four) (i : Index),
      v.timeAngularVector D j a * seedMasterSphereVector H j O i p +
        v.timeAngularScalar D a * d4 (seedMasterSphereScalar H j O) i p = 0 := by
  intro D p i
  by_cases hj : j.type = .odd
  · rw [ite_eq_left hj] at hRow
    obtain ⟨hψ,hL,hw,hDefect,hQr,_⟩ := hRow
    have hr : a.2 ≠ 0 := (D.chart.2.2.2 _ ha).2.1.ne'
    have hV : v.timeAngularVector D j a = 0 := by
      apply mul_left_cancel₀ (show (2:ℝ)*a.2^2 ≠ 0 by positivity)
      rw [(v.timeAngular_algebra P hχ hz j ha hv).1,mul_zero,ite_eq_left hj]
      unfold seedMasterOddDefect at hDefect
      rw [hQr] at hDefect
      change 2*a.2^2*v.shift a - angularSliceDeriv (seedMasterOddQ D v.shift) a -
        (angular j-2)*a.2^2*(angularSliceDeriv v.shear a-D.V a/a.2*radialSliceDeriv v.shear a) -
        angular j*a.2^2*v.shift a = 0
      linear_combination -hDefect
    have hS : v.timeAngularScalar D a = 0 := by
      apply mul_left_cancel₀ (show (2:ℝ)*a.2^2 ≠ 0 by positivity)
      rw [(v.timeAngular_algebra P hχ hz j ha hv).2]
      simp [hψ,hL,hw,radialSliceDeriv,angularSliceDeriv]
    simp [hV,hS]
  rw [ite_eq_right hj] at hRow
  rw [← seedMasterSphere_evenVector_eq_d4 H hj O i,← add_mul]
  by_cases h₀ : j.degree = 0
  · simp [seedMasterSphereVector,hj,seedSphere_zero_gradient H j h₀]
  rw [v.timeAngular_polar P hχ hz hj positive ha hv hRow h₀ hFlat,zero_mul]

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
