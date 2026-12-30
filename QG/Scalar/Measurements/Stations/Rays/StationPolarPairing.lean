import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal
import QG.Scalar.Measurements.Stations.Rays.StationPolarCurrentRegular
import QG.Scalar.Measurements.Stations.Rays.StationPolarConnectionRegular
import QG.Scalar.Measurements.Stations.Rays.StationPolarCurrentFlux
import QG.Scalar.Measurements.Stations.Rays.StationCapAffine
import QG.Scalar.Measurements.Stations.Rays.StationCapColumn

/-! The physical polar pairing between the canonical cut and affine cap. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem polarCapRegular {b : ℝ} {F : QuotientPoint → Duo}
    (hAxis : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 F (s,0) ∧ F (s,0) = 0)
    (hWave : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → ContDiffAt ℝ 2 F p)
    (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle 1 b) : ContDiffAt ℝ 1 F p := by
  have hTime : p.1 ∈ Icc 0 (b-p.2) := by simpa only [one_mul] using hp.2
  rcases hp.1.1.eq_or_lt with hZero | hPos
  · have hpEq : p = (p.1,0) := Prod.ext rfl hZero.symm
    have hs : p.1 ∈ Icc 0 b := ⟨hTime.1,by linarith only [hZero,hTime.2]⟩
    rw [hpEq]
    exact (hAxis _ hs).1
  · exact (hWave p hTime.1 (le_sub_iff_add_le.mp hTime.2) hPos).of_le (by norm_num)

/-- The physical conformal coefficients identify the canonical Green pairing
with the componentwise affine pairing of the two cap traces. -/
theorem StationProbeChart.polarSkew {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} {X : ℝ → ℝ} {B : ℝ}
    (h : StationProbeChart P b 0 Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hc : StationWaveCone 0 b B X u v) {a : ℝ} (ha : 6 ≤ a)
    {T Y : QuotientPoint → Duo}
    (ht : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0)
    (hy : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0)
    {G W : Fin 2 → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Ioo 0 B, T (b-X s,X s) i = G i s)
    (hw : ∀ i, ∀ s ∈ Ioo 0 B, Y (b-X s,X s) i = W i s) :
    let A := stationPolarConnection P Q a
    let Z := stationPolarPotential P Q a
    (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 T p ∧ stationPolarOperator A Z T p = 0) →
    (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A Z Y p = 0) →
    let dt := fun (f : QuotientPoint → Duo) (z : QuotientPoint) => fderiv ℝ f z (1,0)
    (∫ r in (0:ℝ)..b, T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
      facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r)) =
      ∑ i, stationCapSkew B (G i) (W i) := by
  intro A Z hT hY dt
  have hb := P.radius_pos
  have ha₂ : 2 < a := by linarith
  obtain ⟨C, _, hBound⟩ := h.polarBounds hχ hz
  have hCoords {p : QuotientPoint} (hp : p ∈ seedMasterGraphTriangle 1 b) :
      0 ≤ p.1 ∧ p.1+p.2 ≤ b ∧ 0 ≤ p.2 := by
    have hTime : p.1 ∈ Icc 0 (b-p.2) := by simpa only [one_mul] using hp.2
    exact ⟨hTime.1, le_sub_iff_add_le.mp hTime.2, hp.1.1⟩
  have hTPos (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle 1 b) (hp₂ : 0 < p.2) :
      ContDiffAt ℝ 2 T p ∧ stationPolarOperator A Z T p = 0 :=
    hT p (hCoords hp).1 (hCoords hp).2.1 hp₂
  have hYPos (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle 1 b) (hp₂ : 0 < p.2) :
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A Z Y p = 0 :=
    hY p (hCoords hp).1 (hCoords hp).2.1 hp₂
  have hAxis (s : ℝ) (hs : s ∈ Icc 0 b) :
      ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0 ∧ ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0 :=
    ⟨(ht s hs).1, (ht s hs).2, hy s hs⟩
  have hPositive (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle 1 b) (hp₂ : 0 < p.2) :
      ContDiffAt ℝ 1 A p ∧ ‖A p‖ ≤ C/a ∧ ContDiffAt ℝ 2 T p ∧ ContDiffAt ℝ 2 Y p := by
    obtain ⟨hp₁, hpCap, _⟩ := hCoords hp
    exact ⟨h.polarConnectionRegular hχ hz ha₂ hp₁ hpCap hp₂,
      (hBound a ha p hp₁ hpCap hp₂).1, (hTPos p hp hp₂).1, (hYPos p hp hp₂).1⟩
  obtain ⟨hContinuous, hRadialZero, hCurrentReg⟩ := stationPolarCurrentRegular hAxis hPositive
  have hConservation (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle 1 b) (hp₂ : 0 < p.2) :
      DifferentiableAt ℝ A p ∧ (A p)ᵀ = -A p ∧
        Z p - (Z p)ᵀ = (2 : ℝ) • fderiv ℝ A p (-1,1) ∧
        ContDiffAt ℝ 2 T p ∧ stationPolarOperator A Z T p = 0 ∧
        ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A Z Y p = 0 := by
    obtain ⟨hA, hSkew, hZ⟩ := h.polarSymmetry hχ hz ha₂ (hCoords hp).1 (hCoords hp).2.1 hp₂
    obtain ⟨hTc, hTeq⟩ := hTPos p hp hp₂
    exact ⟨hA, hSkew, hZ, hTc, hTeq, hYPos p hp hp₂⟩
  exact (stationPolarCurrentFlux hb hConservation hContinuous hRadialZero hCurrentReg).trans
    (stationCapSkew_column hc hb
      (polarCapRegular ht (fun p h₁ h₂ h₃ => (hT p h₁ h₂ h₃).1))
      (polarCapRegular hy (fun p h₁ h₂ h₃ => (hY p h₁ h₂ h₃).1))
      hg hw)

/-- Vanishing of the test at the rim removes the endpoint in the affine form. -/
theorem StationProbeChart.polarPairing {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} {X : ℝ → ℝ} {B : ℝ}
    (h : StationProbeChart P b 0 Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hc : StationWaveCone 0 b B X u v) {a : ℝ} (ha : 6 ≤ a)
    {T Y : QuotientPoint → Duo}
    (ht : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0)
    (hy : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0)
    (hr : T (0,b) = 0)
    {G W : Fin 2 → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Ioo 0 B, T (b-X s,X s) i = G i s)
    (hw : ∀ i, ∀ s ∈ Ioo 0 B, Y (b-X s,X s) i = W i s) :
    let A := stationPolarConnection P Q a
    let Z := stationPolarPotential P Q a
    (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 T p ∧ stationPolarOperator A Z T p = 0) →
    (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A Z Y p = 0) →
    let dt := fun (f : QuotientPoint → Duo) (z : QuotientPoint) => fderiv ℝ f z (1,0)
    (∫ r in (0:ℝ)..b, T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
      facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r)) =
      -2 * ∑ i, ∫ s in (0:ℝ)..B, G i s * deriv (W i) s := by
  intro A Z hT hY dt
  exact (h.polarSkew hχ hz hc ha ht hy hg hw hT hY).trans
    (stationCapSkew_column_end hc
      (polarCapRegular ht (fun p h₁ h₂ h₃ => (hT p h₁ h₂ h₃).1))
      (polarCapRegular hy (fun p h₁ h₂ h₃ => (hY p h₁ h₂ h₃).1))
      (ht b ⟨P.radius_pos.le,le_rfl⟩).2 hr hg hw)

end QG.Scalar.Measurements.Stations
