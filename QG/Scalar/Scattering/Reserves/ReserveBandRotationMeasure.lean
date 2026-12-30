import QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz

/-! Physical rest rotations preserve the measure used to normalize each band. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private reserveShellCongr from QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
open private reserveJointBandMass from QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem measurable_reserveShellRotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    Measurable (fun q : Shell n => R ∘ q) :=
  Measurable.of_eval fun _ => R.continuous.measurable.comp (measurable_pi_apply _)

private theorem occupationRestMeasure_reserveRotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ x : Four, A.L x = (x.1, R x.2)) (n : ℕ) :
    MeasurePreserving (fun q : Shell (2+n) => R ∘ q) (occupationRestMeasure n) (occupationRestMeasure n) := by
  have hb : A.L (1,0) = (1,0) := by rw [hA]; simp
  have hr := measurable_reserveShellRotate R (2+n)
  refine ⟨hr, Measure.ext fun S hS => ?_⟩
  let F : Shell (2+n) → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_one.indicator hS
  calc
    _ = ∫⁻ q, F q ∂(occupationRestMeasure n).map (fun q : Shell (2+n) => R ∘ q) :=
      (lintegral_indicator_one hS).symm
    _ = ∫⁻ q, F (R ∘ q) ∂occupationRestMeasure n := lintegral_map hF hr
    _ = ∫⁻ q, F q ∂occupationRestMeasure n := by
      have hm : Measurable (fun q : Shell (2+n) => F (R ∘ q)) := hF.comp hr
      rw [lintegral_occupationRestMeasure n hm, lintegral_occupationRestMeasure n hF]
      have h := occupationFibreIntegral_lorentz A n (1,0) hF
      rw [hb] at h
      simpa only [momentumMap, hA, nullVec, Function.comp_def] using h.symm
    _ = _ := lintegral_indicator_one hS

private theorem reserveShellCongr_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {a b : ℕ}
    (h : a = b) (q : Shell a) : R ∘ reserveShellCongr h q = reserveShellCongr h (R ∘ q) := by
  subst b
  rfl

theorem reserveAxialMeasure_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ x : Four, A.L x = (x.1, R x.2)) (m : ℕ) :
    MeasurePreserving (fun q : Shell (m+4) => R ∘ q) (reserveAxialMeasure m) (reserveAxialMeasure m) := by
  let e := reserveShellCongr (by omega : 2+(m+2) = m+4)
  let r (q : Shell (m+4)) := R ∘ q
  let r' (q : Shell (2+(m+2))) := R ∘ q
  have h := occupationRestMeasure_reserveRotate R A hA (m+2)
  have hr : Measurable r := measurable_reserveShellRotate R (m+4)
  refine ⟨hr, ?_⟩
  change ((occupationRestMeasure (m+2)).map e).map r = (occupationRestMeasure (m+2)).map e
  rw [Measure.map_map hr e.measurable, show r ∘ e = e ∘ r' from funext (reserveShellCongr_rotate R _),
    ← Measure.map_map e.measurable h.measurable, h.map_eq]

/-- Rotating the spatial fibre does not change the real band mass in the
physical rest normalization. -/
theorem reserveJointBandMass_rotate (C : Blocks M) (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : Lorentz)
    (hA : ∀ x : Four, A.L x = (x.1, R x.2)) (P : Space3) {D : Set ℝ} (hD : IsOpen D) :
    reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D (R P) =
      reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P := by
  have hr := reserveAxialMeasure_rotate R A hA m
  have hB := (isOpen_reserveAxialBand (c := c) (ϑ := ϑ) (j := j) (m := m) C (R P) hD).measurableSet
  have hpre : (fun q : Shell (m+4) => R ∘ q) ⁻¹' reserveAxialBand (c := c) C ϑ j m (R P) D =
      reserveAxialBand (c := c) C ϑ j m P D := by
    ext q
    exact reserveAxialBand_joint_rotate C R P q D
  simp only [reserveJointBandMass, measureReal_def]
  rw [← hr.measure_preimage hB.nullMeasurableSet, hpre]

end QG.Scalar.Scattering
