import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasurable
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

/-! Annular locality and simultaneous translation of the assigned cubic form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open private outsideCubic_translate from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasurable
open private amplitude_translate realMate_translate from QG.Scalar.Geometry.Dirichlet.PositionOrbit

set_option autoImplicit false

private theorem cubic_value_congr_on_annuli {j : ℕ} (s : Fin 3 → Index j) (c : Constants)
    (f g : Fin 3 → Amp)
    (h : ∀ i, ∀ᵐ k ∂volume, k ∈ annulus (s i) → f i k = g i k) :
    responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s) (f 0) (f 1) (f 2) =
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s) (g 0) (g 1) (g 2) := by
  unfold responseCalibrationCubicValue
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  have hPlane : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i, planeTriple p i ∈ annulus (s i) →
      f i (planeTriple p i) = g i (planeTriple p i) :=
    ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae (h i)
  filter_upwards [hPlane] with p hp
  by_cases hK : planeTriple p ∈ responseCalibrationAnnulusAssignment (radius ∘ s)
  · have hm : ∀ i, planeTriple p i ∈ annulus (s i) := hK
    have h₀ : f 0 p.1 (a 0) = g 0 p.1 (a 0) := congrFun (hp 0 (hm 0)) (a 0)
    have h₁ : f 1 p.2 (a 1) = g 1 p.2 (a 1) := congrFun (hp 1 (hm 1)) (a 1)
    have h₂ : f 2 (-p.1 - p.2) (a 2) = g 2 (-p.1 - p.2) (a 2) := congrFun (hp 2 (hm 2)) (a 2)
    simp only [spinTriple, h₀, h₁, h₂]
  · simp only [spinTriple, responseCalibrationAnnularCubic, indicator_of_notMem hK, zero_mul]

/-- The assigned cubic depends on each amplitude only on its assigned annulus. -/
theorem orbit_calibration_plane_cut_congr {j : ℕ} (s : Fin 3 → Index j) (c : Constants)
    (y z : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) (hz : ∀ i, Amplitude (z i))
    (h : ∀ i k, k ∈ annulus (s i) → y i k = z i k) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) =
      ((assignedMask s).term c).form (fun i => coordinates 0 (z i)) := by
  rw [assignedMask_term s c y hy, assignedMask_term s c z hz]
  rw [cubic_value_congr_on_annuli s c (fun i => frameRep (shift (y i))) (fun i => frameRep (shift (z i)))]
  intro i
  filter_upwards [shift_rep (hy i), shift_rep (hz i)] with p hyp hzp hp
  have hn : -p ∈ annulus (s i) := by simpa [annulus] using hp
  rw [hyp, hzp]
  funext a
  simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, h i p hp, h i (-p) hn]

private theorem shift_rep_translate (b : Space3) {y : Amp} (hy : Amplitude y) :
    frameRep (shift (DS.translate b y)) =ᵐ[volume] responseCalibrationTranslate (-b) (frameRep (shift y)) := by
  have hRotate : rotateScalar (DS.translate b y) = DS.translate b (rotateScalar y) := by
    funext p a
    by_cases ha : a = sc <;>
      simp [rotateScalar, signAmp, undoScalar, DS.translate, ha, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hShift : shiftAmp (DS.translate b y) = DS.translate b (shiftAmp y) := by
    funext p a
    simp only [shiftAmp, hRotate, realMate_translate, DS.translate, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  filter_upwards [shift_rep (amplitude_translate hy b), shift_rep hy] with p hp hq
  rw [hp, hShift]
  funext a
  simp only [DS.translate, responseCalibrationTranslate, Pi.smul_apply, smul_eq_mul, inner_neg_left,
    real_inner_comm b p, hq]

/-- Translating all three inputs by the same vector preserves the
assigned cubic on the zero total momentum plane. -/
theorem orbit_calibration_plane_cut_translate {j : ℕ} (s : Fin 3 → Index j) (c : Constants)
    (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) (b : Space3) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (DS.translate b (y i))) =
      ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) := by
  rw [assignedMask_term s c _ (fun i => amplitude_translate (hy i) b), assignedMask_term s c y hy]
  rw [cubic_value_congr_on_annuli s c (fun i => frameRep (shift (DS.translate b (y i))))
    (fun i => responseCalibrationTranslate (-b) (frameRep (shift (y i))))
    (fun i => (shift_rep_translate b (hy i)).mono fun _ h _ => h)]
  rw [outsideCubic_translate]

end QG.Scalar.Dynamics.Einstein
