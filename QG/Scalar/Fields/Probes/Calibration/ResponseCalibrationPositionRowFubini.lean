import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionMiddleBounds
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionMomenta
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionAnchorFubini
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionOutsideProfiles

/-! Evaluate the exterior Fourier integrations before integrating the anchor. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {m : ℕ} {H : Hilbert} (S : Sectors H)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => responseCalibrationPolarizedPositionKernel c j (dyadicCut 0).rho step
  (patch L) r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω

theorem installedPolarizedKernel_anchor_eq (hL : 0 < L)
    (place : Option ResponseCalibrationSevenSlots) (x y : H.E) (b : Space3) :
    let P := responseCalibrationRowCut S c r D
    let mark := responseCalibrationPositionMark ω place
    let F := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (o+1) m (mark (.inl 0)) (P y)
    let G := responseCalibrationPositionOutsideProfile S c r (radius B.1) (unitBand j)
      (i+1) m (mark (.inl 1)) (P x)
    (∫ p, responseCalibrationRowIntegrand (m := m) S c r D ω
      (installedPolarizedKernel c B L r ε) place x y b p
        ∂responseCalibrationRowMeasure (i+1) (o+1) m) =
    ∫ z : ResponseCalibrationMiddleModes (i+1) (o+1) m, ∑ d : Spins 1,
      installedPositionMiddleKernel c B L r ε (fun t => mark (.inr t)) b z.1.1 z.1.2 *
        conj (F d ((z.1.1,z.2),b)) * G d ((z.1.2,z.2),b)
          ∂responseCalibrationMiddleMeasure (i+1) (o+1) m := by
  intro P mark F G
  let Z := ResponseCalibrationMiddleModes (i+1) (o+1) m
  let ν := responseCalibrationMiddleMeasure (i+1) (o+1) m
  let J := responseCalibrationPositionRowChart (i+1) (o+1) m
  let U (p : ResponseCalibrationRowModes (i+1) (o+1) m) :=
    K mark b p.1.1 p.1.2 *
      conj (raw (S.wave (1+(o+1)+m) (P y)) p.1.1 p.2) *
      raw (S.wave (1+(i+1)+m) (P x)) p.1.2 p.2
  have hU := installedPolarizedMarkedKernel_momenta_raw c B L r ε (m := m) S hL mark (P x) (P y) b
  calc
    _ = ∫ p, U p ∂responseCalibrationRowMeasure (i+1) (o+1) m :=
      integral_congr_ae (responseCalibration_rowIntegrand_markedCut (m := m) S c j (dyadicCut 0).rho step
        (patch L) r (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω place x y b)
    _ = ∫ p, U (J p) ∂ν.prod (responseCalibrationOutsideModeMeasure.prod responseCalibrationOutsideModeMeasure) :=
      ((responseCalibration_positionRowChart_preserving (i+1) (o+1) m).integral_comp' U).symm
    _ = _ := by
      let M (z : Z) := installedPositionMiddleKernel c B L r ε (fun t => mark (.inr t)) b z.1.1 z.1.2
      let u (z : Z) (q : ResponseCalibrationOutsideMode) :=
        responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) (mark (.inl 0)) b q.1 *
          raw (S.wave (1+(o+1)+m) (P y)) (responseCalibrationJoinOuter (o+1) (q,z.1.1)) z.2
      let v (z : Z) (q : ResponseCalibrationOutsideMode) :=
        responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) (mark (.inl 1)) b q.1 *
          raw (S.wave (1+(i+1)+m) (P x)) (responseCalibrationJoinOuter (i+1) (q,z.1.2)) z.2
      let T (p : Z × (ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode)) :=
        if p.2.1.2 0 = p.2.2.2 0 then M p.1 * conj (u p.1 p.2.1) * v p.1 p.2.2 else 0
      have he (p : Z × (ResponseCalibrationOutsideMode × ResponseCalibrationOutsideMode)) :
          U (J p) = T p := by
        rcases p with ⟨z,q⟩
        dsimp only [U, T, J]
        rw [responseCalibration_positionRowChart_apply, responseCalibration_polarizedPositionKernel_split]
        by_cases h : q.1.2 0 = q.2.2 0
        · simp only [ite_eq_left h, u, v, M, map_mul]
          ring
        · simp only [ite_eq_right h, zero_mul]
      have hJ := responseCalibration_positionRowChart_preserving (i+1) (o+1) m
      have hT := (hJ.integrable_comp_of_integrable hU).congr (ae_of_all _ he)
      let _ : SigmaFinite (dm (o+1)) := instSigmaFiniteModesDm _
      let _ : SigmaFinite (dm (i+1)) := instSigmaFiniteModesDm _
      let _ : SigmaFinite (dm m) := instSigmaFiniteModesDm _
      let _ : SigmaFinite ν := by dsimp only [ν, responseCalibrationMiddleMeasure]; infer_instance
      simp_rw [he]
      exact responseCalibration_positionAnchor_fubini M u v hT

end QG.Scalar.Scattering.ParticleCalibration
