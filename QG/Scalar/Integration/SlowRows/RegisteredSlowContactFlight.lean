import QG.Scalar.Integration.SlowRows.RegisteredSlowContactStable
import QG.Scalar.Scattering.DatedPackets.FieldWindowFlight
import QG.Scalar.Scattering.RadialRegistration

/-! Spatial covariance and flight of the finite-count contact operators. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private slow_contact_integral_spatial from QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial
open private fieldWindowFlight_adj from QG.Scalar.Scattering.DatedPackets.FieldWindowFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem slow_particleCut_spatial {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    (L : ℕ) (y : Space3) (v : H.E) :
    particleCut S L (countSpatial S ħ y v) = countSpatial S ħ y (particleCut S L v) := by
  apply S.ext
  intro n
  filter_upwards [particleCut_wave S L n (countSpatial S ħ y v), countSpatial_wave S hħ y n v,
    countSpatial_wave S hħ y n (particleCut S L v), particleCut_wave S L n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hn : n ≤ L
  · simpa only [ite_eq_left hn] using h₂
  · simp only [ite_eq_right hn, Pi.zero_apply, smul_zero]

/-- The normalized prefix readback commutes with every spatial translation. -/
theorem slow_contact_prefix_spatial {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    (T X : Op H) {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (L : ℕ)
    (hRead : ∀ u v : H.E, ⟪u, X v⟫_ℂ =
      slowContactForm S ħ T C a d (particleCut S L u) (particleCut S L v)) (y : Space3) :
    Commute X (unitaryOp (countSpatial S ħ y)) := by
  let U := countSpatial S ħ y
  have hForm (u v : H.E) : slowContactForm S ħ T C a d (U u) (U v) =
      slowContactForm S ħ T C a d u v := by
    unfold slowContactForm
    congr 1
    apply tsum_congr
    intro m
    exact slow_contact_integral_spatial S hħ T (m+3) m (C.amplitude a) (C.amplitude d) u v y
  have hCov (u v : H.E) : ⟪U u, X (U v)⟫_ℂ = ⟪u, X v⟫_ℂ := by
    rw [hRead, hRead]
    simpa only [U, slow_particleCut_spatial S hħ L y] using hForm (particleCut S L u) (particleCut S L v)
  change X * unitaryOp U = unitaryOp U * X
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  obtain ⟨w, rfl⟩ := U.surjective u
  exact (hCov w v).trans (U.inner_map_map w (X v)).symm

/-- On the registered free carrier, both contact orientations commute
with the actual total-spatial-momentum flight for every time. -/
theorem slow_contact_prefix_flight (c : Constants) (T X : Op (base c).H)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (L : ℕ)
    (hRead : ∀ u v : (base c).H.E, ⟪u, X v⟫_ℂ = slowContactForm completedSectors c.hbar T C a d
      (particleCut completedSectors L u) (particleCut completedSectors L v)) :
    (∀ t v, X (fieldFlight (base c) t v) = fieldFlight (base c) t (X v)) ∧
    (∀ t v, X.adjoint (fieldFlight (base c) t v) = fieldFlight (base c) t (X.adjoint v)) := by
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  have hTrans (y : Space3) (v : (base c).H.E) :
      countSpatial completedSectors c.hbar (-y) v = freeTranslation (base c) (0, y) v := by
    simp only [countSpatial, neg_neg, freeTranslation, hF]
    exact translations_spectral (completedSectors.fock c.hbar).charge (0, y) v
  have hX (y : Space3) (v : (base c).H.E) :
      X (freeTranslation (base c) (0, y) v) = freeTranslation (base c) (0, y) (X v) := by
    have h := DFunLike.congr_fun
      (slow_contact_prefix_spatial completedSectors c.quantum.ne' T X C a d L hRead (-y)).eq v
    change X (countSpatial completedSectors c.hbar (-y) v) =
      countSpatial completedSectors c.hbar (-y) (X v) at h
    simpa only [hTrans] using h
  have hUp (t : ℝ) (v : (base c).H.E) :
      X (fieldFlight (base c) t v) = fieldFlight (base c) t (X v) :=
    spatial_op_commute X hX
      (bb_comp (g := fun k : Space3 => ‖k‖) (forwardBB c.hbar t) measurable_norm) v
  refine ⟨hUp, fun t v => ?_⟩
  have hComp : (fieldFlight (base c) (-t)).comp X = X.comp (fieldFlight (base c) (-t)) :=
    DFunLike.ext _ _ fun u => (hUp (-t) u).symm
  have h := congrArg ContinuousLinearMap.adjoint hComp
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    fieldWindowFlight_adj, neg_neg] at h
  exact DFunLike.congr_fun h v

end QG.Scalar.Integration.RegisteredSplitting
