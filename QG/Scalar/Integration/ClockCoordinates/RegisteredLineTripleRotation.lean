import QG.Scalar.Integration.ClockLines.RegisteredLineFrameRight
import QG.Scalar.Fields.Occupation.TripleFibre
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! Rotation pullback for the ordered triple selector on raw shell functions. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding (VacancyRotation vacancySpatialRotationMatrix)
open Fields (TripleFree measurable_guardFibre)
open Canonical.BH (guardInsertThree_apply guardInsertThree_spectator)
open private spatial_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

set_option autoImplicit false

private theorem retained_isometry (c : Constants) (j : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (t : Shell 3) :
    Guard.retained c j (R ∘ t) ↔ Guard.retained c j t := by
  simp only [Guard.retained, Guard.band, Guard.leg, frequency, Function.comp_apply,
    R.norm_map, ← R.map_smul, ← R.map_sub]

private theorem third_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (t : Shell 3) (p : TripleFree) :
    Guard.third (R ∘ t) (R p.1, R p.2) = R ∘ Guard.third t p := by
  funext i
  fin_cases i <;> simp [Guard.third, map_sum, map_sub]

private theorem insertThree_isometry {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (k : Shell n) (a : Fin 3 ↪ Fin n) (u : Shell 3) :
    Guard.insertThree (R ∘ k) a (R ∘ u) = R ∘ Guard.insertThree k a u := by
  funext i
  by_cases hi : i ∈ range a
  · obtain ⟨z, rfl⟩ := hi
    exact (guardInsertThree_apply (R ∘ k) a (R ∘ u) z).trans
      (congrArg R (guardInsertThree_apply k a u z).symm)
  · exact (guardInsertThree_spectator (R ∘ k) a (R ∘ u) hi).trans
      (congrArg R (guardInsertThree_spectator k a u hi).symm)

private theorem cell_matrix_isometry (c : Constants) (j : ℕ) (Q S : Mat3)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (hS : ∀ p : Space3, S.mulVec p = fun i => R p i)
    (p : Space3) : Guard.cell c j (Q * S) p = Guard.cell c j Q (R p) := by
  simp only [Guard.cell, Guard.leg, frequency, R.norm_map, ← Matrix.mulVec_mulVec, hS]

/-- Pulling the input by an isometry transports each conditional average,
with the isometry's matrix absorbed on the right of the frame. -/
theorem lineGuardAverage_pullback {n : ℕ} (c : Constants) (j : ℕ) (Q S : Mat3)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (hS : ∀ p : Space3, S.mulVec p = fun i => R p i)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    Guard.average c j (Q * S) (fun p => v (R ∘ p)) a k l =
      Guard.average c j Q v a (R ∘ k) l := by
  let t := k ∘ a
  let e : TripleFree ≃ᵐ TripleFree :=
    R.toHomeomorph.toMeasurableEquiv.prodCongr R.toHomeomorph.toMeasurableEquiv
  let D := Guard.fibre c j Q (R ∘ t)
  let D' := Guard.fibre c j (Q * S) t
  have hD : MeasurableSet D := measurable_guardFibre c j Q (R ∘ t)
  have he : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact R.measurePreserving.prod R.measurePreserving
  have hPre : e ⁻¹' D = D' := by
    ext p
    change (Guard.retained c j (Guard.third (R ∘ t) (R p.1, R p.2)) ∧
        ∀ i, Guard.cell c j Q (Guard.third (R ∘ t) (R p.1, R p.2) i) =
          Guard.cell c j Q (R (t i))) ↔
      Guard.retained c j (Guard.third t p) ∧
        ∀ i, Guard.cell c j (Q * S) (Guard.third t p i) = Guard.cell c j (Q * S) (t i)
    simp only [third_isometry, retained_isometry, cell_matrix_isometry c j Q S R hS,
      Function.comp_apply]
  have hVol : volume.real D' = volume.real D := by
    rw [← hPre, measureReal_def, measureReal_def, he.measure_preimage hD.nullMeasurableSet]
  have heD : MeasurePreserving e (volume.restrict D') (volume.restrict D) :=
    hPre ▸ he.restrict_preimage hD
  let f (p : TripleFree) := v (Guard.insertThree (R ∘ k) a (Guard.third (R ∘ t) p)) l
  have hInt : (∫ p in D', v (R ∘ Guard.insertThree k a (Guard.third t p)) l) =
      ∫ p in D, f p := by
    rw [← heD.integral_comp' f]
    congr 1
    funext p
    change _ = v (Guard.insertThree (R ∘ k) a (Guard.third (R ∘ t) (R p.1, R p.2))) l
    rw [third_isometry, insertThree_isometry]
  change (if (∀ i, l (a i) = sc) ∧ Guard.retained c j t then
    (∫ p in D', v (R ∘ Guard.insertThree k a (Guard.third t p)) l) / (volume.real D' : ℂ) else 0) =
    if (∀ i, l (a i) = sc) ∧ Guard.retained c j (R ∘ t) then
      (∫ p in D, f p) / (volume.real D : ℂ) else 0
  rw [retained_isometry, hInt, hVol]

/-- Every proper rotation pulls through the actual frame-averaged selector. -/
theorem lineGuardTriples_rotation {n : ℕ} (c : Constants) (μ : Measure Mat3)
    (hμ : Guard.frames μ) (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (hR : R.toLinearEquiv.toLinearMap.det = 1) (v : Sector n) (k : Shell n) (l : Spins n) :
    Guard.triples c μ j (fun t => v (R ∘ t)) k l =
      Guard.triples c μ j v (R ∘ k) l := by
  let g := vacancySpatialRotationMatrix (⟨R, hR⟩ : VacancyRotation)
  have hg (p : Space3) : g.val.mulVec p = fun i => R p i := by
    funext i
    change (∑ z, g.val i z * p z) = R p i
    rw [← spatial_coord, QG.Scalar.Binding.BindingInternalRotation.spatial_rotationMatrix]
  unfold Guard.triples
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let f (Q : Mat3) :=
    (Guard.average c j Q (fun t => v (R ∘ t)) a k l +
      Guard.average c j (-Q) (fun t => v (R ∘ t)) a k l) / 2
  change (∫ Q, f Q ∂μ) = _
  rw [← (lineFrameRight_preserving hμ g).integral_comp' f]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun Q => ?_
  change f (Q * g.val) = _
  dsimp only [f]
  rw [← Matrix.neg_mul, lineGuardAverage_pullback c j Q g.val R hg,
    lineGuardAverage_pullback c j (-Q) g.val R hg]

end QG.Scalar.Integration.RegisteredClockBlocks
