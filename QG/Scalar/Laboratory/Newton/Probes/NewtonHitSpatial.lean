import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAction
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTranslate

/-! Spatial conjugation of finite-mode polynomials on the completed carrier. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {ħ : ℝ}

def newtonHitSpatial (ħ : ℝ) (b : Space3) : Op completedHilbert ≃⋆+* Op completedHilbert :=
  (countSpatial completedSectors ħ b).conjStarAlgEquiv.toStarRingEquiv

private theorem hit_spatial_inverse (ħ : ℝ) (b : Space3) :
    (countSpatial completedSectors ħ b).symm = countSpatial completedSectors ħ (-b) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (countSpatial completedSectors ħ b).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  unfold countSpatial
  rw [translations_add, show ((0,-b) : Four) + (0,- -b) = 0 by ext <;> simp,
    translations_zero]

theorem newtonHitSpatial_eq (ħ : ℝ) (b : Space3) (A : Op completedHilbert) :
    newtonHitSpatial ħ b A = countMiddleTranslate completedSectors ħ A b := by
  ext v
  change countSpatial completedSectors ħ b (A ((countSpatial completedSectors ħ b).symm v)) = _
  rw [hit_spatial_inverse]
  rfl

theorem newtonHitSpatial_symm (ħ : ℝ) (b : Space3) :
    (newtonHitSpatial ħ b).symm = newtonHitSpatial ħ (-b) := by
  unfold newtonHitSpatial
  rw [← StarAlgEquiv.toStarRingEquiv_symm, LinearIsometryEquiv.symm_conjStarAlgEquiv,
    hit_spatial_inverse]

theorem newtonHitSpatial_norm (ħ : ℝ) (b : Space3) (A : Op completedHilbert) :
    ‖newtonHitSpatial ħ b A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let U := countSpatial completedSectors ħ b
  change ‖U (A (U.symm v))‖ ≤ _
  rw [U.norm_map]
  exact (A.le_opNorm _).trans_eq (by rw [U.symm.norm_map])

theorem newtonHitSpatial_lower (hh : ħ ≠ 0) (b : Space3) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    newtonHitSpatial ħ b (newtonHitLower n hf) =
      newtonHitLower n (newtonHitTranslate_valid b hf) := by
  ext v
  rw [newtonHitSpatial_eq, newtonHitLower_translate_spatial hh]
  rfl

theorem newtonHitSpatial_action (hh : ħ ≠ 0) (b : Space3) (V : Set Space3) :
    NewtonHitAction V (newtonHitSpatial ħ b) := by
  apply NewtonHitAction.unitary
  · intro n v
    apply completedSectors.ext
    intro k
    filter_upwards [countSpatial_wave completedSectors hh b k (newtonHitQ n v),
      particleCut_wave completedSectors n k v,
      particleCut_wave completedSectors n k (countSpatial completedSectors ħ b v),
      countSpatial_wave completedSectors hh b k v] with p hx hy hz hu
    rw [show particleCut completedSectors n = newtonHitQ n from rfl] at hy hz
    rw [hx,hy,hz]
    split <;> simp only [hu,smul_zero,Pi.zero_apply]
  · intro f hf hV
    refine ⟨_,newtonHitTranslate_valid b hf,?_,fun n => newtonHitSpatial_lower hh b n hf⟩
    filter_upwards [hV] with p hp h
    simp only [newtonHitTranslate,sharpMomentumPhase,hp h,smul_zero]

/-- The full conjugating group is strongly continuous. Its orbit
of any fixed finite polynomial is continuous in operator norm. -/
theorem newtonHitSpatial_continuous (hh : ħ ≠ 0) {V : Set Space3}
    {A : ℕ → Op completedHilbert} (hA : A ∈ newtonHitAlgebra V) (m : ℕ) :
    Continuous (fun b => newtonHitSpatial ħ b (A m)) := by
  unfold newtonHitAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨_,hf,_,rfl|rfl⟩ := hA
    · simp only [newtonHitSpatial_lower hh]
      exact newtonHitLower_translate_continuous m hf
    · simp only [← ContinuousLinearMap.star_eq_adjoint,map_star,newtonHitSpatial_lower hh]
      exact (newtonHitLower_translate_continuous m hf).star
  | algebraMap z =>
    simp only [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply]
    have he (b : Space3) : newtonHitSpatial ħ b (z • 1) = z • 1 := by
      change (countSpatial completedSectors ħ b).conjStarAlgEquiv (z • 1) = _
      rw [map_smul,map_one]
    simp only [he]
    exact continuous_const
  | add A B _ _ ha hb =>
    simp only [Pi.add_apply,map_add]
    exact ha.add hb
  | mul A B _ _ ha hb =>
    simp only [Pi.mul_apply,map_mul]
    exact ha.mul hb

end QG.Scalar.Laboratory
