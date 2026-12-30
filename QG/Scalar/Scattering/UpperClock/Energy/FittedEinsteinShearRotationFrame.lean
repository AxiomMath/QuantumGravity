import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.Geometry.Normalization.Blocks

/-! The rest-Lorentz action on the input projection and output configuration. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.FittedEinsteinShearRotation
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Binding QG.Scalar.Geometry
open BindingSourceRotation
open private inverse_rest from QG.Scalar.Geometry.Normalization.Blocks
open private transform_at inverseBoost_inverseBoost from QG.Boson.Boost

variable (A : Lorentz) (hA : A.L (1, 0) = (1, 0))

theorem transform_congr_ae {f g : Amp} (h : f =ᵐ[volume] g) :
    transformAmp A f =ᵐ[volume] transformAmp A g := by
  filter_upwards [(momentum_quasiMeasurePreserving (inverseBoost A)).ae h] with k hk
  rw [transform_at, transform_at, hk]

private theorem conj_spinEntry (R : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    conj (spinEntry R a b) = spinEntry R a b := by
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> rcases b with ⟨i', j'⟩ | ⟨⟩ <;> simp [spinEntry]

include hA in
private theorem transform_mate {f : Amp} (hf : Amplitude f) :
    realMate (transformAmp A f) =ᵐ[volume] transformAmp A (realMate f) := by
  let R := (vacancyLorentzRotation A hA).val
  have hpre := R.symm.measurePreserving.quasiMeasurePreserving.ae hf.2
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hpre,
    R.symm.measurePreserving.quasiMeasurePreserving.ae (mate_valid hf).2,
    Measure.ae_ne (volume : Measure Space3) 0] with k hkf hkm hk
  funext a
  change conj (transformAmp A f (-k) a) = transformAmp A (realMate f) k a
  rw [transformAmp_rest A hA f (neg_ne_zero.mpr hk) hkf,
    transformAmp_rest A hA (realMate f) hk hkm]
  simp [realMate, conj_spinEntry, map_sum, map_mul, map_neg]

private def scalarFactor (a : Component) : ℂ := if a = sc then -Complex.I else 1

private theorem undo_eq (f : Amp) (k : Space3) (a : Component) :
    undoScalar f k a = scalarFactor a * f k a := by
  by_cases ha : a = sc <;> simp [undoScalar, scalarFactor, ha]

include hA in
private theorem undo_transform {f : Amp} (hf : Amplitude f) :
    undoScalar (transformAmp A f) =ᵐ[volume] transformAmp A (undoScalar f) := by
  let R := (vacancyLorentzRotation A hA).val
  filter_upwards [R.symm.measurePreserving.quasiMeasurePreserving.ae hf.2,
    R.symm.measurePreserving.quasiMeasurePreserving.ae (undo_valid hf).2,
    Measure.ae_ne (volume : Measure Space3) 0] with k hkf hku hk
  funext a
  rw [undo_eq, transformAmp_rest A hA f hk hkf, transformAmp_rest A hA (undoScalar f) hk hku,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [undo_eq]
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> rcases b with ⟨i', j'⟩ | ⟨⟩ <;>
    simp [scalarFactor, spinEntry, sc]

include hA in
private theorem transform_real {f : Amp} (hf : RealSection f) :
    RealSection (transformAmp A f) :=
  ⟨transform_valid A hf.1, (transform_mate A hA hf.1).trans (transform_congr_ae A hf.2)⟩

def rotationFrame (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (transform_real A hA (frameRep_real u))

theorem rotationFrame_rep (u : realFrameSpace) :
    frameRep (rotationFrame A hA u) =ᵐ[volume] transformAmp A (frameRep u) :=
  realFrameOfAmp_rep _ _

theorem rotationFrame_configuration (u : realFrameSpace) :
    configuration (rotationFrame A hA u) =ᵐ[volume] transformAmp A (configuration u) :=
  (undo_congr (rotationFrame_rep A hA u)).trans (undo_transform A hA (frameRep_real u).1)

theorem rotationFrame_onto : Function.Surjective (rotationFrame A hA) := by
  intro u
  let B := inverseBoost A
  let hB := inverse_rest A hA
  refine ⟨rotationFrame B hB u, Subtype.ext (frameRep_ext ?_)⟩
  refine (rotationFrame_rep A hA _).trans
    ((transform_congr_ae A (rotationFrame_rep B hB u)).trans ?_)
  simpa only [B, inverseBoost_inverseBoost] using transform_inverse B (frameRep_real u).1

theorem rotationFrame_inner (u v : realFrameSpace) :
    ⟪rotationFrame A hA u, rotationFrame A hA v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep,
    realFrame_pair_congr (rotationFrame_rep A hA u) (rotationFrame_rep A hA v),
    transform_pair A (frameRep_real u).1 (frameRep_real v).1]

theorem shift_rotation {y : Amp} (hy : Amplitude y) :
    shift (transformAmp A y) = rotationFrame A hA (shift y) := by
  apply ext_inner_left ℝ
  intro w
  obtain ⟨u, rfl⟩ := rotationFrame_onto A hA w
  rw [rotationFrame_inner A hA, shift_inner _ (transform_valid A hy), shift_inner _ hy,
    realFrame_pair_congr (rotationFrame_configuration A hA u) EventuallyEq.rfl,
    transform_pair A (config_valid u) hy]

theorem rotation_weight (w : Space3 → ℝ)
    (hw : ∀ k, w ((vacancyLorentzRotation A hA).val.symm k) = w k) (y : Amp) :
    weightedAmp (transformAmp A y) w = transformAmp A (weightedAmp y w) := by
  funext k a
  have he := congrFun (transform_multiplier A (fun p => (w p : ℂ)) y k) a
  have hMom : momentumMap (inverseBoost A) k = (vacancyLorentzRotation A hA).val.symm k := by
    change (A.L.symm (nullVec k)).2 = _
    rw [vacancyLorentzRotation_inverse_apply A hA]
    rfl
  rw [hMom, hw] at he
  exact he.symm

end QG.Scalar.Scattering.FittedEinsteinShearRotation
