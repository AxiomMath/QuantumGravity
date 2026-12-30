import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLetter
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAverage
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Closed separable spaces of single-letter contractions are preserved by
weighted strong operator averages. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def hitLetterLinear (n : ℕ) {f : Amp} (hf : Amplitude f) :
    Op completedHilbert →L[ℂ] Op completedHilbert :=
  let R := Op completedHilbert
  let Q := newtonHitQ n
  let L := newtonHitLower (n + 1) hf
  let mul := ContinuousLinearMap.mul ℂ R
  (ContinuousLinearMap.mulLeftRight ℂ R Q Q).comp (mul L - mul.flip L)

private theorem hitLetterLinear_apply (n : ℕ) {f : Amp} (hf : Amplitude f) (A : Op completedHilbert) :
    hitLetterLinear n hf A = newtonHitLetter n hf A := rfl

set_option maxHeartbeats 1000000 in
private theorem hit_contact_average {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {V : Set Space3} {n : ℕ} {M : Submodule ℂ (Op completedHilbert)}
    (hClosed : IsClosed (M : Set (Op completedHilbert)))
    (hSep : TopologicalSpace.IsSeparable (M : Set (Op completedHilbert)))
    (F : X → Op completedHilbert) (hF : ∀ v, Continuous fun x => F x v)
    {C : ℝ} (hBound : ∀ x, ‖F x‖ ≤ C)
    (hContact : ∀ x, NewtonHitContact V n M (F x))
    {ψ : X → ℂ} (hψ : Integrable ψ μ) {A : Op completedHilbert}
    (hA : ∀ v, A v = ∫ x, ψ x • F x v ∂μ) : NewtonHitContact V n M A := by
  intro f hf hV
  let Q := newtonHitQ n
  let L := newtonHitLower (n + 1) hf
  let E (x : X) := newtonHitLetter n hf (F x)
  have hE (v : completedHilbert.E) : Continuous fun x => E x v := by
    change Continuous (fun x => Q (L (F x (Q v)) - F x (L (Q v))))
    exact Q.continuous.comp ((L.continuous.comp (hF (Q v))).sub (hF (L (Q v))))
  have hEM (x : X) : E x ∈ M := hContact x hf hV
  have hStrong := newton_hit_stronglyMeasurable E
    (hSep.mono (range_subset_iff.mpr hEM)) hE
  let : CompleteSpace M := hClosed.completeSpace_coe
  let : SecondCountableTopology M := hSep.secondCountableTopology
  let : MeasurableSpace (Op completedHilbert) := borel _
  let : BorelSpace (Op completedHilbert) := ⟨rfl⟩
  let G (x : X) : M := ⟨E x, hEM x⟩
  have hG : StronglyMeasurable G := hStrong.measurable.subtype_mk.stronglyMeasurable
  have hInt : Integrable (fun x => ψ x • G x) μ := by
    refine (hψ.norm.mul_const (‖hitLetterLinear n hf‖ * C)).mono'
      (hψ.aestronglyMeasurable.smul hG.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖newtonHitLetter n hf (F x)‖ ≤ ‖hitLetterLinear n hf‖ * C
    rw [← hitLetterLinear_apply]
    exact ((hitLetterLinear n hf).le_opNorm (F x)).trans
      (mul_le_mul_of_nonneg_left (hBound x) (norm_nonneg _))
  let B : M := ∫ x, ψ x • G x ∂μ
  suffices h : newtonHitLetter n hf A = M.subtypeL B from h ▸ B.property
  apply ContinuousLinearMap.ext
  intro v
  let W (w : completedHilbert.E) (x : X) := ψ x • F x w
  have hW (w : completedHilbert.E) : Integrable (W w) μ := by
    refine (hψ.norm.mul_const (C * ‖w‖)).mono'
      (hψ.aestronglyMeasurable.smul (hF w).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    change ‖ψ x • F x w‖ ≤ ‖ψ x‖ * (C * ‖w‖)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((F x).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _))) (norm_nonneg _)
  have hEval : (M.subtypeL B) v = ∫ x, ψ x • E x v ∂μ :=
    (((ContinuousLinearMap.apply ℂ completedHilbert.E v).comp M.subtypeL).integral_comp_comm hInt).symm
  rw [hEval]
  change Q (L (A (Q v)) - A (L (Q v))) = _
  rw [hA (Q v), hA (L (Q v))]
  change Q (L (∫ x, W (Q v) x ∂μ) - ∫ x, W (L (Q v)) x ∂μ) = _
  have hDiff : Integrable (fun x => L (W (Q v) x) - W (L (Q v)) x) μ :=
    (L.integrable_comp (hW (Q v))).sub (hW (L (Q v)))
  rw [← L.integral_comp_comm (hW (Q v)),
    ← integral_sub (L.integrable_comp (hW (Q v))) (hW (L (Q v))),
    ← Q.integral_comp_comm hDiff]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change Q (L (ψ x • F x (Q v)) - ψ x • F x (L (Q v))) =
      ψ x • Q (L (F x (Q v)) - F x (L (Q v)))
    rw [map_smul, ← smul_sub, map_smul]

/-- A weighted strong average of unitary conjugates retains the contact
property whenever every conjugate has it in the same closed separable space. -/
theorem NewtonHitContact.unitary_average {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {V : Set Space3} {n : ℕ} {M : Submodule ℂ (Op completedHilbert)}
    (hClosed : IsClosed (M : Set (Op completedHilbert)))
    (hSep : TopologicalSpace.IsSeparable (M : Set (Op completedHilbert)))
    (U : X → Unitary completedHilbert completedHilbert)
    (hU : ∀ v, Continuous fun x => U x v) (hInv : ∀ v, Continuous fun x => (U x).symm v)
    (T : Op completedHilbert) (hT : ∀ x, NewtonHitContact V n M ((U x).conjStarAlgEquiv T))
    {ψ : X → ℂ} (hψ : Integrable ψ μ) {A : Op completedHilbert}
    (hA : ∀ v, A v = ∫ x, ψ x • U x (T ((U x).symm v)) ∂μ) : NewtonHitContact V n M A := by
  let F (x : X) := (U x).conjStarAlgEquiv T
  have hF (v : completedHilbert.E) : Continuous fun x => F x v :=
    countUnitary_continuous_apply hU (T.continuous.comp (hInv v))
  have hBound (x : X) : ‖F x‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖U x (T ((U x).symm v))‖ ≤ ‖T‖ * ‖v‖
    rw [(U x).norm_map, ← (U x).symm.norm_map v]
    exact T.le_opNorm _
  intro f hf hSupp
  exact hit_contact_average hClosed hSep F hF hBound hT hψ hA hf hSupp

end QG.Scalar.Laboratory
