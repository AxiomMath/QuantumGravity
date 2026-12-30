import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFrame
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal

/-! The exact left rotation matrix of the original partner frame,
and the right translation needed to evaluate a body shape in that frame. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise

namespace QG.Scalar.Microscopic.StoredAngularAction

open private degree_left_translate from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal

theorem degree_transpose {n : ℕ} {a : Mat3 → ℂ} (ha : a ∈ Driven.degree n) :
    (fun A : Mat3 => a A.transpose) ∈ Driven.degree n := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, i, j, rfl⟩ := hf
    exact Submodule.subset_span ⟨k, hk, j, i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add f h _ _ hf hh => exact Submodule.add_mem _ hf hh
  | smul z f _ hf => exact Submodule.smul_mem _ z hf

theorem degree_right_translate {n : ℕ} {a : Mat3 → ℂ}
    (ha : a ∈ Driven.degree n) (H : Mat3) :
    (fun A : Mat3 => a (A*H)) ∈ Driven.degree n := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    degree_transpose (degree_left_translate (degree_transpose ha) H.transpose)

theorem degree_smooth {n : ℕ} {a : Mat3 → ℂ} (ha : a ∈ Driven.degree n) :
    ContDiff ℝ ∞ a := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, _, i, j, rfl⟩ := hf
    apply contDiff_prod
    intro r _
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ ℝ (j r)).comp (contDiff_apply ℝ (Axis → ℝ) (i r)))
  | zero => exact contDiff_const
  | add f h _ _ hf hh => exact hf.add hh
  | smul z f _ hf => exact hf.const_smul z

theorem degree_measurable {n : ℕ} {a : Mat3 → ℂ} (ha : a ∈ Driven.degree n) :
    Measurable a := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, _, i, j, rfl⟩ := hf
    exact Finset.measurable_prod _ fun r _ => Complex.measurable_ofReal.comp
      (Matrix.measurable_apply (i := i r) (j := j r))
  | zero => exact measurable_const
  | add f h _ _ hf hh => exact hf.add hh
  | smul z f _ hf => exact measurable_const.smul hf

theorem spinFrame_mul {G H : Mat3} (hG : spinFrame G) (hH : spinFrame H) :
    spinFrame (G*H) := by
  unfold spinFrame at *
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc H.transpose G.transpose, ← Matrix.mul_assoc G.transpose G,
      hG.1, Matrix.one_mul, hH.1]
  · rw [Matrix.det_mul, hG.2, hH.2, one_mul]

variable {s : IdleLaw.Setting} {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

theorem section_read {G H : Mat3} (hH : spinFrame H) (j : D.Index) (a : PartnerFrame.Signs) :
    D.section j (G.transpose*H) a =
      ∑ k, D.rotation G k j * D.section k H a := by
  have hu := D.complete (fun M => D.basis j.1 (G.transpose*M))
    (degree_left_translate (D.angular j.1) G.transpose) H hH
  rw [PartnerFrame.Data.section, hu, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j.2]
  · simp only [PartnerFrame.Data.section, PartnerFrame.Data.rotation, ite_true, mul_assoc]
  · intro b _ hb
    simp [PartnerFrame.Data.rotation, hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem section_forward {G H : Mat3} (hG : spinFrame G) (hH : spinFrame H)
    (j : D.Index) (a : PartnerFrame.Signs) :
    D.section j H a = ∑ k, D.rotation G k j * D.section k (G*H) a := by
  have h := section_read D (G := G) (spinFrame_mul hG hH) j a
  simpa only [← Matrix.mul_assoc, hG.1, Matrix.one_mul] using h

/-- The proper frame is reflected with the shape and its section evaluates
in the character basis used by the canonical `PartnerFrame`. -/
def label {n : ℕ} (W : Fin 3 → ℝ → ℝ) (odd : Bool) (y : Shell n) : PartnerFrame.Signs :=
  (decide (StoredAngularFrame.orientation W y < 0), odd)

theorem label_rotate {n : ℕ} (W : Fin 3 → ℝ → ℝ) (odd : Bool) (y : Shell n)
    {G : Mat3} (hG : spinFrame G) :
    label W odd (StoredPolygonCoordinates.spun G y) = label W odd y := by
  simp only [label, StoredAngularFrame.orientation_rotate W y hG]

theorem label_neg {n : ℕ} {W : Fin 3 → ℝ → ℝ} (odd : Bool) {y : Shell n}
    (hy : StoredAngularFrame.orientation W y ≠ 0) :
    label W odd (-y) = (!(label W odd y).1, odd) := by
  rcases lt_or_gt_of_ne hy with hn | hp
  · have hn' : ¬ -StoredAngularFrame.orientation W y < 0 := by linarith
    simp [label, StoredAngularFrame.orientation_neg, hn, hn']
  · have hp' : -StoredAngularFrame.orientation W y < 0 := by linarith
    simp [label, StoredAngularFrame.orientation_neg, hp', not_lt_of_ge hp.le]

theorem section_reflection (j : D.Index) (H : Mat3) (b : PartnerFrame.Signs) :
    D.section j H (!b.1,b.2) =
      PartnerFrame.character j.2 (true,false) * D.section j H b := by
  rcases j with ⟨j, a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [PartnerFrame.Data.section, PartnerFrame.character]

end QG.Scalar.Microscopic.StoredAngularAction
