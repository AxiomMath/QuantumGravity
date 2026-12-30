import QG.ScalarModel.Processes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The old state for the score retains the offset, centre and old field in
the same L² vector. The finite incoming body index is traced before either
angular frame is adjoined. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.OldSpectrum
open ScalarModel

def carrier (H : Hilbert) : Hilbert where
  E := Lp H.E 2 (volume : Measure Four)
  separable := by
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    infer_instance

def offset (t : ℝ) (p : Four) : Four := (t-p.1,p.2)

theorem offset_preserves (t : ℝ) :
    MeasurePreserving (offset t) (volume : Measure Four) volume :=
  (volume.measurePreserving_sub_left t).prod (MeasurePreserving.id volume)

def inOffset (H : Hilbert) (t : ℝ) : Lp H.E 2 (volume : Measure Four) →ₗᵢ[ℂ]
    Lp H.E 2 (volume : Measure Four) :=
  Lp.compMeasurePreservingₗᵢ ℂ (offset t) (offset_preserves t)

theorem inOffset_ae {H : Hilbert} (t : ℝ) (v : Lp H.E 2 (volume : Measure Four)) :
    inOffset H t v =ᵐ[volume] fun p => v (offset t p) :=
  Lp.coeFn_compMeasurePreserving v (offset_preserves t)

theorem inOffset_twice {H : Hilbert} (t : ℝ) (v : Lp H.E 2 (volume : Measure Four)) :
    inOffset H t (inOffset H t v) = v := by
  apply Lp.ext
  refine (inOffset_ae t (inOffset H t v)).trans
    (((offset_preserves t).quasiMeasurePreserving.ae_eq_comp (inOffset_ae t v)).trans ?_)
  exact Filter.Eventually.of_forall fun p => congrArg (fun q => v q) (by simp [offset])

variable {H : Hilbert} {n : ℕ}

def weight (a : Fin n → H.E) : ℝ := ∑ j, ‖a j‖^2

theorem weight_nonneg (a : Fin n → H.E) : 0 ≤ weight a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def pad (a : Fin n → H.E) (j : ℕ) : H.E :=
  if hj : j < n then a ⟨j,hj⟩ else 0

private theorem pad_sum {V : Type} [AddCommMonoid V] [TopologicalSpace V]
    (a : Fin n → H.E) (φ : H.E → V) (zero : φ 0 = 0) :
    HasSum (fun j => φ (pad a j)) (∑ j, φ (a j)) := by
  have finite : HasSum (fun j => φ (pad a j)) (∑ j ∈ Finset.range n, φ (pad a j)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' : ¬ j < n := fun h => hj (Finset.mem_range.mpr h)
    simpa only [pad, dite_eq_right hj'] using zero
  rw [← Fin.sum_univ_eq_sum_range] at finite
  simpa [pad] using finite

private def scale (a : Fin n → H.E) : ℂ := (↑(Real.sqrt (weight a)) : ℂ)⁻¹

private theorem scale_sq {a : Fin n → H.E} (h : 0 < weight a) :
    ‖scale a‖^2 = (weight a)⁻¹ := by
  rw [scale, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt h.le]

/-- Trace out the finite incoming body index. Dividing the columns by the
square root of their weight makes the conditional state have trace one. -/
def normalized (a : Fin n → H.E) (h : 0 < weight a) : State H where
  vec := pad fun j => scale a • a j
  trace_one := by
    have ht := pad_sum (fun j => scale a • a j) (fun v => ‖v‖^2) (by simp)
    rw [show (∑ j, ‖scale a • a j‖^2) = 1 by
      simp only [norm_smul, mul_pow, ← Finset.mul_sum, scale_sq h]
      exact inv_mul_cancel₀ h.ne'] at ht
    exact ht

theorem normalized_read (a : Fin n → H.E) (h : 0 < weight a) (U : Op H) :
    (weight a : ℂ) * (normalized a h).read U = ∑ j, ⟪a j,U (a j)⟫_ℂ := by
  have ht := pad_sum (fun j => scale a • a j) (fun v => ⟪v,U v⟫_ℂ) (by simp)
  change (weight a : ℂ) * (∑' j, ⟪pad (fun k => scale a • a k) j,
    U (pad (fun k => scale a • a k) j)⟫_ℂ) = _
  rw [ht.tsum_eq]
  have hs : (weight a : ℂ) * (scale a * conj (scale a)) = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, scale_sq h,
      ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one]
  simp only [map_smul, inner_smul_left, inner_smul_right, ← Finset.mul_sum]
  calc
    _ = ((weight a : ℂ) * (scale a * conj (scale a))) * ∑ j, ⟪a j,U (a j)⟫_ℂ := by ring
    _ = _ := by rw [hs, one_mul]

end QG.Canonical.OldSpectrum
