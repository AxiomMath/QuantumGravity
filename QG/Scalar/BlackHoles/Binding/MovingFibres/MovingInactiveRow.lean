import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardMeasure
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum

/-! Canonical product rows with no admissible physical base. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (rowSpan)
open scoped Classical

namespace QG.Scalar.Binding.MovingInactiveRow

variable {c : Constants} (x : Realized c) {a : Cell} {first N : ℕ}

include x in
/-- The coefficient Hilbert space vanishes if the scale or band cut is empty. -/
theorem state_eq_zero (h : ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty))
    (v : MovingCellCoefficients.State a c first N) : v = 0 := by
  have he : MovingCellSections.curry x v = 0 := by
    apply Lp.ext
    filter_upwards [MovingSectionSupport.curry_zero_off_fibreDomain x v,
      Lp.coeFn_zero ((MovingCellInternal.internal x.H N).E) 2
        (volume : Measure MovingCellCoefficients.Base)] with z hz hzero
    exact (hz (fun hd => h ⟨hd.1, hd.2.1⟩)).trans hzero.symm
  have hn := MovingSectionSupport.curry_norm x v
  rw [he, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

private theorem wave_zero_ae (n : ℕ) : x.F.wave n 0 =ᵐ[volume] 0 := by
  simpa only [zero_smul, RowTableSpectrum.sectors] using
    (RowTableSpectrum.sectors x).wave_smul n 0 (0 : x.H.E)

/-- The unique embedding of an inactive coefficient space. -/
def attachment {a : Cell} {first N : ℕ} (h : ¬(first ≤ a.scaleIndex ∧ a.band.Nonempty)) :
    Iso (MovingCellCoefficients.hilbert a c first N) x.H where
  toLinearMap := 0
  norm_map' v := by
    change ‖(0 : x.H.E)‖ = ‖v‖
    rw [state_eq_zero x h v]
    exact norm_zero.trans norm_zero.symm

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} (M : Body.Assignment f p)

/-- Supply the canonical row on inactive indices using its actual zero
coefficient Hilbert space. -/
def rowWithDigits {N : ℕ} (hN : 0 < N) (a : Cell)
    (h : ¬(M.first ≤ a.scaleIndex ∧ a.band.Nonempty)) : Row M a C τ where
  product := MovingCellSections.product x hN
  attach := attachment x h
  hardMeasure := MovingHardGeometry.hardMeasure c a
  fibreEmbedding := fun d P hz => (h ⟨hz.1, hz.2.1⟩).elim
  fill := fun _ _ => 0
  hard := fun _ _ _ _ => 0
  hardRotate := by intros; simp
  filling := by
    intro l i
    exact ae_of_all _ fun _ _ hne => (hne rfl).elim
  complementRead := fun d P hz _ => (h ⟨hz.1, hz.2.1⟩).elim
  support := fun l _ => (wave_zero_ae x l).mono fun _ hw σ hne => (hne (congrFun hw σ)).elim
  shiftedRow := by
    intro v hv
    change (0 : x.H.E) ∈ rowSpan x p a.scaleIndex true Set.univ
    exact subset_closure ((Submodule.span ℂ _).zero_mem)
  belowStart := fun _ hn => (hn rfl).elim
  physical := fun _ => ae_of_all _ fun _ hz => (h ⟨hz.1, hz.2.1⟩).elim

def row (a : Cell) (h : ¬(M.first ≤ a.scaleIndex ∧ a.band.Nonempty)) : Row M a C τ :=
  rowWithDigits x M (N := 1) (by decide) a h

@[simp] theorem rowWithDigits_apply_zero {N : ℕ} (hN : 0 < N) (a : Cell)
    (h : ¬(M.first ≤ a.scaleIndex ∧ a.band.Nonempty))
    (v : (rowWithDigits (C := C) (τ := τ) x M hN a h).product.H.E) :
    (rowWithDigits (C := C) (τ := τ) x M hN a h).attach v = 0 := rfl

@[simp] theorem row_apply_zero (a : Cell) (h : ¬(M.first ≤ a.scaleIndex ∧ a.band.Nonempty))
    (v : (row (C := C) (τ := τ) x M a h).product.H.E) :
    (row (C := C) (τ := τ) x M a h).attach v = 0 := rfl

end QG.Scalar.Binding.MovingInactiveRow
