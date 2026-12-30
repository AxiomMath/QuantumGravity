import QG.Scalar.Laboratory.Communication.Apertures.CoherentIntegrals
import QG.Scalar.Laboratory.Controls.StockState
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The coherent analysis isometry uses the same remainder on each
number column of the aperture. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.CoherentIsometry

open ScalarModel ScalarModel.Lab Recognition
open CoherentIntegrals
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

abbrev readingHilbert (H : Hilbert) (d : ℕ) : Hilbert where
  E := Lp H.E 2 (volume : Measure (Readings d))
  separable := by
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    infer_instance

/-- The positive square root of the total coherent Gram normalization. -/
def normalizer (d : ℕ) := Real.sqrt (Real.pi ^ d)

theorem normalizer_eq_rpow (d : ℕ) : normalizer d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [normalizer, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul Real.pi_pos.le]
  congr 1
  ring

private theorem normalizer_sq (d : ℕ) :
    (normalizer d : ℂ) ^ 2 = (Real.pi : ℂ) ^ d := by
  rw [← Complex.ofReal_pow, normalizer, Real.sq_sqrt (by positivity), Complex.ofReal_pow]

def columnValue {H : Hilbert} {d : ℕ} (a : Fin d → ℕ) (v : H.E) (z : Readings d) : H.E :=
  (conj (coefficient a z) / (normalizer d : ℂ)) • v

theorem columnValue_inner {H : Hilbert} {d : ℕ} (a b : Fin d → ℕ)
    (u v : H.E) (z : Readings d) :
    ⟪columnValue a u z, columnValue b v z⟫_ℂ =
      ⟪u, v⟫_ℂ * (coefficient a z * conj (coefficient b z)) / (Real.pi : ℂ) ^ d := by
  simp only [columnValue, inner_smul_left, inner_smul_right, map_div₀, Complex.conj_ofReal,
    starRingEnd_self_apply]
  rw [← normalizer_sq]
  ring

private theorem columnValue_memLp {H : Hilbert} {d : ℕ} (a : Fin d → ℕ) (v : H.E) :
    MemLp (columnValue a v) 2 volume := by
  have hCont : Continuous (columnValue a v) := by
    unfold columnValue Lab.coefficient radiusSq
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).2
  have h : Integrable (fun z : Readings d =>
      ⟪v, v⟫_ℂ * (coefficient a z * conj (coefficient a z)) / (Real.pi : ℂ) ^ d) :=
    ((coefficient_inner_integrable a a).const_mul _).div_const _
  have hNorm (z : Readings d) : ‖columnValue a v z‖ ^ 2 =
      (⟪v, v⟫_ℂ * (coefficient a z * conj (coefficient a z)) / (Real.pi : ℂ) ^ d).re := by
    rw [← columnValue_inner, inner_self_eq_norm_sq_to_K]
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hNorm]
  exact h.re

private def columnLp {H : Hilbert} {d : ℕ} (a : Fin d → ℕ) (v : H.E) :
    (readingHilbert H d).E :=
  (columnValue_memLp a v).toLp (columnValue a v)

private theorem columnLp_ae {H : Hilbert} {d : ℕ} (a : Fin d → ℕ) (v : H.E) :
    (columnLp a v : (readingHilbert H d).E) =ᵐ[volume] columnValue a v :=
  (columnValue_memLp a v).coeFn_toLp

private theorem columnLp_inner {H : Hilbert} {d : ℕ} (a b : Fin d → ℕ) (u v : H.E) :
    ⟪columnLp a u, columnLp b v⟫_ℂ = if a = b then ⟪u, v⟫_ℂ else 0 := by
  rw [L2.inner_def]
  have h : (fun z => ⟪columnLp a u z, columnLp b v z⟫_ℂ) =ᵐ[volume]
      fun z => ⟪u, v⟫_ℂ * (coefficient a z * conj (coefficient b z)) / (Real.pi : ℂ) ^ d := by
    filter_upwards [columnLp_ae a u, columnLp_ae b v] with z hu hv
    rw [hu, hv, columnValue_inner]
  rw [integral_congr_ae h, integral_div, integral_const_mul, coefficient_gram]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab, mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  · simp [hab]

private def columnIso {H : Hilbert} {d : ℕ} (a : Fin d → ℕ) : Iso H (readingHilbert H d) where
  toFun := columnLp a
  map_add' u v := by
    apply Lp.ext
    filter_upwards [columnLp_ae a (u + v), columnLp_ae a u, columnLp_ae a v,
      Lp.coeFn_add (columnLp a u) (columnLp a v)] with z huv hu hv hAdd
    change columnLp a (u + v) z = (columnLp a u + columnLp a v) z
    rw [huv, hAdd, Pi.add_apply, hu, hv, columnValue, smul_add]
    rfl
  map_smul' q v := by
    apply Lp.ext
    filter_upwards [columnLp_ae a (q • v), columnLp_ae a v, Lp.coeFn_smul q (columnLp a v)] with z hq hv hSmul
    change columnLp a (q • v) z = (q • columnLp a v) z
    rw [hq, hSmul, Pi.smul_apply, hv, columnValue, smul_comm]
    rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v]
    change RCLike.re ⟪columnLp a v, columnLp a v⟫_ℂ = _
    rw [columnLp_inner, ite_eq_left rfl]

private theorem columns_orthogonal (H : Hilbert) (d : ℕ) :
    OrthogonalFamily ℂ (fun _ : Fin d → ℕ => H.E) (columnIso (H := H) (d := d)) := by
  intro a b hab u v
  change ⟪columnLp a u, columnLp b v⟫_ℂ = 0
  rw [columnLp_inner, ite_eq_right hab]

variable {c : Constants} {x : Realized c} {w : Field x} {d : ℕ}

/-- Coherent analysis on the complete physical carrier, with its
occupation columns mapped into the same remainder-valued reading space. -/
def analysis (A : OscFrame w (Fin d)) : Iso x.H (readingHilbert A.rem d) :=
  (columns_orthogonal A.rem d).linearIsometry.comp
    (columnsHilbertSum A.toColumns).linearIsometryEquiv.toLinearIsometry

theorem analysis_apply {A : OscFrame w (Fin d)} (a : Fin d → ℕ) (v : A.rem.E) :
    analysis A (A.V a v) =ᵐ[volume] columnValue a v := by
  let U := (columnsHilbertSum A.toColumns).linearIsometryEquiv
  have hU : U (A.V a v) = lp.single 2 a v := by
    apply U.symm.injective
    rw [U.symm_apply_apply, (columnsHilbertSum A.toColumns).linearIsometryEquiv_symm_apply_single]
  change (columns_orthogonal A.rem d).linearIsometry (U (A.V a v)) =ᵐ[volume] _
  rw [hU, OrthogonalFamily.linearIsometry_apply_single]
  exact columnLp_ae a v

end QG.Scalar.Measurements.Laboratory.CoherentIsometry
