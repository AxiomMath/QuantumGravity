import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableBlocks
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! Compression of a bounded table block to the actual fixed range.
The projection may mix different prices inside the row's closed window. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace ComplexOrder
open QG.Canonical.BindingRanges (scale)

namespace QG.Scalar.Binding.CompressedPriceBlock

variable {H : Hilbert} (A : Spectrum H) (E : Op H) (hE : Body.project E)

include hE in
private theorem range_closed : IsClosed ((E.toLinearMap.range : Submodule ℂ H.E) : Set H.E) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range hE.2

/-- One closed orthogonal range with its inherited Hilbert structure. -/
abbrev carrier : Hilbert := RowTableSpectrum.closedSubmoduleHilbert E.toLinearMap.range (range_closed E hE)

private instance carrierComplete : CompleteSpace (carrier E hE).E := (carrier E hE).complete

private theorem fixes (v : (carrier E hE).E) : E (v : H.E) = v := by
  obtain ⟨u, hu⟩ := v.property
  have hu' : E u = (v : H.E) := hu
  rw [← hu']
  exact congrArg (fun T : Op H => T u) hE.2

/-- The action of the projected bounded block. -/
def operator (T : Op H) : Op (carrier E hE) :=
  ((E * T).codRestrict E.toLinearMap.range (fun u => ⟨T u, rfl⟩)).comp E.toLinearMap.range.subtypeL

theorem operator_apply (T : Op H) (v : (carrier E hE).E) :
    (operator E hE T v : H.E) = E (T (v : H.E)) :=
  rfl

/-- Orthogonal compression preserves self-adjointness of a bounded operator. -/
theorem operator_adjoint {T : Op H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (operator E hE T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  change ⟪E (T (v : H.E)), (w : H.E)⟫_ℂ = ⟪(v : H.E), E (T (w : H.E))⟫_ℂ
  calc
    ⟪E (T (v : H.E)), (w : H.E)⟫_ℂ = ⟪T (v : H.E), E (w : H.E)⟫_ℂ :=
      hE.1.isSymmetric _ _
    _ = ⟪(v : H.E), T (w : H.E)⟫_ℂ := by
      rw [fixes E hE w]
      exact hT.isSymmetric _ _
    _ = ⟪(v : H.E), E (T (w : H.E))⟫_ℂ := by
      have hh := hE.1.isSymmetric (v : H.E) (T (w : H.E))
      exact (congrArg (fun z : H.E => ⟪z, T (w : H.E)⟫_ℂ) (fixes E hE v)).symm.trans hh

theorem block_selfAdjoint {m : ℕ} (hm : 1024 ≤ m) :
    IsSelfAdjoint (A.bounded (RowTableBlocks.blockSymbol m)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', boundedAdj A (RowTableBlocks.blockSymbol_bb hm)]
  congr 1
  ext e
  by_cases he : e ∈ RowTableBlocks.window m <;> simp [RowTableBlocks.blockSymbol, freq, he]

private theorem block_support {m : ℕ}
    (hwin : A.P (RowTableBlocks.window m) * E = E) (v : (carrier E hE).E) :
    ∀ᵐ e ∂A.law (v : H.E), e ∈ RowTableBlocks.window m := by
  let W := RowTableBlocks.window m
  have hW : MeasurableSet W := RowTableBlocks.measurableSet_window m
  have hv : A.P W (v : H.E) = v := by
    have h := congrArg (fun T : Op H => T (v : H.E)) hwin
    simpa only [mul_apply_eq_comp, fixes E hE v] using h
  let := A.finite (v : H.E)
  have hmass := measureReal_add_measureReal_compl (μ := A.law (v : H.E)) hW
  rw [A.mass _ _ hW, hv, lawMass A] at hmass
  exact ae_iff.mpr ((measureReal_eq_zero_iff (μ := A.law (v : H.E)) (s := Wᶜ)).mp
    (by linarith only [hmass]))

private theorem expectation {m : ℕ} (hm : 1024 ≤ m) (v : (carrier E hE).E) :
    (⟪v, operator E hE (A.bounded (RowTableBlocks.blockSymbol m)) v⟫_ℂ).re =
      ∫ e, (RowTableBlocks.window m).indicator id e ∂A.law (v : H.E) := by
  change (⟪(v : H.E), E (A.bounded (RowTableBlocks.blockSymbol m) (v : H.E))⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left, show E.adjoint = E from hE.1.star_eq,
    fixes E hE v, boundedDiag A (RowTableBlocks.blockSymbol_bb hm)]
  have hsym : RowTableBlocks.blockSymbol m =
      fun e => Complex.ofReal ((RowTableBlocks.window m).indicator id e) := by
    ext e
    by_cases he : e ∈ RowTableBlocks.window m <;> simp [RowTableBlocks.blockSymbol, freq, he]
  rw [hsym, integral_complex_ofReal, Complex.ofReal_re]

/-- Both signed order bounds survive compression to a subspace of vectors
supported inside the block window. -/
theorem block_order {m : ℕ} (hm : 1024 ≤ m)
    (hwin : A.P (RowTableBlocks.window m) * E = E) :
    let T := operator E hE (A.bounded (RowTableBlocks.blockSymbol m))
    algebraMap ℝ (Op (carrier E hE)) (scale m - 8*(scale m)^(3/4:ℝ)) ≤ T ∧
      T ≤ algebraMap ℝ (Op (carrier E hE)) (4*scale m) := by
  let l := scale m - 8*(scale m)^(3/4:ℝ)
  let r := 4 * scale m
  let T := operator E hE (A.bounded (RowTableBlocks.blockSymbol m))
  have hT := operator_adjoint E hE (block_selfAdjoint A hm)
  let W := RowTableBlocks.window m
  let d : ℝ → ℝ := W.indicator id
  have hW := RowTableBlocks.measurableSet_window m
  have hd : Measurable d := measurable_id.indicator hW
  obtain ⟨C, _hC, hbound⟩ := bbBound (RowTableBlocks.blockSymbol_bb hm)
  have hdBound (e : ℝ) : ‖d e‖ ≤ C := by
    have he : ‖d e‖ = ‖RowTableBlocks.blockSymbol m e‖ := by
      by_cases he : e ∈ W
      · simp [d, W, RowTableBlocks.blockSymbol, freq, he]
      · simp [d, W, RowTableBlocks.blockSymbol, he]
    rw [he]
    exact hbound e
  have hquad (v : (carrier E hE).E) :
      l * ‖v‖^2 ≤ (⟪v, T v⟫_ℂ).re ∧ (⟪v, T v⟫_ℂ).re ≤ r * ‖v‖^2 := by
    let μ := A.law (v : H.E)
    let := A.finite (v : H.E)
    have he := block_support A E hE hwin v
    have hi : Integrable d μ := Integrable.of_bound hd.aestronglyMeasurable _ (ae_of_all _ hdBound)
    have hpoint : ∀ᵐ e ∂μ, l ≤ d e ∧ d e ≤ r := by
      filter_upwards [he] with e he
      change e ∈ W at he
      change l ≤ W.indicator id e ∧ W.indicator id e ≤ r
      rw [Set.indicator_of_mem he, id_eq]
      exact he
    have hlo := integral_mono_ae (integrable_const l) hi (hpoint.mono fun _ e => e.1)
    have hhi := integral_mono_ae hi (integrable_const r) (hpoint.mono fun _ e => e.2)
    rw [integral_const, smul_eq_mul, mul_comm, lawMass A] at hlo hhi
    change l * ‖(v : H.E)‖^2 ≤ ∫ e, d e ∂μ at hlo
    change (∫ e, d e ∂μ) ≤ r * ‖(v : H.E)‖^2 at hhi
    change l * ‖v‖^2 ≤
      (⟪v, operator E hE (A.bounded (RowTableBlocks.blockSymbol m)) v⟫_ℂ).re ∧
      (⟪v, operator E hE (A.bounded (RowTableBlocks.blockSymbol m)) v⟫_ℂ).re ≤ r * ‖v‖^2
    rw [expectation A E hE hm v]
    exact ⟨hlo, hhi⟩
  have hscalar (s : ℝ) (v : (carrier E hE).E) :
      (⟪v, (algebraMap ℝ (Op (carrier E hE)) s) v⟫_ℂ).re = s * ‖v‖ ^ 2 := by
    change (⟪v, s • v⟫_ℂ).re = _
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hswap (u v : (carrier E hE).E) : (⟪u,v⟫_ℂ).re = (⟪v,u⟫_ℂ).re := by
    simpa only [Complex.conj_re] using (congrArg Complex.re (inner_conj_symm u v)).symm
  constructor
  · apply ContinuousLinearMap.le_def.mpr
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨hT.sub (IsSelfAdjoint.algebraMap (Op (carrier E hE)) (star_trivial _)), fun v => ?_⟩
    change 0 ≤ (⟪T v - (algebraMap ℝ (Op (carrier E hE)) l) v, v⟫_ℂ).re
    rw [inner_sub_left, Complex.sub_re, hswap (T v) v,
      hswap ((algebraMap ℝ (Op (carrier E hE)) l) v) v, hscalar]
    exact sub_nonneg.mpr (hquad v).1
  · apply ContinuousLinearMap.le_def.mpr
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨(IsSelfAdjoint.algebraMap (Op (carrier E hE)) (star_trivial _)).sub hT, fun v => ?_⟩
    change 0 ≤ (⟪(algebraMap ℝ (Op (carrier E hE)) r) v - T v, v⟫_ℂ).re
    rw [inner_sub_left, Complex.sub_re, hswap (T v) v,
      hswap ((algebraMap ℝ (Op (carrier E hE)) r) v) v, hscalar]
    exact sub_nonneg.mpr (hquad v).2

/-- The block spectrum of the orthogonal compression of the bounded table. -/
def spectrum {m : ℕ} (hm : 1024 ≤ m) : Spectrum (carrier E hE) :=
  BoundedBlockSpectrum.boundedSpectrum
    (operator E hE (A.bounded (RowTableBlocks.blockSymbol m)))
    (operator_adjoint E hE (block_selfAdjoint A hm))

theorem spectrum_window {m : ℕ} (hm : 1024 ≤ m)
    (hwin : A.P (RowTableBlocks.window m) * E = E) :
    (spectrum A E hE hm).P (RowTableBlocks.window m) = 1 :=
  BoundedBlockSpectrum.boundedSpectrum_cut_Icc _ _ (block_order A E hE hm hwin).1
    (block_order A E hE hm hwin).2

theorem spectrum_operator {m : ℕ} (hm : 1024 ≤ m) :
    (spectrum A E hE hm).operator = everywhere (operator E hE (A.bounded (RowTableBlocks.blockSymbol m))) :=
  BoundedBlockSpectrum.boundedSpectrum_operator _ _

end QG.Scalar.Binding.CompressedPriceBlock
