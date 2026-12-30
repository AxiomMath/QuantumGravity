import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

/-! The common half-threshold radial list on the physical terminal distance
interval, its phase-volume budget and its rejected L² mass. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexOrder ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Witness QG.Recognition

namespace QG.Scalar.Evaporation.TerminalRadialWindow

open QG.Scalar.Binding.PressureHardExterior
open private compact_gram_of_rows rows_aestronglyMeasurable exists_compact_eigenbasis
  nonneg_of_eigenbasis from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

abbrev radialHilbert : Hilbert where
  E := Radial
  separable := by
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    infer_instance

/-- The exact radial concentration operator `χ B* 1_s B χ`. -/
def concentration (C : Taper) (s : Set ℝ) (hs : MeasurableSet s) : Op radialHilbert :=
  (read C s hs).adjoint.comp (read C s hs)

theorem integral_row_norm_sq (C : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s < ∞) :
    Integrable (fun d => ‖row C s d‖ ^ 2) ∧
      (∫ d, ‖row C s d‖ ^ 2) =
        (volume s).toReal * ((∫ k, (C.χ k) ^ 2) / (2 * Real.pi)) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  simp_rw [row_norm_sq]
  refine ⟨(integrable_indicator_iff hs).mpr (integrable_const _), ?_⟩
  rw [integral_indicator_const _ hs]
  rfl

private theorem concentration_ray (C : Taper) (s : Set ℝ) (hs : MeasurableSet s)
    (v : Radial) : Complex.re ⟪v, concentration C s hs v⟫_ℂ = ‖read C s hs v‖ ^ 2 := by
  change Complex.re ⟪v, (read C s hs).adjoint (read C s hs v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- A single spectrum and a single cutoff work for every column in the
given distance window. The cutoff includes eigenvalues equal to one half. -/
theorem exists_halfThreshold (C : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s < ∞) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
      (∀ i, concentration C s hs (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ 1 / 2 ≤ w i) ∧
      (keep.card : ℝ) ≤ (volume s).toReal * ((∫ k, (C.χ k) ^ 2) / Real.pi) ∧
      ∀ v : Radial, ‖v - truncate b keep v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖read C s hs v‖ ^ 2) := by
  let A := read C s hs
  let G := concentration C s hs
  have hA := read_row C s hs
  have hRow := integral_row_norm_sq C hs hf
  have hG : G.IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self A
  have hCompact : IsCompactOperator G := compact_gram_of_rows (H := radialHilbert) A _ hA
    (rows_aestronglyMeasurable (H := radialHilbert) A _ hA) hRow.1
  obtain ⟨ι, b, w, hEigen⟩ := exists_compact_eigenbasis G hG.isSelfAdjoint hCompact
  have hw (i : ι) : w i = ‖A (b i)‖ ^ 2 := by
    have h := concentration_ray C s hs (b i)
    change Complex.re ⟪b i, G (b i)⟫_ℂ = _ at h
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
    simpa only [one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re] using h
  have hw₀ (i : ι) : 0 ≤ w i := hw i ▸ sq_nonneg _
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [hw]
    have h := A.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one, mul_one] at h
    exact pow_le_one₀ (norm_nonneg _) (h.trans (read_norm_le C s hs))
  obtain ⟨hSum, hTrace⟩ := phase_volume_trace_of_rows (H := radialHilbert) A _ hA hRow.1 b
  obtain ⟨keep, hkeep, hCard⟩ := threshold_mode_count w hw₀
    (hSum.congr fun i => (hw i).symm) (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨ι, b, keep, w, hEigen, hkeep, ?_, ?_⟩
  · simp_rw [hw] at hCard
    apply hCard.trans
    calc
      _ ≤ (∫ d, ‖row C s d‖ ^ 2) / (1 / 2) :=
        div_le_div_of_nonneg_right hTrace (by norm_num)
      _ = _ := by rw [hRow.2]; ring
  let P := truncate b keep
  have hOn i : P (b i) = if i ∈ keep then b i else 0 := by
    change truncate b keep (b i) = _
    rw [truncateApply]
    simp [orthonormal_iff_ite.mp b.orthonormal]
  have hPsa : IsSelfAdjoint P := by
    change (truncate b keep).adjoint = truncate b keep
    simp only [truncate, map_sum, InnerProductSpace.adjoint_rankOne]
  let Q : Op radialHilbert := 1 - P
  have hOne : IsSelfAdjoint (1 : Op radialHilbert) := by
    change star (1 : Op radialHilbert) = 1
    exact star_one _
  have hQsa : IsSelfAdjoint Q := hOne.sub hPsa
  have hQ i : Q (b i) = if i ∈ keep then 0 else b i := by
    by_cases hi : i ∈ keep <;> simp [Q, hOn, hi]
  let D : Op radialHilbert := 1 - G - (1/2 : ℝ) • (Q * Q)
  have hRight : IsSelfAdjoint ((1 / 2 : ℝ) • (Q * Q)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (show IsSelfAdjoint (((1 / 2 : ℝ) : ℂ)) from Complex.conj_ofReal _).smul (by
      change star (Q * Q) = _
      rw [star_mul, hQsa.star_eq])
  have hD : IsSelfAdjoint D := (hOne.sub hG.isSelfAdjoint).sub hRight
  let d (i : ι) : ℝ := if i ∈ keep then 1 - w i else 1 / 2 - w i
  have hd i : 0 ≤ d i := by
    by_cases hi : i ∈ keep
    · simpa only [d, ite_eq_left hi] using sub_nonneg.mpr (hw₁ i)
    · simpa only [d, ite_eq_right hi] using sub_nonneg.mpr (le_of_not_ge (mt (hkeep i).mpr hi))
  have hDiag i : D (b i) = (d i : ℂ) • b i := by
    by_cases hi : i ∈ keep
    · simp [D, d, hi, mul_apply_eq_comp, hQ, hEigen, sub_smul]
    · change b i - G (b i) - (1 / 2 : ℝ) • Q (Q (b i)) = (d i : ℂ) • b i
      rw [hEigen, hQ, ite_eq_right hi, hQ, ite_eq_right hi,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      dsimp only [d]
      rw [ite_eq_right hi]
      nth_rw 1 [← one_smul ℂ (b i)]
      rw [← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have hDpos := (ContinuousLinearMap.nonneg_iff_isPositive).mp
    (nonneg_of_eigenbasis b D hD d hd hDiag)
  intro v
  have h := hDpos.re_inner_nonneg_right v
  change 0 ≤ Complex.re ⟪v, v - G v - (1 / 2 : ℝ) • Q (Q v)⟫_ℂ at h
  have hQq : Complex.re ⟪v, Q (Q v)⟫_ℂ = ‖Q v‖ ^ 2 := by
    have hAdj := Q.adjoint_inner_right v (Q v)
    rw [hQsa.adjoint_eq] at hAdj
    rw [hAdj]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [inner_sub_right, inner_sub_right, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right, Complex.sub_re, Complex.sub_re, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_ofReal_mul] at h
  have hNorm : Complex.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hRay := concentration_ray C s hs v
  change Complex.re ⟪v, G v⟫_ℂ = _ at hRay
  rw [hNorm, hRay, hQq] at h
  change ‖Q v‖ ^ 2 ≤ _
  linarith

/-- For spectra inside the taper's unit band the defect bound is exactly
the measured out-of-window tail, multiplied by two. -/
theorem exists_halfThreshold_of_tail (C : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s < ∞) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
      (∀ i, concentration C s hs (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ 1 / 2 ≤ w i) ∧
      (keep.card : ℝ) ≤ (volume s).toReal * ((∫ k, (C.χ k) ^ 2) / Real.pi) ∧
      ∀ v : Radial, weighted C v =ᵐ[volume] v →
        ‖v - truncate b keep v‖ ^ 2 ≤ 2 * ∫ d in sᶜ, ‖Bplus (weighted C v) d‖ ^ 2 := by
  obtain ⟨ι, b, keep, w, hEigen, hkeep, hRank, hErr⟩ := exists_halfThreshold C hs hf
  refine ⟨ι, b, keep, w, hEigen, hkeep, hRank, fun v hBand => ?_⟩
  rw [← tail_energy_eq C s hs v hBand]
  exact hErr v

end QG.Scalar.Evaporation.TerminalRadialWindow
