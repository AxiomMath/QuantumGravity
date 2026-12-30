import QG.Scalar.Fields.Returns.Closing.RareReturnClosingColourSource
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearInstallation
import QG.Scalar.Fields.Returns.Gap.RareReturnShearPairInstallation

/-! The actual two-kick input waves in laboratory coordinates. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private cappedOpeningEnergy_graph from QG.Scalar.Fields.Returns.Closing.RareReturnFiniteOpeningCommutator
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn

variable {H : Hilbert} {c : Constants}

/-- The return input keeps both edges of the same annulus for every signed wait. -/
theorem rareReturn_matchedClosing_signedInput {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    {r R : ℝ} (hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) (T : ℝ) :
    let g := -freeFlight T f
    Amplitude g ∧ ScalarOnly g ∧
      ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
  refine ⟨amplitude_neg (freeFlight_valid T hf), ?_, ?_⟩
  · filter_upwards [hs] with k hk i j
    simp [freeFlight, hk i j]
  · filter_upwards [hAnn] with k hk hne
    exact hk fun hz => hne (by simp [freeFlight, hz])

/-- Normalize the original amplified single, in the same carrier, and
read the scalar coordinate in the original momentum L² space. -/
theorem rareReturn_matchedClosing_singleInput (S : Sectors H) (c : Constants)
    {L r R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) {f : Amp}
    (hf : Amplitude f) (hs : ScalarOnly f)
    (hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {aL : H.E} (haL : S.wave 1 aL =ᵐ[volume] rareSingleSector (L • dilate L f))
    (haL₀ : ∀ n, n ≠ 1 → S.wave n aL =ᵐ[volume] 0) :
    let a := (L : ℂ)⁻¹ • aL
    let g := dilate L f
    let F := ((dilate_valid hL hf).1 sc).toLp (g · sc)
    (L : ℂ) • a = aL ∧
    (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) ∧
    isScalarSingleWave (S.wave 1 a) ∧
    (∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc (r/L) (R/L)) ∧
    (∃ aE, Graph ((S.fock c.hbar).energy.operator) a aE) ∧
    (∀ᵐ x ∂volume, F x ≠ 0 → ‖x‖ ≤ R/L) ∧
    (S.wave 1 a =ᵐ[volume] fun k s => if s = (fun _ => sc) then F (k 0) else 0) := by
  intro a g F
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have ha : S.wave 1 a =ᵐ[volume] rareSingleSector g := by
    filter_upwards [S.wave_smul 1 (L : ℂ)⁻¹ aL, haL] with k hk hkL
    funext s
    rw [show S.wave 1 a k = _ from hk, Pi.smul_apply, hkL]
    simp [rareSingleSector, g, Complex.real_smul, inv_mul_cancel_left₀ hLC]
  have ha₀ (n : ℕ) (hn : n ≠ 1) : S.wave n a =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul n (L : ℂ)⁻¹ aL, haL₀ n hn] with k hk hzero
    rw [show S.wave n a k = _ from hk, Pi.smul_apply, hzero, Pi.zero_apply, smul_zero]
  have hG : ScalarOnly g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
      with k hk i j
    simp [g, dilate, hk i j]
  have hEval := Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 1 => (volume : Measure Space3)) 0
  have hLab : ∀ᵐ k ∂volume, g k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L :=
    (gapFirstColumn_lab_annular hL hAnn).mono fun k hk hne =>
      hk fun hh => hne ((mul_eq_zero.mp (by
        simpa [g, Complex.real_smul] using hh)).resolve_left hLC)
  have hF : F =ᵐ[volume] (g · sc) := MemLp.coeFn_toLp _
  have hScalar : isScalarSingleWave (S.wave 1 a) := by
    filter_upwards [ha, hEval.ae hG] with k hk hkg s hs'
    rw [hk]
    rcases h : s 0 with ⟨i,j⟩ | ⟨⟩
    · change g (k 0) (s 0) = 0
      rw [h]
      exact hkg i j
    · exact (hs' h).elim
  have hWave : S.wave 1 a =ᵐ[volume] fun k s =>
      if s = (fun _ => sc) then F (k 0) else 0 := by
    filter_upwards [ha, hScalar, hEval.ae hF] with k hk hks hkF
    funext s
    by_cases he : s = (fun _ => sc)
    · simp [he, hk, hkF, rareSingleSector]
    · have hne : s 0 ≠ sc := fun he₀ => he (funext fun i => Fin.fin_one_eq_zero i ▸ he₀)
      simp [he, hks s hne]
  have hSupport : ∀ᵐ k ∂volume, S.wave 1 a k ≠ 0 → ‖k 0‖ ∈ Icc (r/L) (R/L) := by
    filter_upwards [hWave, hEval.ae hF, hEval.ae hLab] with k hk hkF hl hne
    exact hl fun hz => hne (by ext s; simp [hk, hkF, hz])
  refine ⟨by simp [a, smul_smul, hLC], ha₀, hScalar, hSupport, ?_, ?_, hWave⟩
  · refine ⟨_, cappedOpeningEnergy_graph S c (B := c.hbar*(R/L))
      (mul_nonneg c.quantum.le (div_nonneg hR hL.le)) a ?_⟩
    intro n
    by_cases hn : n = 1
    · subst n
      filter_upwards [hSupport] with k hk hE
      by_contra hnz
      rw [freeTotal_one] at hE
      exact hE.not_ge (mul_le_mul_of_nonneg_left (hk hnz).2 c.quantum.le)
    · exact (ha₀ n hn).mono fun _ hk _ => hk
  · filter_upwards [hF,hLab] with k hk hl hn
    exact (hl (hk ▸ hn)).2

/-- At scale one the actual Stone column has the shear wave of the
amplified laboratory amplitude. The inverse dilation is applied later,
to the finite-strength comparison. -/
theorem rareReturn_matchedClosing_shearInput (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L r R : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    (hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    {q : H.E}
    (hq : Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S B).operator
      S.vac q) :
    let g := L • dilate L f
    let b := (((-1 / c.hbar : ℝ) : ℂ) * Complex.I) • q
    (∀ᵐ k ∂volume, g k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) ∧
    (S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter A.cut 1) 0 g) ∧
    ∀ n, n ≠ 2 → S.wave n b =ᵐ[volume] 0 := by
  intro g b
  have hsG : ScalarOnly g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
      with k hk i j
    simp [g, dilate, hk i j]
  have hg : (1 : ℝ) • dilate 1 g = g := by
    funext k i
    simp [dilate]
  have hq' : Graph (((A.form (shift ((1 : ℝ) • dilate 1 g))).quadraticPart).stoneSpectrum
      S B).operator S.vac q := hg.symm ▸ hq
  have h := rareReturn_bare_opening_wave A S B one_pos (line_valid (dilate_valid hL hf) L) hsG hq'
  have hsc (v : H.E) : (S.scaling 1).symm v = v := by
    apply (S.scaling 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_one]
  refine ⟨gapFirstColumn_lab_annular hL hAnn, ?_⟩
  simpa only [hsc, b, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one] using h

end QG.Scalar.Fields
