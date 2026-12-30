import QG.Scalar.Fields.Returns.Gap.RareReturnGapAnnular
import QG.Scalar.Fields.Returns.Gap.RareReturnGapScaling

/-! A canonical gap opening vector at a single physical kick date. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapShell_kernel_measurable from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private tensorScalarSector tensorScalarValue tensorScalarSector_perm tensorScalarValue_memLp
  pairMomenta_preserving tensorFibre from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

private theorem gapOpening_lab_mem (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) {f : Amp}
    (hf : Amplitude f) (hs : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)
    (i j : Axis) :
    MemLp (fun z => rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) f z i j) 2 volume := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (L/r) (show (1 : ℝ) < 2 by norm_num)
  have hN' : L/r ≤ cutDyad D.first N :=
    hN.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N D.first))
  obtain ⟨C, _, hB⟩ := rareReturn_gapShell_kernel_weighted c
  have hMem (n : ℕ) :
      MemLp (fun z => rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (gapShell_kernel_measurable c cut D n hf i j)).mpr
    simpa only [mul_zero, Real.rpow_zero, one_mul] using (hB cut D n 0 le_rfl hf i j).1
  exact (memLp_finsetSum (Finset.range N) fun n _ => hMem n).ae_eq
    (Filter.EventuallyEq.symm (rareReturn_gapOpening_annular_sum cut D c hL hr hR hs N hN' i j))

private theorem gapOpening_mem (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) {f : Amp}
    (hf : Amplitude f) (hs : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    (i j : Axis) :
    MemLp (fun z => rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f z i j) 2 volume := by
  let F (z : Space3 × Space3) :=
    rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (dilate L f) z i j
  let _ : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hLab : ∀ᵐ k ∂volume, dilate L f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
      with k hk hval
    have hne : f (L • k) sc ≠ 0 := fun h => hval (by simp [dilate, h])
    have hk' := hk hne
    rw [norm_smul, Real.norm_of_nonneg hL.le] at hk'
    exact ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.1),
      (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.2)⟩
  have hF : MemLp F 2 volume := gapOpening_lab_mem c cut D hL hr hR (dilate_valid hL hf) hLab i j
  have hScale : MemLp (fun z : Space3 × Space3 => F (L⁻¹ • z)) 2 volume := by
    change MemLp (F ∘ fun z : Space3 × Space3 => L⁻¹ • z) 2 volume
    apply MemLp.comp_of_map _ (measurable_const_smul L⁻¹).aemeasurable
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne')]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  refine (hScale.const_mul ((L ^ 2 : ℝ) : ℂ)⁻¹).ae_eq (ae_of_all _ fun z => ?_)
  change ((L ^ 2 : ℝ) : ℂ)⁻¹ * F (L⁻¹ • z) = _
  rw [show F (L⁻¹ • z) = _ from rareReturn_gapOpening_single_scale c cut D hL f (L⁻¹ • z) i j,
    smul_smul, mul_inv_cancel₀ hL.ne', one_smul, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hL.ne'))]

private theorem gapTensorFibre_screen (c : Constants) (cut : ShearCut) (D : RareGapCut) (L : ℝ)
    (f : Amp) (z : Space3 × Space3) :
    Screen z.1 (tensorFibre (rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f) z) := by
  by_cases hk : z.1 = 0
  · have hz : tensorFibre (rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f) z = 0 := by
      funext a
      rcases a with ⟨i, j⟩ | a <;>
        simp [tensorFibre, rareReturn_openingPairKernel, rarePairPrefactor, hk]
    rw [hz]
    exact screen_zero _
  let l := z.1 + z.2
  let s := ‖z.1‖ + ‖z.2‖ + ‖l‖
  let δ := rareSplitGap z
  let d := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
    Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖)
  let b := ((-c.kappa * Real.sqrt c.hbar / d : ℝ) : ℂ) *
    ((rareGapFilter cut D L z : ℂ) * ((1/(δ : ℂ) - 1/(s : ℂ)) * f l sc)) /
      (Real.sqrt 2 : ℂ)
  let R (a : Component) : ℂ := match a with
    | .inl (i, j) => TTproject z.1 (Matrix.of fun x y => l x * l y) i j
    | .inr _ => 0
  have he : tensorFibre (rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f) z = b • R := by
    funext a
    rcases a with ⟨i, j⟩ | a
    · simp only [tensorFibre, rareReturn_openingPairKernel, rarePairPrefactor, Pi.zero_apply,
        Complex.ofReal_zero, zero_mul, zero_add, b, d, δ, rareSplitGap, s, l, R, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, div_eq_mul_inv]
      ring
    · simp [tensorFibre, R]
  rw [he]
  exact screen_smul b (rankOne_projected_screen z.1 l hk)

/-- The selected cutoff determines a pure pair on the completed carrier for
a single fixed annular input. The scalar component has annular support
Lebesgue almost everywhere and each amplitude component is square-integrable. -/
theorem rareReturn_exists_gap_opening {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
    ∃ v : H.E, (S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) f) ∧
      ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 := by
  let K := rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f
  apply single_sector S (f := tensorScalarSector K)
  refine ⟨fun s => ?_, fun σ => ae_of_all _ fun k s => tensorScalarSector_perm _ σ k s,
    ae_of_all _ fun k s t => ?_⟩
  · exact (tensorScalarValue_memLp (gapOpening_mem c cut D hL hr hR hf hs) (s 0) (s 1)).comp_measurePreserving
      pairMomenta_preserving
  · by_cases ht : t = 0
    · subst t
      rcases h : s 1 with ⟨i, j⟩ | a
      · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
      · have he : (fun b => tensorScalarSector K k (Function.update s 0 b)) = tensorFibre K (k 0, k 1) := by
          funext b
          rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
        rw [he]
        exact gapTensorFibre_screen c cut D L f _
    · rw [Fin.eq_one_of_ne_zero _ ht]
      rcases h : s 0 with ⟨i, j⟩ | a
      · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
      · have he : (fun b => tensorScalarSector K k (Function.update s 1 b)) = tensorFibre K (k 1, k 0) := by
          funext b
          rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
        rw [he]
        exact gapTensorFibre_screen c cut D L f _

end QG.Scalar.Fields
