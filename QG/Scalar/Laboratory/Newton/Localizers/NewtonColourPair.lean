import QG.Spectral.Compact
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Comparison of colour evolutions using pairings on a common compression. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Spectral

set_option autoImplicit false

/-- Agreement of the crossed generator pairings on nearby vectors controls
the distance of the two Stone orbits at either sign of time. -/
theorem newton_colour_pair {H : Hilbert} {G F : Spectrum H} {U V : ℝ → Unitary H H}
    (hU : Stone G U) (hV : Stone F V) {v u w : H.E}
    (hu : Graph G.operator v u) (hw : Graph F.operator v w)
    {M δ : ℝ} (huN : ‖u‖ ≤ M) (hwN : ‖w‖ ≤ M) (hδ : 0 ≤ δ) (t : ℝ)
    (h : ∀ s ∈ uIcc 0 t, ∃ a b y z,
      ‖U s v - a‖ ≤ δ ∧ ‖V s v - b‖ ≤ δ ∧
      Graph G.operator b y ∧ Graph F.operator a z ∧
      ‖y‖ ≤ M ∧ ‖z‖ ≤ M ∧ ⟪a, y⟫_ℂ = ⟪z, b⟫_ℂ) :
    ‖U t v - V t v‖ ^ 2 ≤ 8 * M * δ * |t| := by
  let pairing (s : ℝ) := (⟪U s v, V s v⟫_ℂ).re
  let defect (s : ℝ) := ⟪U s u, V s v⟫_ℂ - ⟪U s v, V s w⟫_ℂ
  have hPair (s : ℝ) : HasDerivAt pairing (-Complex.I * defect s).re s := by
    have hComplex : HasDerivAt (fun r : ℝ => ⟪U r v, V r v⟫_ℂ)
        (-Complex.I * defect s) s := by
      convert ((stoneAlong hU hu s).2).inner ℂ (stoneAlong hV hw s).2 using 1
      simp only [defect, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hComplex
  have hM := (norm_nonneg u).trans huN
  have hDefect (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖defect s‖ ≤ 4 * M * δ := by
    obtain ⟨a, b, y, z, ha, hb, hy, hz, hyN, hzN, hAgree⟩ := h s hs
    have hG := symmetricPair (realSymmetric G (f := id) measurable_id)
      (stoneAlong hU hu s).1 hy
    have hF := symmetricPair (realSymmetric F (f := id) measurable_id)
      hz (stoneAlong hV hw s).1
    have hExpand : defect s =
        ⟪U s u - z, V s v - b⟫_ℂ + ⟪U s v - a, y - V s w⟫_ℂ := by
      simp only [defect, inner_sub_left, inner_sub_right, hG, hF, hAgree]
      ring
    have hg : ‖U s u - z‖ ≤ M + M :=
      (norm_sub_le _ _).trans (add_le_add (by rwa [(U s).norm_map]) hzN)
    have hf : ‖y - V s w‖ ≤ M + M :=
      (norm_sub_le _ _).trans (add_le_add hyN (by rwa [(V s).norm_map]))
    calc
      ‖defect s‖ ≤ ‖U s u - z‖ * ‖V s v - b‖ + ‖U s v - a‖ * ‖y - V s w‖ := by
        rw [hExpand]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (M + M) * δ + δ * (M + M) :=
        add_le_add (mul_le_mul hg hb (norm_nonneg _) (add_nonneg hM hM))
          (mul_le_mul ha hf (norm_nonneg _) hδ)
      _ = 4 * M * δ := by ring
  have hRate (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖(-Complex.I * defect s).re‖ ≤ 4 * M * δ := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using hDefect s hs
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hPair s).hasDerivWithinAt) hRate left_mem_uIcc right_mem_uIcc
  have hPairZero : pairing 0 = ‖v‖ ^ 2 := by
    dsimp only [pairing]
    rw [hU.1, hV.1]
    change (⟪G.bounded (Recognition.wave 0) v, F.bounded (Recognition.wave 0) v⟫_ℂ).re =
      ‖v‖ ^ 2
    simp only [waveZero, boundedOne]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have hDistance : ‖U t v - V t v‖ ^ 2 = 2 * (pairing 0 - pairing t) := by
    rw [norm_sub_sq (𝕜 := ℂ), (U t).norm_map, (V t).norm_map, hPairZero]
    change ‖v‖ ^ 2 - 2 * pairing t + ‖v‖ ^ 2 = _
    ring
  have hAbs : |pairing t - pairing 0| ≤ 4 * M * δ * |t| := by
    simpa only [Real.norm_eq_abs, sub_zero] using hMean
  calc
    ‖U t v - V t v‖ ^ 2 = 2 * (pairing 0 - pairing t) := hDistance
    _ ≤ 2 * (4 * M * δ * |t|) := by linarith only [(abs_le.mp hAbs).1]
    _ = 8 * M * δ * |t| := by ring

end QG.Scalar.Laboratory
