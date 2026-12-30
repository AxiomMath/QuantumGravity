import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeAffine
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeNormalization
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCubePlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesWeighted

/-! The derivative bound supplies the physical plane and operator series. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

/-- The factor in front of the product cosine weights after an affine
change of coordinates and physical mode normalization. -/
def relativeEntry_wickShell_normalizedDerivativeCost {d : ℕ} (w : Fin d → ℝ) (M : ℝ) : ℝ :=
  (24 : ℝ)^d * ((∏ j, max 1 ((w j)^2)) * M) * ∏ j, Real.sqrt (w j)

theorem relativeEntry_wickShell_normalizedDerivativeDecay {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (o w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (o j) (o j+w j)) → ‖J.jet a x‖ ≤ M)
    (n : Fin d → ℕ) :
    ‖relativeEntry_wickShell_normalizedCoeff w (f ∘ relativeEntry_wickShellCubeChart o w) n‖ ≤
      relativeEntry_wickShell_normalizedDerivativeCost w M *
        ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let g := f ∘ relativeEntry_wickShellCubeChart o w
  have hRoot : 0 ≤ ∏ j, Real.sqrt (w j) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  refine (relativeEntry_wickShell_normalizedCoeff_bound w hw g n).trans ?_
  refine (mul_le_mul_of_nonneg_right (relativeEntry_wickShell_affineDecay J o w hw hM hJ n)
    hRoot).trans_eq ?_
  rw [relativeEntry_wickShell_normalizedDerivativeCost]
  ring

/-- Integrating the normalized expansion uses the contact-plane measure,
including spectators and spin. The chart is only read on the support of
the integrable wave factor. -/
theorem relativeEntry_wickShell_derivativeCubePlane {d m : ℕ} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (o w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (o j) (o j+w j)) → ‖J.jet a x‖ ≤ M)
    (χ : RegularWickShellCoordinates m → (Fin d → ℝ)) (hχ : Measurable χ)
    (v : RegularWickShellCoordinates m → ℂ)
    (hv : Integrable v (relativeEntry_wickShellMeasure m))
    (hPatch : ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      v p ≠ 0 → ∀ j, χ p j ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : Fin d → ℕ => ∫ p,
      relativeEntry_wickShell_normalizedCoeff w (f ∘ relativeEntry_wickShellCubeChart o w) n *
        (relativeEntry_wickShell_normalizedMode w n (χ p) * v p)
      ∂relativeEntry_wickShellMeasure m)
      (∫ p, f (relativeEntry_wickShellCubeChart o w (χ p)) * v p
        ∂relativeEntry_wickShellMeasure m) := by
  let g := f ∘ relativeEntry_wickShellCubeChart o w
  let Jg := relativeEntry_wickShell_affineDerivatives J o w
  have hg : Continuous g := by
    have h := Jg.continuous (fun _ => 0)
    rw [Jg.zero] at h
    exact h
  have h := relativeEntry_wickShellSeries_cubePlane g hg
    (relativeEntry_wickShell_affineDecay J o w hw hM hJ) χ hχ v hv hPatch
  apply h.congr_fun
  intro n
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only
    rw [← mul_assoc, relativeEntry_wickShell_normalizedTerm w hw, mul_assoc]

/-- With uniform outer mode suprema and a fixed middle cap, the physical
derivative bound supplies the summable majorant for both averaged
operator tails on each original occupation block. -/
theorem relativeEntry_wickShell_derivativeOrderedTail {d m cap : ℕ}
    {H : Hilbert} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (o w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (o j) (o j+w j)) → ‖J.jet a x‖ ≤ M)
    (E Sq : Spectrum H) (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (B : (Fin d → ℕ) → Op H) (Mf Mh : ℝ)
    (hB : ∀ n, ‖B n‖ ≤ relativeEntry_wickShellSeriesCost m cap Mf Mh)
    (s : Finset (Fin d → ℕ)) :
    let c := relativeEntry_wickShell_normalizedCoeff w (f ∘ relativeEntry_wickShellCubeChart o w)
    let row (n : Fin d → ℕ) := c n • B n + (c n • B n).adjoint
    let average := fun T => relativeEntry_countOrderedAverages E Sq wE wSq T hψ
    let W := relativeEntry_wickShell_normalizedDerivativeCost w M *
      (Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) * ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|))
    ‖average (∑' n, row n) - ∑ n ∈ s, average (row n)‖ ≤
      (∫ t, ‖ψ t‖)^2 *
        (2 * W * (∑' n : {n : Fin d → ℕ // n ∉ s},
          ∏ j, relativeEntry_wickShellCosineWeight (n.val j))) := by
  intro c row average W
  let P := relativeEntry_wickShell_normalizedDerivativeCost w M
  let Q := Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) *
    ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|)
  let p (n : Fin d → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hMode (n : Fin d → ℕ) : ‖B n‖ ≤ Q :=
    (hB n).trans (relativeEntry_wickShellSeriesCost_le m cap Mf Mh)
  have hCoef (n : Fin d → ℕ) : ‖c n‖ ≤ P * p n :=
    relativeEntry_wickShell_normalizedDerivativeDecay J o w hw hM hJ n
  have hTerm (n : Fin d → ℕ) : ‖c n‖ * ‖B n‖ ≤ W * p n := by
    calc
      _ ≤ P * p n * Q := mul_le_mul (hCoef n) (hMode n) (norm_nonneg _)
        ((norm_nonneg (c n)).trans (hCoef n))
      _ = W * p n := by change _ = (P * Q) * p n; ring
  exact relativeEntry_wickShellSeries_orderedTail E Sq wE wSq hψ B c p
    (relativeEntry_wickShellCosineProduct_summable d) W hTerm s

end QG.Scalar.Fields
