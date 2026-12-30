import QG.Scalar.Dynamics.Einstein.MarkedWords.SquareCounts

/-! Annular half-count bounds on a full squared-energy window. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

/-- The annular half-counts on the total-energy window sum against the
full squared-energy cap, including any legs outside the clipped observable. -/
theorem opening_square_bessel {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ)
    (hℓ : ∀ n, 1 ≤ ℓ n) {ħ D R : ℝ} (hħ : 0 < ħ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (s : Finset ℕ)
    (hAnn : ∀ n ∈ s, wickVertexDyadic_annulus ((2 : ℝ)^(d+n)) (ℓ n) ⊆ {k | ‖k‖ ≤ 2})
    (v : H.E) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let e (n : ℕ) := ħ/(24*r n*ℓ n)
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    let P := Sq.P (Iic (2*R))
    ∑ n ∈ s, (e n ^ 2 / ℓ n) *
      ‖wickVertexDyadic_clippedCountWeight S ħ (r n) (ℓ n) D (P v)‖^2 ≤ 288*(2*R)*‖v‖^2 := by
  intro r e Sq P
  let C := clippedSquare ħ
  let E := clippedSquareSpectrum S ħ
  let B := min (2*ħ*D) (2*R)
  let J := E.bounded (closingColourHalfEnergySymbol (2*ħ*D))
  let G := E.bounded (closingColourHalfEnergySymbol B)
  have hValue (m : ℕ) (k : Shell m) : C.value m k ≤ (relativeEntry_countSquareEnergy ħ).value m k := by
    change (∑ i, clippedSquareLeg ħ (k i)) ≤ ∑ i, (ħ * ‖k i‖)^2
    apply Finset.sum_le_sum
    intro i _
    unfold clippedSquareLeg
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hJG : J (P v) = G (P v) := by
    apply S.ext
    intro m
    filter_upwards [C.spectral_bounded S (closingColourHalfEnergySymbol_borel (2*ħ*D)) m (P v),
      C.spectral_bounded S (closingColourHalfEnergySymbol_borel B) m (P v),
      (relativeEntry_countSquareEnergy ħ).spectral_event S (Iic (2*R)) measurableSet_Iic m v]
      with k hJ hG hP
    change S.wave m (J (P v)) k = closingColourHalfEnergySymbol (2*ħ*D) (C.value m k) •
      S.wave m (P v) k at hJ
    change S.wave m (G (P v)) k = closingColourHalfEnergySymbol B (C.value m k) •
      S.wave m (P v) k at hG
    change S.wave m (P v) k = if (relativeEntry_countSquareEnergy ħ).value m k ∈ Iic (2*R) then
      S.wave m v k else 0 at hP
    rw [hJ, hG, hP]
    by_cases hk : (relativeEntry_countSquareEnergy ħ).value m k ∈ Iic (2*R)
    · have hCap : C.value m k ≤ 2*R := (hValue m k).trans hk
      have hMin : min (C.value m k) B = min (C.value m k) (2*ħ*D) := by
        dsimp only [B]
        rw [← min_assoc, min_eq_left ((min_le_left _ _).trans hCap)]
      simp only [closingColourHalfEnergySymbol, hMin]
    · simp only [ite_eq_right hk, smul_zero]
  have hR₀ : 0 ≤ 2*R := by positivity
  have hG : ‖G‖ ≤ Real.sqrt (2*R) := by
    refine boundedNorm E (closingColourHalfEnergySymbol_borel B) (Real.sqrt_nonneg _) fun x => ?_
    rw [closingColourHalfEnergySymbol, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le hR₀ ((min_le_right x B).trans (min_le_right _ _)))
  have hPv : ‖P v‖ ≤ ‖v‖ := (fromSpectral Sq).contract measurableSet_Iic v
  have hGv : ‖G (P v)‖ ≤ Real.sqrt (2*R) * ‖v‖ :=
    (G.le_opNorm (P v)).trans (mul_le_mul hG hPv (norm_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ 288 * ‖J (P v)‖^2 := clipped_count_bessel S d ℓ hℓ hħ hD s hAnn (P v)
    _ = 288 * ‖G (P v)‖^2 := by rw [hJG]
    _ ≤ 288 * (Real.sqrt (2*R) * ‖v‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGv 2) (by norm_num)
    _ = _ := by rw [mul_pow, Real.sq_sqrt hR₀]; ring

end QG.Scalar.Dynamics.Einstein
