import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveWeights

/-! Square-energy Bessel bounds for clipped annular half-counts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private wickVertexDyadic_overlapSymbol_sq_le from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicOverlapNorm

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem clipped_count_scalar {b a x cap limit : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hCap : 0 ≤ cap) (hxCap : x ≤ cap) (haLimit : a ≤ limit)
    (hBound : b * a ≤ 288 * x) :
    wickVertexDyadic_overlapSymbol b (a, x) * closingColourHalfEnergySymbol cap x =
      (Real.sqrt b : ℂ) * wickVertexDyadic_annularWeightSymbol limit a := by
  have hNum : 0 ≤ b * a := mul_nonneg hb ha
  have hRatio : 0 ≤ b * a / x := div_nonneg hNum hx
  have hRatioUpper : b * a / x ≤ 288 := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · exact (div_le_iff₀ h).mpr hBound
  have hMul : b * a / x * x = b * a := by
    by_cases h : x = 0
    · have hZero : b * a = 0 := le_antisymm (by simpa only [h, mul_zero] using hBound) hNum
      simp [h, hZero]
    · exact div_mul_cancel₀ _ h
  have hHalf : max 0 (min x cap) = x := (max_eq_right (le_min hx hCap)).trans (min_eq_left hxCap)
  simp only [wickVertexDyadic_overlapSymbol, wickVertexDyadic_annularWeightSymbol,
    closingColourHalfEnergySymbol, max_eq_right hRatio, min_eq_right hRatioUpper,
    hHalf, max_eq_right ha, min_eq_right haLimit, ← Complex.ofReal_mul]
  rw [← Real.sqrt_mul hRatio, ← Real.sqrt_mul hb, hMul]

/-- The annular square prices sum against the clipped square energy on the original total-energy window. -/
theorem clipped_count_bessel {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ)
    (hℓ : ∀ n, 1 ≤ ℓ n) {ħ D : ℝ} (hħ : 0 < ħ) (hD : 0 ≤ D) (s : Finset ℕ)
    (hAnn : ∀ n ∈ s, wickVertexDyadic_annulus ((2:ℝ)^(d+n)) (ℓ n) ⊆ {k | ‖k‖ ≤ 2})
    (v : H.E) :
    let r (n : ℕ) := (2:ℝ)^(d+n)
    let e (n : ℕ) := ħ/(24*r n*ℓ n)
    let J := (clippedSquareSpectrum S ħ).bounded (closingColourHalfEnergySymbol (2*ħ*D))
    ∑ n ∈ s, (e n ^ 2 / ℓ n)*‖wickVertexDyadic_clippedCountWeight S ħ (r n) (ℓ n) D v‖^2 ≤
      288 * ‖J v‖^2 := by
  intro r e J
  let ann (n : ℕ) := wickVertexDyadic_annulus (r n) (ℓ n)
  let N (n : ℕ) := relativeEntry_countBandNumber (ann n) (wickVertexDyadic_annulus_measurable _ _)
  let E := clippedSquare ħ
  let Q := (S.fock ħ).energy.P (Iic D)
  let b (n : ℕ) := e n ^ 2 / ℓ n
  let g (n : ℕ) := wickVertexDyadic_overlapSymbol (b n)
  let A (n : ℕ) := wickVertexDyadic_countAndCharge (r n) (ℓ n) E
  let W (n : ℕ) := wickVertexDyadic_clippedCountWeight S ħ (r n) (ℓ n) D
  let χ (n : ℕ) := wickVertexDyadic_annularWeightSymbol (D / e n)
  have hℓPos (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have he (n : ℕ) : 0 < e n := by dsimp only [e, r]; positivity [hℓPos n]
  have hb (n : ℕ) : 0 ≤ b n := div_nonneg (sq_nonneg _) (hℓPos n).le
  have hFloor {n : ℕ} {k : Space3} (hk : k ∈ ann n) : e n ≤ ħ * ‖k‖ := by
    rw [show e n = ħ * (1 / (24*r n*ℓ n)) from (mul_one_div ..).symm]
    exact mul_le_mul_of_nonneg_left hk.1 hħ.le
  have hCount (m : ℕ) (k : Shell m) (n : ℕ) : 0 ≤ (N n).value m k := by
    change 0 ≤ ∑ i : Fin m, if k i ∈ ann n then (1 : ℝ) else 0
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  have hOverlap (m : ℕ) (k : Shell m) :
      ∑ n ∈ s, b n * (N n).value m k ≤ 288 * E.value m k := by
    change (∑ n ∈ s, b n * ∑ i : Fin m, if k i ∈ ann n then (1 : ℝ) else 0) ≤
      288 * ∑ i : Fin m, clippedSquareLeg ħ (k i)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ n ∈ s, clippedSquareLeg ħ (k i) * (if k i ∈ ann n then 1 / ℓ n else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        by_cases hk : k i ∈ ann n
        · simp only [ite_eq_left hk, mul_one, b, clippedSquareLeg,
            ite_eq_left (show ‖k i‖ ≤ 2 from hAnn n hn hk)]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (he n).le (hFloor hk) 2) (hℓPos n).le
        · simp only [ite_eq_right hk, mul_zero, le_refl]
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm (288 : ℝ)]
        exact mul_le_mul_of_nonneg_left (wickVertexDyadic_annulus_overlap d ℓ hℓPos s (k i))
          (by unfold clippedSquareLeg; split <;> positivity)
  have hPoint (m : ℕ) (k : Shell m) : ∑ n ∈ s, ‖g n ((A n).value m k)‖^2 ≤ 288 := by
    have hx : 0 ≤ E.value m k := clippedSquare_nonneg ħ k
    calc
      _ ≤ ∑ n ∈ s, b n * (N n).value m k / E.value m k :=
        Finset.sum_le_sum fun n _ => wickVertexDyadic_overlapSymbol_sq_le _ _
          (div_nonneg (mul_nonneg (hb n) (hCount m k n)) hx)
      _ ≤ _ := by
        rw [← Finset.sum_div]
        rcases hx.eq_or_lt with h | h
        · rw [← h, div_zero]
          norm_num
        · exact (div_le_iff₀ h).mpr (hOverlap m k)
  have hWave (m : ℕ) (u : H.E) : ∀ᵐ k ∂volume,
      S.wave m (Q u) k = if (freeTotal ħ k).1 ≤ D then S.wave m u k else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) m u
  have hFactor (n : ℕ) (hn : n ∈ s) :
      ((A n).spectral S).bounded (g n) (Q (J v)) = (Real.sqrt (b n) : ℂ) • W n v := by
    apply S.ext
    intro m
    have hW := (N n).spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel (D/e n)) m (Q v)
    change S.wave m (W n v) =ᵐ[volume] fun k => χ n ((N n).value m k) • S.wave m (Q v) k at hW
    filter_upwards [(A n).spectral_bounded S (wickVertexDyadic_overlapSymbol_borel (b n)) m (Q (J v)),
      hW, E.spectral_bounded S (closingColourHalfEnergySymbol_borel (2*ħ*D)) m v,
      S.wave_smul m (Real.sqrt (b n) : ℂ) (W n v), hWave m (J v), hWave m v]
      with k hA hW hJ hS hQJ hQv
    change S.wave m (J v) k = closingColourHalfEnergySymbol (2*ħ*D) (E.value m k) • S.wave m v k at hJ
    change S.wave m ((Real.sqrt (b n) : ℂ) • W n v) k =
      (Real.sqrt (b n) : ℂ) • S.wave m (W n v) k at hS
    rw [hA, hS, hW, hQJ, hQv]
    by_cases hk : (freeTotal ħ k).1 ≤ D
    · have hNative : (N n).value m k ≤ D / e n := (le_div_iff₀ (he n)).mpr (by
        rw [mul_comm]
        exact (relativeEntry_countBand_energy hħ.le (wickVertexDyadic_annulus_measurable (r n) (ℓ n))
          (fun _ h => hFloor h) k).trans hk)
      have hCap : E.value m k ≤ 2*ħ*D := (clippedSquare_le hħ.le k).trans
        (mul_le_mul_of_nonneg_left hk (by positivity))
      have hTerm : b n * (N n).value m k ≤ 288 * E.value m k :=
        (Finset.single_le_sum (fun i _ => mul_nonneg (hb i) (hCount m k i)) hn).trans (hOverlap m k)
      have hScalar := clipped_count_scalar (hb n) (hCount m k n) (clippedSquare_nonneg ħ k)
        (by positivity : 0 ≤ 2*ħ*D) hCap hNative hTerm
      simp only [ite_eq_left hk, hJ, smul_smul]
      exact congrArg (fun a : ℂ => a • S.wave m v k) hScalar
    · simp only [ite_eq_right hk, smul_zero]
  have hBessel := wickVertexDyadic_fockBessel S s A
    (fun n => wickVertexDyadic_overlapSymbol_borel (b n)) hPoint (Q (J v))
  calc
    _ = ∑ n ∈ s, ‖((A n).spectral S).bounded (g n) (Q (J v))‖^2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hFactor n hn, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hb n)]
    _ ≤ 288 * ‖Q (J v)‖^2 := hBessel
    _ ≤ 288 * ‖J v‖^2 := by
      have hQContract : ‖Q (J v)‖ ≤ ‖J v‖ :=
        (fromSpectral (S.fock ħ).energy).contract measurableSet_Iic (J v)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQContract 2) (by norm_num)

end QG.Scalar.Fields
