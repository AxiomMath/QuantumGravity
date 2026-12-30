import QG.Spectral.Continuous
import QG.Recognition.ScalarLaws

/-! Spectral sign and vanishing after excluding the relevant bands and endpoints. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private boundedSmul bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- Orthogonality to the positive bands and endpoint gives a nonpositive
first moment. After excluding the negative endpoint, a nonnegative cubic
defect forces the multiplier to vanish on the vector. -/
theorem stationSpectralSign {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    (ht : ∀ t, ((f t).re : ℂ) = f t ∧ |(f t).re| ≤ 1)
    (x : H.E)
    (hBand : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ y, E.P {t | c ≤ (f t).re ∧ (f t).re ≤ 1 - c} y = y → ⟪y, x⟫_ℂ = 0)
    (hPlus : ∀ y, E.bounded f y = y → ⟪y, x⟫_ℂ = 0) :
    let S := E.bounded f
    (⟪x, S x⟫_ℂ).re ≤ 0 ∧
      ((∀ y, S y = -y → ⟪y, x⟫_ℂ = 0) →
        0 ≤ (⟪x, S x - S (S (S x))⟫_ℂ).re → S x = 0) := by
  intro S
  let μ := E.law x
  let : IsFiniteMeasure μ := E.finite x
  let u (t : X) : ℝ := (f t).re
  have hu : Measurable u := Complex.continuous_re.measurable.comp hf.1
  have hNull (A : Set X) (hA : MeasurableSet A) (hO : ⟪E.P A x, x⟫_ℂ = 0) : μ A = 0 := by
    apply (lawZero E hA x).mpr
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact ((fromSpectral E).toEvents.self hA x).trans
      (((fromSpectral E).toEvents.flip hA x x).symm.trans hO)
  let level (a : ℝ) : Set X := {t | u t = a}
  have hLevel (a : ℝ) : MeasurableSet (level a) := hu (measurableSet_singleton a)
  have hEigen (a : ℝ) : S (E.P (level a) x) = (a : ℂ) • E.P (level a) x := by
    have he : f =ᵐ[E.law (E.P (level a) x)] (fun _ => (a : ℂ)) := by
      rw [projLaw E (hLevel a)]
      exact (ae_restrict_mem (hLevel a)).mono fun t ht' => (ht t).1.symm.trans
        (congrArg Complex.ofReal (show u t = a from ht'))
    change E.bounded f (E.P (level a) x) = _
    rw [boundedCongr E hf (bbConst _) he]
    rw [show (fun _ : X => (a : ℂ)) = (a : ℂ) • (1 : X → ℂ) from by funext t; simp,
      boundedSmul E _ bbOne, boundedOne]
  have hOne : μ (level 1) = 0 := by
    apply hNull _ (hLevel 1)
    apply hPlus
    simpa only [Complex.ofReal_one, one_smul] using hEigen 1
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let A (n : ℕ) : Set X := {t | c n ≤ u t ∧ u t ≤ 1 - c n}
  have hBandNull (n : ℕ) : μ (A n) = 0 := by
    have hA : MeasurableSet (A n) :=
      (measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const)
    apply hNull _ hA
    have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
    have hc1 (n : ℕ) : c n ≤ 1 := by
      dsimp [c]
      exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    apply hBand (c n) (hc n) (hc1 n)
    change (E.P (A n) * E.P (A n)) x = E.P (A n) x
    rw [← E.inter _ _ hA hA, Set.inter_self]
  have hNonpos : ∀ᵐ t ∂μ, u t ≤ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ (measure_union_null (measure_iUnion_null hBandNull) hOne)
    intro t ht'
    have hPos : 0 < u t := lt_of_not_ge ht'
    have hLe : u t ≤ 1 := (abs_le.mp (ht t).2).2
    rcases hLe.lt_or_eq with hLt | hEq
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hPos (sub_pos.2 hLt))
      have hn' : c n < min (u t) (1 - u t) := hn
      exact Or.inl (Set.mem_iUnion.mpr ⟨n, (lt_min_iff.mp hn').1.le,
        by linarith [(lt_min_iff.mp hn').2]⟩)
    · exact Or.inr hEq
  have hDiag {g : X → ℂ} (hg : IsBoundedBorel g) :
      (⟪x, E.bounded g x⟫_ℂ).re = ∫ t, (g t).re ∂μ := by
    rw [boundedDiag E hg]
    exact (integral_re (𝕜 := ℂ) (bbInt μ hg)).symm
  refine ⟨?_, ?_⟩
  · change (⟪x, E.bounded f x⟫_ℂ).re ≤ 0
    rw [hDiag hf]
    exact integral_nonpos_of_ae hNonpos
  intro hMinus hMoment
  have hNegOne : μ (level (-1)) = 0 := by
    apply hNull _ (hLevel (-1))
    apply hMinus
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hEigen (-1)
  have hNoNegOne : ∀ᵐ t ∂μ, u t ≠ -1 := by simpa only [ae_iff, not_not] using hNegOne
  let g := f - f * (f * f)
  let d (t : X) : ℝ := u t - u t ^ 3
  have hg : IsBoundedBorel g := bbSub hf (bbMul hf (bbMul hf hf))
  have hG (t : X) : (g t).re = d t := by
    have he : g t = (d t : ℂ) := by
      change f t - f t * (f t * f t) = ((u t - u t ^ 3 : ℝ) : ℂ)
      rw [show f t = (u t : ℂ) from (ht t).1.symm]
      push_cast
      ring
    exact (congrArg Complex.re he).trans (Complex.ofReal_re _)
  have hd (t : X) : d t = u t * (1 - u t ^ 2) := by dsimp [d]; ring
  have hDInt : Integrable d μ := by
    have he := (RCLike.reCLM (K := ℂ)).integrable_comp (bbInt μ hg)
    change Integrable (fun t => (g t).re) μ at he
    simpa only [hG] using he
  have hProduct : ∀ᵐ t ∂μ, 0 < 1 - u t ^ 2 := by
    filter_upwards [hNonpos, hNoNegOne] with t ht' hNe
    have hL : -1 < u t := lt_of_le_of_ne (abs_le.mp (ht t).2).1 (Ne.symm hNe)
    nlinarith only [mul_pos (show 0 < 1 - u t by linarith) (show 0 < 1 + u t by linarith)]
  have hNegD : 0 ≤ᵐ[μ] (fun t => -d t) := by
    filter_upwards [hNonpos, hProduct] with t ht' hprod
    change 0 ≤ -d t
    rw [hd]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht' hprod.le)
  have hIntegral : 0 ≤ ∫ t, d t ∂μ := by
    have he : S x - S (S (S x)) = E.bounded g x := by
      change E.bounded f x - E.bounded f (E.bounded f (E.bounded f x)) = _
      rw [boundedMul E hf hf x, boundedMul E hf (bbMul hf hf) x,
        show g = f - f * (f * f) from rfl, boundedSub E hf (bbMul hf (bbMul hf hf))]
    simpa only [he, hDiag hg, hG] using hMoment
  have hZero : (fun t => -d t) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hNegD hDInt.neg).mp
      (le_antisymm (by rw [integral_neg]; exact neg_nonpos.mpr hIntegral) (integral_nonneg_of_ae hNegD))
  have hAE : f =ᵐ[μ] 0 := by
    filter_upwards [hZero, hProduct] with t hZ hPos
    have hzt : d t = 0 := neg_eq_zero.mp hZ
    have heu : u t = 0 := (mul_eq_zero.mp ((hd t).symm.trans hzt)).resolve_right hPos.ne'
    exact ((ht t).1.symm.trans (congrArg Complex.ofReal heu)).trans Complex.ofReal_zero
  change E.bounded f x = 0
  refine (boundedCongr E hf (bbConst 0) hAE).trans ?_
  change E.bounded (0 : X → ℂ) x = 0
  simpa only [zero_smul] using boundedSmul E 0 bbOne x

end QG.Scalar.Measurements.Stations
