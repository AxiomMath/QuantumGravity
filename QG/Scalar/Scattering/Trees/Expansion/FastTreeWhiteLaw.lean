import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhite

/-! Parity, scaling and measurability of the screened white shear row. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private screenCoordinate_positiveScale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane
open private rarePlane_continuous rarePlane_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem fastTreeScreen_scalar_iff {x b : Component} {p : Space3}
    (h : screenCoordinate x p b ≠ 0) : x = sc ↔ b = sc := by
  rcases x with x | ⟨⟩ <;> rcases b with b | ⟨⟩
  · simp [sc]
  · exact (h rfl).elim
  · exact (h rfl).elim
  · rfl

private theorem fastTreeWhite_even (c : Constants) (s : Spins 3) (z : Space3 × Space3)
    (hz : ∀ i, planeTriple z i ≠ 0) (h : fastTreeWhite c s z ≠ 0) :
    ((if s 0 = sc then 1 else 0 : ℕ) + (if s 1 = sc then 1 else 0) +
      (if s 2 = sc then 1 else 0)) % 2 = 0 := by
  by_contra hOdd
  have hzero (k : Shell 3) (hk : ∀ i, k i ≠ 0) : fastShear_uncut c k s = 0 := by
    by_contra hn
    exact hOdd (fastShear_uncut_even c k hk s hn)
  exact h (by simp [fastTreeWhite, hzero _ hz,
    hzero (-planeTriple z) (fun i => neg_ne_zero.mpr (hz i))])

/-- The three screens preserve the scalar parity of the white shear. -/
theorem fastTreeShear_even (c : Constants) (x y d : Component) (z : Space3 × Space3)
    (hz : ∀ i, planeTriple z i ≠ 0) (h : fastTreeShear c x y d z ≠ 0) :
    ((if x = sc then 1 else 0 : ℕ) + (if y = sc then 1 else 0) +
      (if d = sc then 1 else 0)) % 2 = 0 := by
  unfold fastTreeShear at h
  obtain ⟨s, hs⟩ : ∃ s : Spins 3, fastTreeWhite c s z * screenCoordinate x z.1 (s 0) *
      screenCoordinate y z.2 (s 1) * screenCoordinate d (z.1 + z.2) (s 2) ≠ 0 := by
    by_contra! hzero
    exact right_ne_zero_of_mul h (Finset.sum_eq_zero fun s _ => hzero s)
  have hd := fastTreeScreen_scalar_iff (right_ne_zero_of_mul hs)
  have hy := fastTreeScreen_scalar_iff (right_ne_zero_of_mul (left_ne_zero_of_mul hs))
  have hx := fastTreeScreen_scalar_iff
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs)))
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
  simpa only [← hx, ← hy, ← hd] using fastTreeWhite_even c s z hz hW

private theorem fastTreeWhite_scale (c : Constants) (s : Spins 3) {a : ℝ} (ha : 0 < a)
    (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0) :
    (Real.sqrt a : ℂ) * fastTreeWhite c s (a • z) = fastTreeWhite c s z := by
  have hPlane : planeTriple (a • z) = a • planeTriple z := rarePlane_smul a z
  have hConj : (Real.sqrt a : ℂ) * conj (fastShear_uncut c (a • planeTriple z) s) =
      conj (fastShear_uncut c (planeTriple z) s) := by
    simpa only [map_mul, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) (fastShear_uncut_scale c ha (planeTriple z) hz s)
  have hNeg := fastShear_uncut_scale c ha (-planeTriple z)
    (fun i => neg_ne_zero.mpr (hz i)) s
  unfold fastTreeWhite
  rw [hPlane, ← smul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_div_assoc,
    mul_add, hConj, hNeg]

theorem fastTreeShear_scale (c : Constants) (x y d : Component) {a : ℝ} (ha : 0 < a)
    (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0) :
    (Real.sqrt a : ℂ) * fastTreeShear c x y d (a • z) = fastTreeShear c x y d z := by
  unfold fastTreeShear
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, screenCoordinate_positiveScale _ _ ha,
    ← mul_assoc, fastTreeWhite_scale c s ha z hz]

theorem fastTreeShear_measurable (c : Constants) (x y d : Component) :
    Measurable (fastTreeShear c x y d) := by
  have hWhite (s : Spins 3) : Measurable (fastTreeWhite c s) := by
    unfold fastTreeWhite
    have h := fastShear_uncut_measurable c s
    have hPlus := Complex.continuous_conj.measurable.comp (h.comp rarePlane_continuous.measurable)
    have hMinus := h.comp rarePlane_continuous.measurable.neg
    exact ((((hPlus.add hMinus).div_const 2).mul_const _).mul_const _).mul_const _
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun s _ => ?_)
  exact (((hWhite s).mul ((measurable_screenCoordinate x (s 0)).comp measurable_fst)).mul
    ((measurable_screenCoordinate y (s 1)).comp measurable_snd)).mul
    ((measurable_screenCoordinate d (s 2)).comp (measurable_fst.add measurable_snd))

end QG.Scalar.Scattering
