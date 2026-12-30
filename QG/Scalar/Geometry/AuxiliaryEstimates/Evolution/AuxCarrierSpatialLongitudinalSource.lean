import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinal

/-! The transverse source for the longitudinal velocity equation, in
ordinary envelope derivatives, with the flat trace kept explicit. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

set_option maxHeartbeats 4500000

/-- The order-one principal terms are precisely the flat transverse
trace. Every remaining principal coefficient vanishes at zero. -/
theorem reducedLongitudinalSource_eq_transverseFlat_add (c : Constants)
    (z : ReducedComponent → ℝ) (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) :
    reducedLongitudinalSource c z j w m =
      (∑ a ∈ Finset.univ.erase (2 : Axis), m a a.succ) +
      (∑ a ∈ Finset.univ.erase (2 : Axis), ∑ b, reducedPrincipalPerturbation z a b * m a b) +
      (∑ a ∈ Finset.univ.erase (2 : Axis),
        reducedPrincipalPerturbation z 2 a.succ * m a ((2 : Axis).succ)) +
      ∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k) := by
  have hdiag (a : Axis) : (∑ b, reducedPrincipal z a b * m a b) =
      m a a.succ + ∑ b, reducedPrincipalPerturbation z a b * m a b := by
    simp only [reducedPrincipalPerturbation, sub_mul, Finset.sum_sub_distrib, reducedPrincipal_zero]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hcross (a : Axis) (ha : a ∈ Finset.univ.erase (2 : Axis)) :
      reducedPrincipal z 2 a.succ = reducedPrincipalPerturbation z 2 a.succ := by
    have hne : a ≠ 2 := (Finset.mem_erase.mp ha).1
    simp only [reducedPrincipalPerturbation, reducedPrincipal_zero, Fin.succ_inj, hne, ↓reduceIte, sub_zero]
  unfold reducedLongitudinalSource
  rw [Finset.sum_congr rfl (fun a _ => hdiag a), Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun a ha => congrArg (· * m a ((2 : Axis).succ)) (hcross a ha))]

private theorem abs_sum_le_card_mul {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (L : ℝ) (h : ∀ i ∈ S, |f i| ≤ L) :
    |∑ i ∈ S, f i| ≤ (S.card : ℝ) * L := by
  calc
    _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, L := Finset.sum_le_sum h
    _ = _ := by simp

/-- For one ordinary derivative of the true transverse source, use the
order-ten configuration jet on the flat trace, the small configuration
factor on the other principal terms, and one first rate derivative on
the quadratic term. The result is uniform in each component and slice. -/
theorem exists_abs_deriv_reducedLongitudinalSource_le (c : Constants) :
    ∃ δ K₀ : ℝ, 0 < δ ∧ 0 ≤ K₀ ∧ ∀ G : ℝ, 0 ≤ G →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ReducedComponent) (r : ℝ)
      (z : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
      (m : ℝ → Axis → Index → ℝ) (zd : ReducedComponent → ℝ)
      (wd : ReducedRate → ℝ) (md : Axis → Index → ℝ)
      {μ L : ℝ},
      0 ≤ μ → μ ≤ 1 → 1 ≤ L → ‖z r‖ < δ →
      ‖z r‖ ≤ L * μ ^ 2 → ‖zd‖ ≤ L * μ ^ 2 →
      HasDerivAt z zd r →
      (∀ k, HasDerivAt (fun y => w y k) (wd k) r) →
      (∀ a b, HasDerivAt (fun y => m y a b) (md a b) r) →
      (∀ k, |w r k| ≤ G * μ) → (∀ k, |wd k| ≤ L * μ) →
      (∀ a b, a ≠ 2 → |m r a b| ≤ L * μ) →
      (∀ a b, a ≠ 2 → |md a b| ≤ L * μ) →
      (∀ a, a ≠ 2 → |md a a.succ| ≤ L * μ ^ 2) →
      ∃ d, HasDerivAt (fun y => reducedLongitudinalSource c (z y) j (w y) (m y)) d r ∧
        |d| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_meanCoefficient_prices c
  refine ⟨δ,K,hδ,hK,?_⟩
  intro G hG
  let U := (Finset.univ.erase (2 : Axis))
  let C := (U.card : ℝ) + (U.card : ℝ) * (Fintype.card Index + 1) * (2 * K) +
      (Fintype.card ReducedRate : ℝ) ^ 2 * (K * G ^ 2 + 2 * K * G)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro j r z w m zd wd md μ L hμ hμ₁ hL hSmall hZ hZd hz hw hm hW hWd hM hMd hFlat
  let A (a : Axis) (b : Index) := fun q => reducedPrincipalPerturbation q a b
  let B (i k : ReducedRate) := fun q => reducedQuadratic c q j i k
  let ad a b := fderiv ℝ (A a b) (z r) zd
  let bd i k := fderiv ℝ (B i k) (z r) zd
  have hAc a b := hCoeff (z r) hSmall (.inl (a,b))
  have hBc i k := hCoeff (z r) hSmall (.inr (j,i,k))
  have hAd a b : HasDerivAt (fun y => A a b (z y)) (ad a b) r :=
    ((hAc a b).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hz
  have hBd i k : HasDerivAt (fun y => B i k (z y)) (bd i k) r :=
    ((hBc i k).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hz
  have hAz a b : |A a b (z r)| ≤ K * (L * μ ^ 2) := by
    have h := (hAc a b).2.2.2.2
    simp only [meanCoefficient,reducedPrincipalPerturbation,sub_self,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hZ hK)
  have hBz i k : |B i k (z r)| ≤ K := (hBc i k).2.1
  have hAdb a b : |ad a b| ≤ K * (L * μ ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (A a b) (z r)).le_opNorm zd).trans
      (mul_le_mul (hAc a b).2.2.1 hZd (norm_nonneg _) hK)
  have hBdb i k : |bd i k| ≤ K * (L * μ ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (B i k) (z r)).le_opNorm zd).trans
      (mul_le_mul (hBc i k).2.2.1 hZd (norm_nonneg _) hK)
  let X := L ^ 2 * μ ^ 2
  have hLμsq : L * μ ^ 2 ≤ X := by
    dsimp [X]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)]) (sq_nonneg _)
  have hAterm a b a' b' (ha' : a' ≠ 2) :
      |ad a b * m r a' b' + A a b (z r) * md a' b'| ≤ (2 * K) * X := by
    calc
      _ ≤ |ad a b| * |m r a' b'| + |A a b (z r)| * |md a' b'| := by
        simpa only [abs_mul] using abs_add_le (ad a b * m r a' b') (A a b (z r) * md a' b')
      _ ≤ (K * (L * μ ^ 2)) * (L * μ) + (K * (L * μ ^ 2)) * (L * μ) :=
        add_le_add (mul_le_mul (hAdb a b) (hM a' b' ha') (abs_nonneg _) (by positivity))
          (mul_le_mul (hAz a b) (hMd a' b' ha') (abs_nonneg _) (by positivity))
      _ = (2 * K) * X * μ := by dsimp [X]; ring
      _ ≤ _ := mul_le_of_le_one_right (by dsimp [X]; positivity) hμ₁
  have hBterm i k :
      |bd i k * (w r i * w r k) + B i k (z r) * (wd i * w r k + w r i * wd k)| ≤
        (K * G ^ 2 + 2 * K * G) * X := by
    have hμ₂ : μ ^ 2 ≤ 1 := by nlinarith
    have hAprice : (L * μ ^ 2) * μ ^ 2 ≤ X :=
      (mul_le_of_le_one_right (by positivity) hμ₂).trans hLμsq
    calc
      _ ≤ |bd i k| * (|w r i| * |w r k|) +
          |B i k (z r)| * (|wd i| * |w r k| + |w r i| * |wd k|) := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (by simpa only [abs_mul] using abs_add_le (wd i * w r k) (w r i * wd k)) (abs_nonneg _))
      _ ≤ K * (L * μ ^ 2) * ((G * μ) * (G * μ)) + K * ((L * μ) * (G * μ) + (G * μ) * (L * μ)) := by
        refine add_le_add (mul_le_mul (hBdb i k)
          (mul_le_mul (hW i) (hW k) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)) ?_
        exact mul_le_mul (hBz i k) (add_le_add
          (mul_le_mul (hWd i) (hW k) (abs_nonneg _) (by positivity))
          (mul_le_mul (hW i) (hWd k) (abs_nonneg _) (by positivity))) (by positivity) hK
      _ = (K * G ^ 2) * ((L * μ ^ 2) * μ ^ 2) + (2 * K * G) * (L * μ ^ 2) := by ring
      _ ≤ (K * G ^ 2) * X + (2 * K * G) * X :=
        add_le_add (mul_le_mul_of_nonneg_left hAprice (by positivity))
          (mul_le_mul_of_nonneg_left hLμsq (by positivity))
      _ = _ := by ring
  let d₁ := ∑ a ∈ U, md a a.succ
  let d₂ := ∑ a ∈ U, ∑ b, (ad a b * m r a b + A a b (z r) * md a b)
  let d₃ := ∑ a ∈ U, (ad 2 a.succ * m r a ((2 : Axis).succ) + A 2 a.succ (z r) * md a ((2 : Axis).succ))
  let d₄ := ∑ i, ∑ k, (bd i k * (w r i * w r k) + B i k (z r) * (wd i * w r k + w r i * wd k))
  refine ⟨d₁ + d₂ + d₃ + d₄,?_ ,?_⟩
  · simp only [reducedLongitudinalSource_eq_transverseFlat_add]
    have hd₁ : HasDerivAt (fun y => ∑ a ∈ U, m y a a.succ) d₁ r :=
      HasDerivAt.fun_sum fun a _ => hm a a.succ
    have hd₂ : HasDerivAt (fun y => ∑ a ∈ U, ∑ b, A a b (z y) * m y a b) d₂ r :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hAd a b).fun_mul (hm a b)
    have hd₃ : HasDerivAt (fun y => ∑ a ∈ U, A 2 a.succ (z y) * m y a ((2 : Axis).succ)) d₃ r :=
      HasDerivAt.fun_sum fun a _ => (hAd 2 a.succ).fun_mul (hm a ((2 : Axis).succ))
    have hd₄ : HasDerivAt (fun y => ∑ i, ∑ k, B i k (z y) * (w y i * w y k)) d₄ r :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ => (hBd i k).fun_mul ((hw i).fun_mul (hw k))
    exact ((hd₁.fun_add hd₂).fun_add hd₃).fun_add hd₄
  have h₁ : |d₁| ≤ (U.card : ℝ) * X :=
    abs_sum_le_card_mul U _ X fun a ha => (hFlat a (Finset.mem_erase.mp ha).1).trans hLμsq
  have h₂ : |d₂| ≤ (U.card : ℝ) * ((Fintype.card Index : ℝ) * ((2 * K) * X)) :=
    abs_sum_le_card_mul U _ _ fun a ha => abs_sum_le_card_mul Finset.univ _ _ fun b _ =>
      hAterm a b a b (Finset.mem_erase.mp ha).1
  have h₃ : |d₃| ≤ (U.card : ℝ) * ((2 * K) * X) :=
    abs_sum_le_card_mul U _ _ fun a ha => hAterm 2 a.succ a ((2 : Axis).succ) (Finset.mem_erase.mp ha).1
  have h₄ : |d₄| ≤ (Fintype.card ReducedRate : ℝ) *
      ((Fintype.card ReducedRate : ℝ) * ((K * G ^ 2 + 2 * K * G) * X)) :=
    abs_sum_le_card_mul Finset.univ _ _ fun i _ => abs_sum_le_card_mul Finset.univ _ _ fun k _ => hBterm i k
  calc
    _ ≤ |d₁ + d₂ + d₃| + |d₄| := abs_add_le _ _
    _ ≤ (|d₁ + d₂| + |d₃|) + |d₄| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|d₁| + |d₂|) + |d₃| + |d₄| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by dsimp [C,X]; ring)

end QG.Scalar.Geometry.AuxiliaryPrice
