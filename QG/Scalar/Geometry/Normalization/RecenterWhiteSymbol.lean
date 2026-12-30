import QG.Scalar.Geometry.Normalization.RecenterDyadicBound
import QG.Boson.Primitive

/-! The trilinear form on the assigned cut has the stronger white symbol. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel Boson Boson.WhiteSymbol

private theorem scaledSymbol_strong (c : Constants) {T : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ a, ‖T k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖) :
    ∃ B > 0, ∀ (cut : ShearCut) (k : Shell 3) (a : Spins 3) (i : Fin 3),
      ‖scaledSymbol c cut T k a‖ ≤ B * whiteLegMajorant cut.first (k i) := by
  let H := Real.sqrt (c.hbar / 2) ^ 3
  have hH : 0 < H := pow_pos (Real.sqrt_pos.mpr (by have := c.quantum; positivity)) _
  refine ⟨H * C * 144, by positivity, fun cut k a i => ?_⟩
  change ‖((cut.weight k * ∏ j : Fin 3, Real.sqrt (c.hbar * ‖k j‖ / 2) : ℝ) : ℂ) * T k a‖ ≤ _
  by_cases hw : cut.weight k = 0
  · simp only [hw, zero_mul, Complex.ofReal_zero, norm_zero]
    exact mul_nonneg (by positivity) (whiteLegMajorant_nonneg cut.first _)
  let P := ∏ j, ‖k j‖
  let U := ∑ j, ‖k j‖
  have hk := (weight_small cut k hw).2
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hw₀ := (weight_bounds cut k).1
  have hs : (∏ j : Fin 3, Real.sqrt (c.hbar * ‖k j‖ / 2)) = H * Real.sqrt P := by
    have hleg (j : Fin 3) : Real.sqrt (c.hbar * ‖k j‖ / 2) =
        Real.sqrt (c.hbar / 2) * Real.sqrt ‖k j‖ := by
      rw [show c.hbar * ‖k j‖ / 2 = (c.hbar / 2) * ‖k j‖ by ring, Real.sqrt_mul (by have := c.quantum; positivity)]
    simp_rw [hleg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.sqrt_prod _ (fun _ _ => norm_nonneg _)]
    rfl
  rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod : Real.sqrt P * (U / P) = U / Real.sqrt P := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hP.ne' (Real.sqrt_pos.mpr hP).ne').2
    rw [mul_comm (Real.sqrt P) U, mul_assoc, Real.mul_self_sqrt hP.le]
  calc
    _ ≤ cut.weight k * (H * Real.sqrt P) * (C * U / P) :=
      mul_le_mul_of_nonneg_left (hT k hk a) (by positivity)
    _ = H * C * (cut.weight k * U / Real.sqrt P) := by
      calc
        _ = H * C * (cut.weight k * (Real.sqrt P * (U / P))) := by ring
        _ = _ := by rw [hprod, mul_div_assoc]
    _ ≤ _ := by
      rw [mul_assoc (H * C)]
      exact mul_le_mul_of_nonneg_left (dyadic_whiteLegMajorant cut k i) (by positivity)

private theorem average_diagonal (G : Shell 3 → Spins 3 → ℂ) (f : Amp)
    (hI : ∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f))
    (hR : ∀ (σ : Equiv.Perm (Fin 3)) (a : Spins 3),
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f)) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => average G k a) f f f p) =
      ∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p := by
  let I (G₀ : Shell 3 → Spins 3 → ℂ) (a : Spins 3) :=
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G₀ k a) f f f p
  have h (a : Spins 3) : I (average G) a =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), I (rotate G σ) a := by
    have he (p : Space3 × Space3) :
        spinTriple (a 0) (a 1) (a 2) (fun k => average G k a) f f f p =
        (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
          spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f p := by
      rw [spinTriple_diagonal (WhiteSymbol.average G) f a p]
      simp only [spinTriple_diagonal, WhiteSymbol.average, mul_assoc, Finset.sum_mul]
    unfold I
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hR σ a]
  have hσ (σ : Equiv.Perm (Fin 3)) := integral_spinSum_rotate G (fun _ => f) hI σ
  change ∑ a : Spins 3, I (average G) a = ∑ a : Spins 3, I G a
  simp_rw [h, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ σ, (∑ a : Spins 3, I (rotate G σ) a) = ∑ a : Spins 3, I G a from hσ]
  norm_num [Fintype.card_perm]
  ring

theorem whiteLegMajorant_memLp (n : ℕ) : MemLp (whiteLegMajorant n) 2 volume := by
  apply (whiteLegMajorant_weight_memLp n 0).of_le_mul
    (c := 1) (measurable_whiteLegMajorant n).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun k => ?_
  have h := whiteLegMajorant_nonneg n k
  have hW : 1 ≤ labelWeight 0 k := by
    simp only [labelWeight, pow_zero, one_mul, le_add_iff_nonneg_right]
    exact Real.rpow_nonneg (norm_nonneg _) _
  simp only [Real.norm_eq_abs, abs_of_nonneg h, abs_of_nonneg (mul_nonneg (zero_le_one.trans hW) h), one_mul]
  exact le_mul_of_one_le_left h hW

private theorem equal_symmetric_trilinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A B : RealTrilinear E)
    (hA₁ : ∀ u v w, A u v w = A v u w) (hA₂ : ∀ u v w, A u v w = A u w v)
    (hB₁ : ∀ u v w, trilinearApply B u v w = trilinearApply B v u w)
    (hB₂ : ∀ u v w, trilinearApply B u v w = trilinearApply B u w v)
    (h : ∀ u, A u u u = B u u u) (u v w : E) : A u v w = B u v w := by
  have hb₁ (u v w : E) : B u v w = B v u w := hB₁ u v w
  have hb₂ (u v w : E) : B u v w = B u w v := hB₂ u v w
  have hdiag (u v : E) : A u u v = B u u v := by
    have hplus := h (u + v)
    have hminus := h (u - v)
    simp only [map_add, add_apply, map_sub, sub_apply] at hplus hminus
    rw [hA₂ u v u, hA₁ v u u, hA₂ v v u, hA₁ v u v,
      hb₂ u v u, hb₁ v u u, hb₂ v v u, hb₁ v u v] at hplus hminus
    simp only [hA₂ u v u, hb₂ u v u] at hplus hminus
    linarith only [hplus, hminus, h v]
  have hsum := hdiag (u + v) w
  simp only [map_add, add_apply] at hsum
  rw [hA₁ v u w, hb₁ v u w] at hsum
  linarith only [hsum, hdiag u w, hdiag v w]

set_option maxHeartbeats 1000000 in
set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 1024 in
/-- The exact trilinear form has a kernel with the stronger majorant,
independently of the particular construction of the installed shear. -/
theorem shear_whiteLeg_kernel {c : Constants} (E : Shear c) :
    ∃ B > 0, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ a, Measurable (fun k => K k a)) ∧
      (∀ k a i, ‖K k a‖ ≤ B * whiteLegMajorant E.cut.first (k i)) ∧
      ∀ u v w, E.A u v w = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p).re := by
  obtain ⟨T, C, hC, hMeas, hT⟩ := cubic_symbol c
  obtain ⟨B, hB, hb⟩ := scaledSymbol_strong c hC (fun k hk => (hT k hk).2)
  let G := scaledSymbol c E.cut T
  let M (k : Space3) := B * whiteLegMajorant E.cut.first k
  have hG : ∀ a, Measurable (fun k => G k a) := measurable_scaledSymbol c E.cut hMeas
  have hGM : ∀ k a i, ‖G k a‖ ≤ M (k i) := hb E.cut
  have hM : MemLp M 2 volume := (whiteLegMajorant_memLp E.cut.first).const_mul B
  obtain ⟨A, hA, h₁, h₂, _⟩ := spin_form (measurable_average hG) (average_invariant G) hM
    (average_bound hGM)
  refine ⟨B, hB, average G, measurable_average hG, average_bound hGM, fun u v w => ?_⟩
  have hdiag (u : realFrameSpace) : E.A u u u = A u u u := by
    let f := frameRep u
    have hf := (frameRep_real u).1
    have heq := funext (cutDensity_scaledSymbol c E.cut (fun k hk => (hT k hk).1) f)
    have hI a := spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hM (fun k => hGM k a 1) hf hf hf
    have hR σ a := spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hM
      (fun k => rotate_bound hGM σ k a 1) hf hf hf
    calc
      E.A u u u = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
          (fun k => G k a) f f f p).re := by
        rw [← E.diagonal, primitive]
        change (∫ p, cutDensity c E.cut (white c.hbar f) p).re = _
        rw [heq, integral_finsetSum _ (fun a _ => hI a)]
      _ = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
          (fun k => WhiteSymbol.average G k a) f f f p).re :=
        congrArg Complex.re (average_diagonal G f hI hR).symm
      _ = A u u u := (hA u u u).symm
  have heq : E.A u v w = A u v w :=
    equal_symmetric_trilinear E.A A E.swap₁ E.swap₂ h₁ h₂ hdiag u v w
  exact heq.trans (hA u v w)

end QG.Scalar.Geometry
