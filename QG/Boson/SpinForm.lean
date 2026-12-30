import QG.Boson.WhiteSymbol
import QG.Boson.Basis
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The real trilinear form of a symmetric white symbol and the square
summability of its contracted basis coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Boson
open ScalarModel

theorem spinTriple_congr_ae (a b d : Component) (K : Shell 3 → ℂ)
    {f f' g g' h h' : Amp}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') (hh : h =ᵐ[volume] h') :
    spinTriple a b d K f g h =ᵐ[volume] spinTriple a b d K f' g' h' :=
  spinTriple_congr a b d K (hf.mono fun _ hk => congrFun hk a)
    (hg.mono fun _ hk => congrFun hk b) (hh.mono fun _ hk => congrFun hk d)

private def spinIntegrand (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (f g h : Amp)
    (p : Space3 × Space3) : ℂ :=
  spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f g h p

private def spinIntegral (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3)
    (u v w : realFrameSpace) : ℂ :=
  ∫ p, spinIntegrand K a (frameRep u) (frameRep v) (frameRep w) p

private def spinValue (K : Shell 3 → Spins 3 → ℂ) (u v w : realFrameSpace) : ℝ :=
  (∑ a, spinIntegral K a u v w).re

private theorem frame_normAmp (u : realFrameSpace) : normAmp (frameRep u) = ‖u‖ := by
  change Real.sqrt (pairAmp (frameRep u) (frameRep u)).re = ‖u‖
  rw [realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

section SpinValue

variable {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
variable (hk : ∀ a, Measurable fun k => K k a) (hm : MemLp M 2 volume)
variable (hb : ∀ k a i, ‖K k a‖ ≤ M (k i))

include hk hm hb

private theorem spinIntegrand_integrable (a : Spins 3) (u v w : realFrameSpace) :
    Integrable (spinIntegrand K a (frameRep u) (frameRep v) (frameRep w)) :=
  spinTriple_integrable (a 0) (a 1) (a 2) (hk a) hm (fun k => hb k a 1)
    (frameRep_real u).1 (frameRep_real v).1 (frameRep_real w).1

private theorem spinValue_add (u u' v w : realFrameSpace) :
    spinValue K (u + u') v w = spinValue K u v w + spinValue K u' v w := by
  have h (a : Spins 3) :
      spinIntegral K a (u + u') v w = spinIntegral K a u v w + spinIntegral K a u' v w := by
    have hrep := spinTriple_congr_ae (a 0) (a 1) (a 2) (fun k => K k a)
      (frameRep_add u u') (EventuallyEq.rfl (f := frameRep v)) (EventuallyEq.rfl (f := frameRep w))
    change spinIntegrand K a (frameRep (u + u' : realFrameSpace)) (frameRep v) (frameRep w) =ᵐ[volume]
      spinIntegrand K a (frameRep u + frameRep u') (frameRep v) (frameRep w) at hrep
    have hsum (p : Space3 × Space3) :
        spinIntegrand K a (frameRep u + frameRep u') (frameRep v) (frameRep w) p =
          spinIntegrand K a (frameRep u) (frameRep v) (frameRep w) p +
            spinIntegrand K a (frameRep u') (frameRep v) (frameRep w) p := by
      simp only [spinIntegrand, spinTriple, Pi.add_apply, mul_add, add_mul]
    unfold spinIntegral
    rw [integral_congr_ae hrep]
    simp_rw [hsum]
    exact integral_add (spinIntegrand_integrable hk hm hb a u v w)
      (spinIntegrand_integrable hk hm hb a u' v w)
  simp only [spinValue, h, Finset.sum_add_distrib, Complex.add_re]

omit hk hm hb in
private theorem spinValue_smul (t : ℝ) (u v w : realFrameSpace) :
    spinValue K (t • u) v w = t * spinValue K u v w := by
  have h (a : Spins 3) : spinIntegral K a (t • u) v w = (t : ℂ) * spinIntegral K a u v w := by
    have hrep := spinTriple_congr_ae (a 0) (a 1) (a 2) (fun k => K k a)
      (frameRep_real_smul t u) (EventuallyEq.rfl (f := frameRep v))
      (EventuallyEq.rfl (f := frameRep w))
    change spinIntegrand K a (frameRep (t • u : realFrameSpace)) (frameRep v) (frameRep w) =ᵐ[volume]
      spinIntegrand K a (t • frameRep u) (frameRep v) (frameRep w) at hrep
    have hmul (p : Space3 × Space3) :
        spinIntegrand K a (t • frameRep u) (frameRep v) (frameRep w) p =
          (t : ℂ) * spinIntegrand K a (frameRep u) (frameRep v) (frameRep w) p := by
      simp only [spinIntegrand, spinTriple, Pi.smul_apply, Complex.real_smul]
      ring
    unfold spinIntegral
    rw [integral_congr_ae hrep]
    simp_rw [hmul, integral_const_mul]
  simp only [spinValue, h, ← Finset.mul_sum, Complex.re_ofReal_mul]

private theorem spinValue_swaps
    (hs : ∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a)
    (u v w : realFrameSpace) :
    spinValue K u v w = spinValue K v u w ∧ spinValue K u v w = spinValue K u w v := by
  let F : Fin 3 → Amp := ![frameRep u, frameRep v, frameRep w]
  have hI (a : Spins 3) : Integrable (spinTriple (a 0) (a 1) (a 2)
      (fun k => K k a) (F 0) (F 1) (F 2)) :=
    spinIntegrand_integrable hk hm hb a u v w
  have hp (σ : Equiv.Perm (Fin 3)) := congrArg Complex.re
    (sum_integral_spinTriple_permute K F hs hI σ)
  constructor
  · simpa [F, spinValue, spinIntegral, spinIntegrand, Equiv.swap_apply_def] using
      (hp (Equiv.swap 0 1)).symm
  · simpa [F, spinValue, spinIntegral, spinIntegrand, Equiv.swap_apply_def] using
      (hp (Equiv.swap 1 2)).symm

private theorem spinValue_bound (u v w : realFrameSpace) :
    ‖spinValue K u v w‖ ≤ ((Fintype.card (Spins 3) : ℝ) * Real.sqrt (∫ k, M k ^ 2)) *
      ‖u‖ * ‖v‖ * ‖w‖ := by
  let C := Real.sqrt (∫ k, M k ^ 2) * ‖u‖ * ‖v‖ * ‖w‖
  have h (a : Spins 3) : ‖spinIntegral K a u v w‖ ≤ C := by
    unfold spinIntegral spinIntegrand C
    rw [← frame_normAmp u, ← frame_normAmp v, ← frame_normAmp w]
    exact spinTriple_bound (a 0) (a 1) (a 2) (hk a) hm (fun k => hb k a 1)
      (frameRep_real u).1 (frameRep_real v).1 (frameRep_real w).1
  calc
    _ ≤ ‖∑ a, spinIntegral K a u v w‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a, ‖spinIntegral K a u v w‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Spins 3, C := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

private theorem spinValue_hs (b : WhiteBasis) (u : realFrameSpace) :
    Summable (fun ij : ℕ × ℕ => spinValue K u (b ij.1) (b ij.2) ^ 2) ∧
      (∑' ij : ℕ × ℕ, spinValue K u (b ij.1) (b ij.2) ^ 2) ≤
        (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, M k ^ 2) * ‖u‖ ^ 2 := by
  let T (a : Spins 3) (ij : ℕ × ℕ) := spinIntegral K a u (b ij.1) (b ij.2)
  let N : ℝ := Fintype.card (Spins 3)
  let C := (∫ k, M k ^ 2) * ‖u‖ ^ 2
  have hC (a : Spins 3) :
      Summable (fun ij => ‖T a ij‖ ^ 2) ∧ (∑' ij, ‖T a ij‖ ^ 2) ≤ C := by
    obtain ⟨hs, ht⟩ := spinTriple_hs (a 0) (a 1) (a 2) (hk a) hm (fun k => hb k a 1)
      (frameRep_real u).1 (frame_real b)
    refine ⟨hs, ht.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      ((component_sq_le (a 0) (frameRep_real u).1).trans_eq (by rw [frame_normAmp]))
      (integral_nonneg fun _ => sq_nonneg _)
  have hle (ij : ℕ × ℕ) : spinValue K u (b ij.1) (b ij.2) ^ 2 ≤ N * ∑ a, ‖T a ij‖ ^ 2 := by
    have hn : |spinValue K u (b ij.1) (b ij.2)| ≤ ∑ a, ‖T a ij‖ :=
      (Complex.abs_re_le_norm (∑ a, T a ij)).trans (norm_sum_le _ _)
    calc
      _ ≤ (∑ a, ‖T a ij‖)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
      _ ≤ _ := by
        simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Spins 3 => (1 : ℝ)) (fun a => ‖T a ij‖)
  have hs : Summable (fun ij => N * ∑ a, ‖T a ij‖ ^ 2) :=
    (summable_sum fun a _ => (hC a).1).mul_left N
  have ht := hs.of_nonneg_of_le (fun ij => sq_nonneg _) hle
  refine ⟨ht, (ht.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · have hsum : (∑ a, ∑' ij, ‖T a ij‖ ^ 2) ≤ ∑ _ : Spins 3, C :=
      Finset.sum_le_sum fun a _ => (hC a).2
    calc
      _ ≤ N * ∑ _ : Spins 3, C := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by simp only [N, C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · exact fun a _ => (hC a).1

end SpinValue

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 512 in
abbrev RealTrilinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ

abbrev trilinearApply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealTrilinear E) (u v w : E) : ℝ := A u v w

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 512 in
/-- Package a symmetric scalar map with a product bound as a curried
continuous trilinear map. -/
private theorem exists_trilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u v w, ‖F u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖)
    (hadd : ∀ u u' v w, F (u + u') v w = F u v w + F u' v w)
    (hsmul : ∀ (t : ℝ) u v w, F (t • u) v w = t * F u v w)
    (h₁ : ∀ u v w, F u v w = F v u w) (h₂ : ∀ u v w, F u v w = F u w v) :
    ∃ A : RealTrilinear E, ∀ u v w, trilinearApply A u v w = F u v w := by
  let B (u : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (F u)
    (fun v v' w => by rw [h₁ u (v + v') w, hadd, h₁ v u w, h₁ v' u w])
    (fun t v w => by rw [h₁ u (t • v) w, hsmul, h₁ v u w]; rfl)
    (fun v w w' => by
      rw [h₂ u v (w + w'), h₁ u (w + w') v, hadd, h₁ w u v, h₁ w' u v, h₂ u w v, h₂ u w' v])
    (fun t v w => by rw [h₂ u v (t • w), h₁ u (t • w) v, hsmul, h₁ w u v, h₂ u w v]; rfl)
  let G : E →ₗ[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun u => (B u).mkContinuous₂ (C * ‖u‖) (hbound u)
      map_add' := fun u u' => by ext v w; exact hadd u u' v w
      map_smul' := fun t u => by ext v w; exact hsmul t u v w }
  have hG (u : E) : ‖G u‖ ≤ C * ‖u‖ :=
    (B u).mkContinuous₂_norm_le (mul_nonneg hC (norm_nonneg _)) (hbound u)
  let A := G.mkContinuous C hG
  refine ⟨A, ?_⟩
  intro u v w
  exact (B u).mkContinuous₂_apply (hbound u) v w

private theorem exists_trilinear_with_hs {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u v w, ‖F u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖)
    (hadd : ∀ u u' v w, F (u + u') v w = F u v w + F u' v w)
    (hsmul : ∀ (t : ℝ) u v w, F (t • u) v w = t * F u v w)
    (h₁ : ∀ u v w, F u v w = F v u w) (h₂ : ∀ u v w, F u v w = F u w v)
    (e : ι → ℕ → E) (B : E → ℝ)
    (hhs : ∀ b u, Summable (fun ij : ℕ × ℕ => F u (e b ij.1) (e b ij.2) ^ 2) ∧
      (∑' ij : ℕ × ℕ, F u (e b ij.1) (e b ij.2) ^ 2) ≤ B u) :
    ∃ A : RealTrilinear E,
      (∀ u v w, trilinearApply A u v w = F u v w) ∧
      (∀ u v w, trilinearApply A u v w = trilinearApply A v u w) ∧
      (∀ u v w, trilinearApply A u v w = trilinearApply A u w v) ∧
      ∀ b u, Summable (fun ij : ℕ × ℕ => trilinearApply A u (e b ij.1) (e b ij.2) ^ 2) ∧
        (∑' ij : ℕ × ℕ, trilinearApply A u (e b ij.1) (e b ij.2) ^ 2) ≤ B u := by
  obtain ⟨A, hA⟩ := exists_trilinear F C hC hbound hadd hsmul h₁ h₂
  refine ⟨A, hA, fun u v w => ?_, fun u v w => ?_, fun b u => ?_⟩
  · exact (hA u v w).trans ((h₁ u v w).trans (hA v u w).symm)
  · exact (hA u v w).trans ((h₂ u v w).trans (hA u w v).symm)
  · simpa only [hA] using hhs b u

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 512 in
/-- A common one-leg majorant controls the real spin sum and the square
sum over the two free basis indices after contraction. -/
theorem spin_form {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
    (hk : ∀ a, Measurable fun k => K k a)
    (hs : ∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a)
    (hm : MemLp M 2 volume) (hb : ∀ k a i, ‖K k a‖ ≤ M (k i)) :
    ∃ A : RealTrilinear ↥realFrameSpace,
      (∀ u v w, trilinearApply A u v w = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => K k a) (frameRep u) (frameRep v) (frameRep w) p).re) ∧
      (∀ u v w, trilinearApply A u v w = trilinearApply A v u w) ∧
      (∀ u v w, trilinearApply A u v w = trilinearApply A u w v) ∧
      ∀ (b : WhiteBasis) u,
        Summable (fun ij : ℕ × ℕ => trilinearApply A u (b ij.1) (b ij.2) ^ 2) ∧
        (∑' ij : ℕ × ℕ, trilinearApply A u (b ij.1) (b ij.2) ^ 2) ≤
          (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, M k ^ 2) * ‖u‖ ^ 2 := by
  have h₁ u v w := (spinValue_swaps hk hm hb hs u v w).1
  have h₂ u v w := (spinValue_swaps hk hm hb hs u v w).2
  let C := (Fintype.card (Spins 3) : ℝ) * Real.sqrt (∫ k, M k ^ 2)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  exact exists_trilinear_with_hs (E := ↥realFrameSpace) (spinValue K) C hC
    (spinValue_bound hk hm hb) (spinValue_add hk hm hb) (spinValue_smul (K := K)) h₁ h₂
    (fun (b : WhiteBasis) i => b i)
    (fun u => (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, M k ^ 2) * ‖u‖ ^ 2)
    (spinValue_hs hk hm hb)

end QG.Boson
