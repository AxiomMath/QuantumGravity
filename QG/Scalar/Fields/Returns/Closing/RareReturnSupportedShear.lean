import QG.Boson.Shear

/-! Cutoff support and the momentum-ratio bound for the same fixed shear kernel. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.WhiteSymbol

private theorem scaledSymbol_ratio (c : Constants) (cut : ShearCut)
    {T : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ i,
      ‖T k i‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖) :
    ∃ D > 0, ∀ k i, ‖scaledSymbol c cut T k i‖ ≤
      D * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) := by
  let H := Real.sqrt (c.hbar / 2) ^ (3 : ℕ)
  have hh : 0 < c.hbar / 2 := half_pos c.quantum
  have hH : 0 < H := pow_pos (Real.sqrt_pos.2 hh) 3
  refine ⟨H * C, mul_pos hH hC, fun k i => ?_⟩
  let P := ∏ j, ‖k j‖
  let R := ∑ j, ‖k j‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg (k j)
  change ‖((cut.weight k * (∏ j, Real.sqrt (c.hbar * ‖k j‖ / 2)) : ℝ) : ℂ) * T k i‖ ≤
    H * C * R / Real.sqrt P
  by_cases hw : cut.weight k = 0
  · rw [hw, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  have hk := (weight_small cut k hw).2
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hleg (j : Fin 3) : Real.sqrt (c.hbar * ‖k j‖ / 2) =
      Real.sqrt (c.hbar / 2) * Real.sqrt ‖k j‖ := by
    rw [show c.hbar * ‖k j‖ / 2 = (c.hbar / 2) * ‖k j‖ by ring, Real.sqrt_mul hh.le]
  have hlegs : (∏ j, Real.sqrt (c.hbar * ‖k j‖ / 2)) = H * Real.sqrt P := by
    simp_rw [hleg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.sqrt_prod _ (fun _ _ => norm_nonneg _)]
  have he : 0 ≤ cut.weight k * (H * Real.sqrt P) :=
    mul_nonneg (weight_bounds cut k).1 (mul_nonneg hH.le (Real.sqrt_nonneg _))
  have hsqrt : Real.sqrt P * (R / P) = R / Real.sqrt P := by
    rw [← mul_div_assoc, mul_comm (Real.sqrt P) R]
    apply (div_eq_div_iff hP.ne' (Real.sqrt_pos.2 hP).ne').2
    rw [mul_assoc, Real.mul_self_sqrt hP.le]
  rw [hlegs, norm_mul, Complex.norm_real, Real.norm_of_nonneg he]
  calc
    _ ≤ cut.weight k * (H * Real.sqrt P) * (C * R / P) :=
      mul_le_mul_of_nonneg_left (hT k hk i) he
    _ = (H * C) * (cut.weight k * (Real.sqrt P * (R / P))) := by ring
    _ ≤ (H * C) * (R / Real.sqrt P) := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (div_nonneg hR (Real.sqrt_nonneg _)) (weight_bounds cut k).2)
        (mul_nonneg hH.le hC.le)
    _ = _ := by rw [mul_div_assoc]

private theorem average_ratio {G : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hG : ∀ k i, ‖G k i‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (k : Shell 3) (i : Spins 3) :
    ‖average G k i‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) := by
  let R := C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)
  have hrotate (σ : Equiv.Perm (Fin 3)) : ‖rotate G σ k i‖ ≤ R := by
    have hs := Equiv.sum_comp σ (fun j => ‖k j‖)
    have hp := Equiv.prod_comp σ (fun j => ‖k j‖)
    simpa only [rotate, Function.comp_apply, hs, hp, R] using hG (k ∘ σ) (i ∘ σ)
  have hsum : ‖∑ σ : Equiv.Perm (Fin 3), rotate G σ k i‖ ≤ 6 * R :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => hrotate σ).trans_eq
      (by norm_num [Fintype.card_perm]))
  simp only [WhiteSymbol.average, norm_mul]
  rw [show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num [norm_div]]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)

private theorem diagonal_average (G : Shell 3 → Spins 3 → ℂ) (f : Amp)
    (hG : ∀ i, Measurable (fun k => G k i)) {M : Space3 → ℝ} (hM : MemLp M 2 volume)
    (hGM : ∀ k i j, ‖G k i‖ ≤ M (k j)) (hf : Amplitude f) :
    (∑ i : Spins 3, ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => average G k i) f f f p) =
      ∑ i : Spins 3, ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => G k i) f f f p := by
  let I (K : Shell 3 → Spins 3 → ℂ) (i : Spins 3) :=
    ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i) f f f p
  have hI (i : Spins 3) :
      Integrable (spinTriple (i 0) (i 1) (i 2) (fun k => G k i) f f f) :=
    spinTriple_integrable (i 0) (i 1) (i 2) (hG i) hM (fun k => hGM k i 1) hf hf hf
  have hR (σ : Equiv.Perm (Fin 3)) (i : Spins 3) :
      Integrable (spinTriple (i 0) (i 1) (i 2) (fun k => rotate G σ k i) f f f) :=
    spinTriple_integrable (i 0) (i 1) (i 2) (measurable_rotate hG σ i) hM
      (fun k => rotate_bound hGM σ k i 1) hf hf hf
  have hav (i : Spins 3) : I (average G) i =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), I (rotate G σ) i := by
    have h (p : Space3 × Space3) :
        spinTriple (i 0) (i 1) (i 2) (fun k => average G k i) f f f p =
          (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
            spinTriple (i 0) (i 1) (i 2) (fun k => rotate G σ k i) f f f p := by
      rw [spinTriple_diagonal (WhiteSymbol.average G) f i p]
      simp only [spinTriple_diagonal, WhiteSymbol.average, mul_assoc, Finset.sum_mul]
    unfold I
    simp_rw [h]
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hR σ i]
  have hperm (σ : Equiv.Perm (Fin 3)) :
      (∑ i : Spins 3, I (rotate G σ) i) = ∑ i : Spins 3, I G i :=
    integral_spinSum_rotate G (fun _ => f) hI σ
  change ∑ i : Spins 3, I (average G) i = ∑ i : Spins 3, I G i
  simp_rw [hav, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hperm]
  norm_num [Fintype.card_perm]
  ring

private theorem polarization_repeated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealTrilinear E)
    (h₁ : ∀ u v w, A u v w = A v u w) (h₂ : ∀ u v w, A u v w = A u w v)
    (u v : E) :
    6 * A u v v = A (u + v) (u + v) (u + v) + A (u - v) (u - v) (u - v) - 2 * A u u u := by
  simp only [map_add, map_sub, add_apply, sub_apply,
    h₂ v v u, h₁ v u v]
  ring

private theorem trilinear_eq_of_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : RealTrilinear E)
    (hA₁ : ∀ u v w, A u v w = A v u w) (hA₂ : ∀ u v w, A u v w = A u w v)
    (hB₁ : ∀ u v w, B u v w = B v u w) (hB₂ : ∀ u v w, B u v w = B u w v)
    (hd : ∀ u, A u u u = B u u u) (u v w : E) : A u v w = B u v w := by
  have hr (x y : E) : A x y y = B x y y := by
    apply mul_left_cancel₀ (show (6 : ℝ) ≠ 0 by norm_num)
    rw [polarization_repeated A hA₁ hA₂, polarization_repeated B hB₁ hB₂,
      hd (x + y), hd (x - y), hd x]
  have h := hr u (v + w)
  simp only [map_add, add_apply, hA₂ u w v, hB₂ u w v, hr u v, hr u w] at h
  linarith

private theorem cutoff_weight_permute (cut : ShearCut) (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    cut.weight (k ∘ σ) = cut.weight k := by
  unfold ShearCut.weight
  congr 1
  funext l
  change cut.rho (_ * Real.sqrt (∑ j, ‖k (σ j)‖ ^ 2)) * _ =
    cut.rho (_ * Real.sqrt (∑ j, ‖k j‖ ^ 2)) * _
  rw [Equiv.sum_comp σ (fun j => ‖k j‖ ^ 2)]
  congr 1
  exact Equiv.prod_comp σ
    (fun j => cut.mu ((2 : ℝ) ^ (l + cut.first) *
      Real.sqrt (Real.log (2 + (2 : ℝ) ^ (l + cut.first))) * ‖k j‖))

set_option maxHeartbeats 900000 in
/-- The fixed shear kernel keeps the sharp bound and the cutoff support simultaneously. -/
theorem rareReturn_supported_shear {c : Constants} (a : Shear c) :
    ∃ (C : ℝ) (K : Shell 3 → Spins 3 → ℂ), 0 < C ∧
      (∀ i, Measurable fun k => K k i) ∧
      (∀ k i (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (i ∘ σ) = K k i) ∧
      (∀ k i, ‖K k i‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)) ∧
      (∀ k i j, ‖K k i‖ ≤ C * shellMajorant a.cut.first (k j)) ∧
      (∀ k i, a.cut.weight k = 0 → K k i = 0) ∧
      ∀ u v w : realFrameSpace, a.A u v w =
        (∑ i : Spins 3, ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  obtain ⟨T, C, hC, hMeas, hT⟩ := cubic_symbol c
  obtain ⟨D, hD, hdyadic⟩ := dyadic_bound
  obtain ⟨B, hB, hbound⟩ := scaledSymbol_bound c hC hD (fun k hk => (hT k hk).2) hdyadic
  obtain ⟨E, hE, hsharp⟩ := scaledSymbol_ratio c a.cut hC (fun k hk => (hT k hk).2)
  let G := scaledSymbol c a.cut T
  let K := average G
  let M (k : Space3) := B * shellMajorant a.cut.first k
  have hG : ∀ i, Measurable (fun k => G k i) := measurable_scaledSymbol c a.cut hMeas
  have hGM : ∀ k i j, ‖G k i‖ ≤ M (k j) := hbound a.cut
  have hM : MemLp M 2 volume := (shellMajorant_mem a.cut.first).const_mul B
  have hK : ∀ i, Measurable (fun k => K k i) := measurable_average hG
  have hKM : ∀ k i j, ‖K k i‖ ≤ M (k j) := average_bound hGM
  obtain ⟨A, hA, h₁, h₂, _⟩ := spin_form hK (average_invariant G) hM hKM
  have hdiag (u : realFrameSpace) : a.A u u u = A u u u := by
    let f := frameRep u
    have hf : Amplitude f := (frameRep_real u).1
    have hI (i : Spins 3) :
        Integrable (spinTriple (i 0) (i 1) (i 2) (fun k => G k i) f f f) :=
      spinTriple_integrable (i 0) (i 1) (i 2) (hG i) hM (fun k => hGM k i 1) hf hf hf
    have heq : cutDensity c a.cut (white c.hbar f) = fun p => ∑ i : Spins 3,
        spinTriple (i 0) (i 1) (i 2) (fun k => G k i) f f f p :=
      funext (cutDensity_scaledSymbol c a.cut (fun k hk => (hT k hk).1) f)
    rw [← a.diagonal u]
    refine Eq.trans ?_ (hA u u u).symm
    change (∫ p, cutDensity c a.cut (white c.hbar f) p).re = _
    rw [heq, integral_finsetSum _ fun i _ => hI i]
    exact congrArg Complex.re (diagonal_average G f hG hM hGM hf).symm
  refine ⟨max E B, K, hE.trans_le (le_max_left _ _), hK, average_invariant G, ?_, ?_, ?_, fun u v w => ?_⟩
  · intro k i
    exact (average_ratio (G := G) hsharp k i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun j _ => norm_nonneg _))
      (Real.sqrt_nonneg _))
  · intro k i j
    exact (hKM k i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (shellMajorant_nonneg a.cut.first _))
  · intro k i hk
    simp only [K, WhiteSymbol.average, WhiteSymbol.rotate, G, scaledSymbol,
      cutoff_weight_permute, hk, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero, mul_zero]
  · exact (trilinear_eq_of_diagonal a.A A a.swap₁ a.swap₂ h₁ h₂ hdiag u v w).trans (hA u v w)

end QG.Scalar.Fields
