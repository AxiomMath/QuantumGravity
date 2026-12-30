import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

/-! The commuted carrier source is linear in the top coordinate jets. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Fields
open private exteriorD4Word_sum exteriorD4Word_two carrierExteriorField_contDiffOn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

private theorem exteriorDerivativeSplits_card (L : List Index) :
    (exteriorDerivativeSplits L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons k L ih => simp only [exteriorDerivativeSplits,List.length_append,List.length_map,ih,
      List.length_cons,pow_succ]; omega

private theorem norm_exteriorDerivativeSplits_sum_le (L : List Index)
    (f : List Index × List Index → ℝ) {C : ℝ} (h : ∀ w ∈ exteriorDerivativeSplits L, ‖f w‖ ≤ C) :
    ‖((exteriorDerivativeSplits L).map f).sum‖ ≤ (2 : ℝ)^L.length * C := by
  have hs (s : List (List Index × List Index)) (h : ∀ w ∈ s, ‖f w‖ ≤ C) :
      ‖(s.map f).sum‖ ≤ (s.length : ℝ) * C := by
    induction s with
    | nil => simp
    | cons i s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ C + (s.length : ℝ) * C :=
          (norm_add_le _ _).trans (add_le_add (h i List.mem_cons_self)
            (ih fun w hw => h w (List.mem_cons_of_mem i hw)))
        _ = _ := by ring
  simpa only [exteriorDerivativeSplits_card,Nat.cast_pow,Nat.cast_ofNat] using hs _ h

/-- The differentiated physical source costs one high derivative.
Only field and coefficient jets up to half the total order in a
commutator need separate pointwise bounds. -/
theorem carrierExterior_box_word_le {c : Constants} {Z : Development} {O : Set Four}
    (hO : IsOpen O) {n : ℕ}
    (hM : ∀ i j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O)
    (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) Z.2 O)
    (hInv : ∀ p ∈ O, (Z.1 p).det ≠ 0) (hB : ∀ p ∈ O, (Z.1 p)⁻¹ 0 0 ≠ 0)
    (hGauge : ∀ p ∈ O, waveGauge Z.1 p) (hEq : ∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p)
    {p : Four} (hp : p ∈ O)
    (F : ReducedComponent → ReducedRate → ReducedRate → Function4)
    (hF : ∀ j a b q, F j a b q =
      exteriorWaveCoefficient c (fun k => carrierField Z k q) j a b)
    (hFReg : ∀ j a b, ContDiffOn ℝ (n : ℕ∞ω) (F j a b) O)
    {A B H : ℝ} (hA : 0 ≤ A) (hB₀ : 0 ≤ B) (hH : 0 ≤ H)
    (hLow : ∀ j (M : List Index), M ≠ [] → M.length ≤ (n + 2) / 2 →
      ‖exteriorD4Word M (carrierField Z j) p‖ ≤ B)
    (hHigh : ∀ j (M : List Index), M ≠ [] → M.length ≤ n + 1 →
      ‖exteriorD4Word M (carrierField Z j) p‖ ≤ H)
    (hFLow : ∀ j a b (M : List Index), M.length ≤ n → M.length ≤ (n + 2) / 2 →
      ‖exteriorD4Word M (F j a b) p‖ ≤ A)
    (hFHigh : ∀ j a b (M : List Index), M ≠ [] → M.length ≤ n →
      ‖exteriorD4Word M (F j a b) p‖ ≤ A * H)
    (hInvLow : ∀ a b (M : List Index), M.length ≤ n → M.length ≤ (n + 2) / 2 →
      ‖exteriorD4Word M (fun q => (Z.1 q)⁻¹ a b) p‖ ≤ A)
    (hInvHigh : ∀ a b (M : List Index), M ≠ [] → M.length ≤ n →
      ‖exteriorD4Word M (fun q => (Z.1 q)⁻¹ a b) p‖ ≤ A * H)
    (j : ReducedComponent) (L : List Index) (hL : L.length ≤ n) :
    ‖box Z.1 (exteriorD4Word L (carrierField Z j)) p‖ ≤
      (((Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n) +
        ((Fintype.card Index : ℝ)^2 * (2 : ℝ)^n)) * (A * (1+B)^2 * H) := by
  let u := carrierField Z j
  let w (a : ReducedRate) := d4 (carrierField Z a.2) a.1
  let P (a b : ReducedRate) (q : Four) := F j a b q * (w a q * w b q)
  have hu (j : ReducedComponent) := carrierExteriorField_contDiffOn hM hφ j
  have hcast : ((L.length + 2 : ℕ) : ℕ∞ω) ≤ ((n + 2 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (Nat.add_le_add_right hL 2)
  have hEq' := carrierExterior_box_word hO L (fun i j => (hM i j).of_le hcast)
    (hφ.of_le hcast) hInv hB hGauge hEq hp j
  dsimp only at hEq'
  simp only [← hF] at hEq'
  change ‖box Z.1 (exteriorD4Word L u) p‖ ≤ _
  rw [hEq']
  change ‖exteriorD4Word L (fun q => ∑ a, ∑ b, P a b q) p -
    ∑ a, ∑ b, exteriorWaveCommutator Z u L p a b‖ ≤ _
  have hW (a : ReducedRate) : ContDiffOn ℝ (n : ℕ∞ω) (w a) O := by
    apply contDiffOn_d4_of_succ hO _ a.1
    exact (hu a.2).of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))
  have hP (a b : ReducedRate) : ContDiffOn ℝ (L.length : ℕ∞ω) (P a b) O :=
    ((hFReg j a b).mul ((hW a).mul (hW b))).of_le (by exact_mod_cast hL)
  have hW' (a : ReducedRate) (M : List Index) (hM : M.length ≤ n) :
      exteriorD4Word M (w a) p = exteriorD4Word (a.1 :: M) (carrierField Z a.2) p := by
    exact exteriorD4Word_d4_comm hO M a.1 ((hu a.2).of_le
      (by exact_mod_cast (show M.length + 1 ≤ n + 2 by omega))) hp
  let K := A * (1+B)^2 * H
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB1 : B ≤ 1+B := by linarith
  have h1B : 1 ≤ 1+B := by linarith
  have hK₁ : A * (B * H) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hA hH) (sq_nonneg B)]
  have hK₂ : A * H * (B * B) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hA hH) hB₀]
  have hK₃ : A * H ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hA hH) hB₀, mul_nonneg (mul_nonneg hA hH) (sq_nonneg B)]
  have hQuad (a b : ReducedRate) : ‖exteriorD4Word L (P a b) p‖ ≤ (4 : ℝ)^n * K := by
    have hFL := (hFReg j a b).of_le (by exact_mod_cast hL : (L.length : ℕ∞ω) ≤ n)
    have hWL := ((hW a).mul (hW b)).of_le (by exact_mod_cast hL : (L.length : ℕ∞ω) ≤ n)
    change ‖exteriorD4Word L (fun q => F j a b q * (w a q * w b q)) p‖ ≤ _
    rw [exteriorD4Word_mul hO L hFL hWL hp]
    refine (norm_exteriorDerivativeSplits_sum_le L _ (C := (2 : ℝ)^L.length * K)
      (fun S hS => ?_)).trans ?_
    · have hSlen := exteriorDerivativeSplits_length hS
      rw [norm_mul, exteriorD4Word_mul hO S.2
        ((hW a).of_le (by exact_mod_cast (show S.2.length ≤ n by omega)))
        ((hW b).of_le (by exact_mod_cast (show S.2.length ≤ n by omega))) hp]
      have hScale : 0 ≤ ‖exteriorD4Word S.1 (F j a b) p‖ := norm_nonneg _
      rw [mul_comm]
      calc
        _ = ‖((exteriorDerivativeSplits S.2).map fun T =>
              ‖exteriorD4Word S.1 (F j a b) p‖ *
                (exteriorD4Word T.1 (w a) p * exteriorD4Word T.2 (w b) p)).sum‖ := by
            rw [List.sum_map_mul_left,norm_mul,Real.norm_of_nonneg hScale,mul_comm]
        _ ≤ (2 : ℝ)^S.2.length * K := by
            apply norm_exteriorDerivativeSplits_sum_le
            intro T hT
            have hTlen := exteriorDerivativeSplits_length hT
            rw [norm_mul,Real.norm_of_nonneg hScale,norm_mul,
              hW' a T.1 (by omega), hW' b T.2 (by omega)]
            have hHa := hHigh a.2 (a.1 :: T.1) (by simp) (by simp only [List.length_cons]; omega)
            have hHb := hHigh b.2 (b.1 :: T.2) (by simp) (by simp only [List.length_cons]; omega)
            by_cases hSmall : S.1.length ≤ (n + 2) / 2
            · have hC := hFLow j a b S.1 (by omega) hSmall
              by_cases ha : T.1.length + 1 ≤ (n + 2) / 2
              · have hBa := hLow a.2 (a.1 :: T.1) (by simp) ha
                exact (mul_le_mul hC (mul_le_mul hBa hHb (norm_nonneg _) hB₀)
                  (by positivity) hA).trans hK₁
              · have hb : (b.1 :: T.2).length ≤ (n + 2) / 2 := by simp only [List.length_cons]; omega
                have hBb := hLow b.2 (b.1 :: T.2) (by simp) hb
                refine (mul_le_mul hC (mul_le_mul hHa hBb (norm_nonneg _) hH)
                  (by positivity) hA).trans ?_
                rw [mul_comm H B]
                exact hK₁
            · have hNonempty : S.1 ≠ [] := by
                intro he
                simp [he] at hSmall
              have ha : (a.1 :: T.1).length ≤ (n + 2) / 2 := by simp only [List.length_cons]; omega
              have hb : (b.1 :: T.2).length ≤ (n + 2) / 2 := by simp only [List.length_cons]; omega
              exact (mul_le_mul (hFHigh j a b S.1 hNonempty (by omega))
                (mul_le_mul (hLow a.2 _ (by simp) ha) (hLow b.2 _ (by simp) hb) (norm_nonneg _) hB₀)
                (by positivity) (by positivity)).trans hK₂
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hK
    · rw [← mul_assoc, ← mul_pow]
      norm_num only
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) hK
  have hComm (a b : Index) : ‖exteriorWaveCommutator Z u L p a b‖ ≤ (2 : ℝ)^n * K := by
    unfold exteriorWaveCommutator
    refine (norm_exteriorDerivativeSplits_sum_le L _ (C := K) (fun S hS => ?_)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) hK)
    have hSlen := exteriorDerivativeSplits_length hS
    by_cases hEmpty : S.1 = []
    · simpa only [hEmpty,ite_true,norm_zero] using hK
    have hPos := List.length_pos_iff.mpr hEmpty
    have hSu : ContDiffOn ℝ ((S.2.length + 2 : ℕ) : ℕ∞ω) u O :=
      (hu j).of_le (by exact_mod_cast (show S.2.length + 2 ≤ n + 2 by omega))
    simp only [hEmpty,ite_false]
    rw [norm_mul,exteriorD4Word_two hO S.2 hSu a b hp]
    change ‖exteriorD4Word S.1 (fun q => (Z.1 q)⁻¹ a b) p‖ *
      ‖exteriorD4Word (a :: b :: S.2) u p‖ ≤ K
    by_cases hSmall : S.1.length ≤ (n + 2) / 2
    · have hSa : (a :: b :: S.2).length ≤ n + 1 := by simp only [List.length_cons]; omega
      exact (mul_le_mul (hInvLow a b S.1 (by omega) hSmall) (hHigh j _ (by simp) hSa)
        (norm_nonneg _) hA).trans hK₃
    · have hSa : (a :: b :: S.2).length ≤ (n + 2) / 2 := by simp only [List.length_cons]; omega
      have hK' : A * H * B ≤ K := by
        calc
          _ = A * (B * H) := by ring
          _ ≤ K := hK₁
      exact (mul_le_mul (hInvHigh a b S.1 hEmpty (by omega))
        (hLow j _ (by simp) hSa) (norm_nonneg _) (by positivity)).trans hK'
  have hExpand : exteriorD4Word L (fun q => ∑ a, ∑ b, P a b q) p =
      ∑ a, ∑ b, exteriorD4Word L (P a b) p := by
    rw [exteriorD4Word_sum hO L _ (fun a _ => ContDiffOn.sum fun b _ => hP a b) hp]
    exact Finset.sum_congr rfl fun a _ => exteriorD4Word_sum hO L _ (fun b _ => hP a b) hp
  rw [hExpand,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ _a : ReducedRate, ∑ _b : ReducedRate, (4 : ℝ)^n * K :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hQuad a b))
      _ = (Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n * K := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      _ = (Fintype.card ReducedRate : ℝ)^2 * (4 : ℝ)^n * (A * (1+B)^2 * H) := rfl
  · calc
      _ ≤ ∑ _a : Index, ∑ _b : Index, (2 : ℝ)^n * K :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hComm a b))
      _ = (Fintype.card Index : ℝ)^2 * (2 : ℝ)^n * K := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      _ = (Fintype.card Index : ℝ)^2 * (2 : ℝ)^n * (A * (1+B)^2 * H) := rfl

end QG.Scalar.Geometry.AuxiliaryPrice
