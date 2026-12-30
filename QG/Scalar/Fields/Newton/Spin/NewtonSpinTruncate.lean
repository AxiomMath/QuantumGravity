import QG.Scalar.Fields.Newton.Activation.NewtonJetColumn
import QG.Scalar.Fields.Newton.Activation.NewtonJetSplit

/-! Recover a cubic jet from the exact compressed spin polynomial. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

/-- An exact finite expansion on the projected input yields a cubic column
estimate on the entire common core. The degree enters only through the number
of terms on the low part of the input. -/
theorem newton_spin_truncate {H : Hilbert} (J : Spectrum H) (hJ : J.nonnegative)
    (V : Unitary H H) (P T : Op H) (A : ℕ → Module.End ℂ (movingEnergyCore J))
    {d : ℕ} (hd : 4 ≤ d) {C L b : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hP : ‖P‖ ≤ 1) (hT : ‖T‖ ≤ C) (hb : |b| ≤ C) (h0 : A 0 = (b : ℂ) • 1)
    (hA : ∀ k ≤ d, ∀ m : ℕ, m ≤ 320 → movingCoreBound (A k) m (m + 32 * k) C)
    (tail : ∀ v : movingEnergyCore J,
      ‖V v.val - P (V v.val)‖ ≤ C * (L⁻¹ ^ 4 * ‖movingCorePower J 16 v‖))
    (eq : ∀ v : movingEnergyCore J, P (T (V v.val)) =
      P (V ((∑ k ∈ Finset.range (d + 1), ((L⁻¹ : ℝ) : ℂ)^k • A k) v).val)) :
    NewtonJetBounds V (P * T * P) L b (A 1) (A 2) (A 3) (((d : ℝ) + 16) * C * C) := by
  let s : ℂ := (L⁻¹ : ℝ)
  let term (k : ℕ) := s ^ k • A k
  let weight (k : ℕ) (w : movingEnergyCore J) := L⁻¹ ^ k * ‖movingCorePower J (32 * k) w‖
  let W : movingEnergyCore J →ₗ[ℂ] H.E := V.toLinearMap.comp (movingEnergyCore J).subtype
  let PW := P.toLinearMap.comp W
  let F := P.toLinearMap.comp (T.toLinearMap.comp W)
  let Short := newtonJetColumn L b (A 1) (A 2) (A 3)
  let E := F - PW.comp Short
  let D := PW - W
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have hInv₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hs : ‖s‖ = L⁻¹ := Complex.norm_of_nonneg hInv
  have hC₂ : C ≤ C * C := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hC₀
  have hConst : C ≤ ((d : ℝ) + 16) * C * C := by
    have hDegree : (1 : ℝ) ≤ (d : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      C ≤ C * C := hC₂
      _ ≤ ((d : ℝ) + 16) * C * C := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDegree hC₀) hC₀
  have hPApply (u : H.E) : ‖P u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP u
  have hOp : ‖P * T * P‖ ≤ C := by
    calc
      _ ≤ ‖P * T‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ ‖P * T‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (norm_nonneg (P * T))
      _ ≤ ‖P‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ C := by simpa only [one_mul] using mul_le_mul hP hT (norm_nonneg T) zero_le_one
  have hZero (w : movingEnergyCore J) : movingCorePower J 0 w = w.val :=
    ((powerZero J _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph J 0 w)).symm
  have hMono (m n : ℕ) (hmn : m ≤ n) (w : movingEnergyCore J) :
      ‖movingCorePower J m w‖ ≤ ‖movingCorePower J n w‖ := by
    have hOrder : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    obtain ⟨z, hz, hNorm⟩ := powerMono hJ hOrder (movingCorePower_graph J n w)
    exact (congrArg norm (graphUnique (movingCorePower_graph J m w) hz)).trans_le hNorm
  have hShort : Short = ∑ k ∈ Finset.range 4, term k := by
    norm_num [Short, newtonJetColumn, term, s, h0, Finset.sum_range_succ]
  have hEval (M : movingEnergyCore J →ₗ[ℂ] H.E) (S : Finset ℕ) (w : movingEnergyCore J) :
      M ((∑ k ∈ S, term k) w) = ∑ k ∈ S, s^k • M (A k w) := by
    simp only [LinearMap.sum_apply, map_sum, term, LinearMap.smul_apply, map_smul]
  have hSumBound (M : movingEnergyCore J →ₗ[ℂ] H.E) (S : Finset ℕ)
      (w : movingEnergyCore J) (x : ℝ) (hTerm : ∀ k ∈ S, ‖s^k • M (A k w)‖ ≤ x) :
      ‖M ((∑ k ∈ S, term k) w)‖ ≤ (S.card : ℝ) * x := by
    rw [hEval]
    calc
      _ ≤ ∑ k ∈ S, ‖s^k • M (A k w)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S, x := Finset.sum_le_sum hTerm
      _ = _ := by simp [nsmul_eq_mul]
  have hF (w : movingEnergyCore J) : ‖F w‖ ≤ C * weight 0 w := by
    change ‖P (T (V w.val))‖ ≤ _
    simp only [weight, pow_zero, Nat.mul_zero, hZero, one_mul]
    calc
      _ ≤ ‖T (V w.val)‖ := hPApply _
      _ ≤ C * ‖V w.val‖ := T.le_of_opNorm_le hT _
      _ = _ := by rw [V.norm_map]
  have hPW (k : ℕ) (hk : k ≤ d) (w : movingEnergyCore J) :
      ‖s^k • PW (A k w)‖ ≤ C * weight k w := by
    have hNorm : ‖PW (A k w)‖ ≤ C * ‖movingCorePower J (32*k) w‖ := by
      change ‖P (V (A k w).val)‖ ≤ _
      calc
        _ ≤ ‖V (A k w).val‖ := hPApply _
        _ = ‖movingCorePower J 0 (A k w)‖ := by rw [V.norm_map, hZero]
        _ ≤ C * ‖movingCorePower J (32*k) w‖ := by
          simpa only [Nat.zero_add] using hA k hk 0 (by decide) w
    rw [norm_smul, norm_pow, hs]
    exact (mul_le_mul_of_nonneg_left hNorm (pow_nonneg hInv _)).trans_eq (by
      dsimp [weight]
      ring)
  have hHigh (w : movingEnergyCore J) (x : ℝ) (hw : ∀ k ≤ 4, weight k w ≤ x) :
      ‖E w‖ ≤ 5 * C * x := by
    have hShortNorm : ‖PW (Short w)‖ ≤ 4 * (C * x) := by
      rw [hShort]
      simpa only [Finset.card_range, Nat.cast_ofNat] using
        hSumBound PW (Finset.range 4) w (C*x) (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          exact (hPW k (by omega) w).trans (mul_le_mul_of_nonneg_left (hw k (by omega)) hC₀))
    change ‖F w - PW (Short w)‖ ≤ _
    calc
      _ ≤ ‖F w‖ + ‖PW (Short w)‖ := norm_sub_le _ _
      _ ≤ C*x + 4*(C*x) := add_le_add
        ((hF w).trans (mul_le_mul_of_nonneg_left (hw 0 (by decide)) hC₀)) hShortNorm
      _ = _ := by ring
  have hLow (w : movingEnergyCore J) (x : ℝ) (hx : 0 ≤ x)
      (hw : ∀ k, 4 ≤ k → weight k w ≤ x) : ‖E w‖ ≤ ((d : ℝ) + 1) * C * x := by
    let S := Finset.Ico 4 (d + 1)
    have hFull : (∑ k ∈ Finset.range (d + 1), term k) = Short + ∑ k ∈ S, term k := by
      rw [hShort, Finset.sum_range_add_sum_Ico term (by omega : 4 ≤ d+1)]
    have hResidual : E w = PW ((∑ k ∈ S, term k) w) := by
      change F w - PW (Short w) = _
      have hEq : F w = PW ((∑ k ∈ Finset.range (d + 1), term k) w) := eq w
      rw [hEq, hFull, LinearMap.add_apply, map_add]
      abel
    have hCard : (S.card : ℝ) ≤ (d : ℝ)+1 := by
      have hSubset : S ⊆ Finset.range (d + 1) := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      exact_mod_cast (by simpa only [Finset.card_range] using Finset.card_le_card hSubset)
    rw [hResidual]
    calc
      _ ≤ (S.card : ℝ) * (C*x) := hSumBound PW S w (C*x) (fun k hk => by
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
        exact (hPW k (by omega) w).trans (mul_le_mul_of_nonneg_left (hw k hk₁) hC₀))
      _ ≤ ((d : ℝ)+1) * (C*x) := mul_le_mul_of_nonneg_right hCard (mul_nonneg hC₀ hx)
      _ = _ := by ring
  refine ⟨hOp.trans hConst, hb.trans hConst, ?_, ?_, ?_, ?_⟩
  · intro m hm w
    exact (hA 1 (by omega) m (by omega) w).trans (mul_le_mul_of_nonneg_right hConst (norm_nonneg _))
  · intro m hm w
    exact (hA 2 (by omega) m (by omega) w).trans (mul_le_mul_of_nonneg_right hConst (norm_nonneg _))
  · intro m hm w
    exact (hA 3 (by omega) m (by omega) w).trans (mul_le_mul_of_nonneg_right hConst (norm_nonneg _))
  · intro v
    let B := weight 4 v
    have hB : 0 ≤ B := mul_nonneg (pow_nonneg hInv _) (norm_nonneg _)
    have hOneSided : ‖E v‖ ≤ ((d : ℝ)+6) * C * B := by
      obtain ⟨l, r, hv, hl, hr⟩ := newton_jet_split J hJ hL 4 v
      calc
        _ = ‖E l + E r‖ := by rw [hv, map_add]
        _ ≤ ‖E l‖ + ‖E r‖ := norm_add_le _ _
        _ ≤ ((d : ℝ)+1)*C*B + 5*C*B := add_le_add (hLow l B hB hl) (hHigh r B hr)
        _ = _ := by ring
    have hInput : ‖(P*T*P) (V v.val) - F v‖ ≤ C*C*B := by
      change ‖P (T (P (V v.val))) - P (T (V v.val))‖ ≤ _
      rw [← map_sub, ← map_sub]
      calc
        _ ≤ ‖T (P (V v.val) - V v.val)‖ := hPApply _
        _ ≤ C * ‖P (V v.val) - V v.val‖ := T.le_of_opNorm_le hT _
        _ = C * ‖V v.val - P (V v.val)‖ := by rw [norm_sub_rev]
        _ ≤ C * (C * (L⁻¹ ^ 4 * ‖movingCorePower J 16 v‖)) :=
          mul_le_mul_of_nonneg_left (tail v) hC₀
        _ ≤ C * (C * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hMono 16 128 (by decide) v) (pow_nonneg hInv _)) hC₀) hC₀
        _ = _ := by ring
    have hOutputTerm (k : ℕ) (hk : k < 4) : ‖s^k • D (A k v)‖ ≤ C*C*B := by
      have hGraph : ‖movingCorePower J 16 (A k v)‖ ≤ C * ‖movingCorePower J 128 v‖ :=
        (hA k (by omega) 16 (by decide) v).trans
          (mul_le_mul_of_nonneg_left (hMono _ _ (by omega) v) hC₀)
      rw [norm_smul, norm_pow, hs]
      calc
        _ ≤ ‖D (A k v)‖ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (pow_le_one₀ hInv hInv₁) (norm_nonneg (D (A k v)))
        _ ≤ C * (L⁻¹^4 * ‖movingCorePower J 16 (A k v)‖) := by
          change ‖P (V (A k v).val) - V (A k v).val‖ ≤ _
          rw [norm_sub_rev]
          exact tail (A k v)
        _ ≤ C * (L⁻¹^4 * (C * ‖movingCorePower J 128 v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGraph (pow_nonneg hInv _)) hC₀
        _ = _ := by dsimp [B, weight]; ring
    have hOutput : ‖PW (Short v) - W (Short v)‖ ≤ 4 * (C*C*B) := by
      change ‖D (Short v)‖ ≤ _
      rw [hShort]
      simpa only [Finset.card_range, Nat.cast_ofNat] using hSumBound D (Finset.range 4) v
        (C*C*B) (fun k hk => hOutputTerm k (Finset.mem_range.mp hk))
    change ‖(P*T*P) (V v.val) - W (Short v)‖ ≤ ((d : ℝ)+16)*C*C*B
    calc
      _ ≤ ‖(P*T*P) (V v.val) - F v‖ + ‖E v‖ + ‖PW (Short v) - W (Short v)‖ := by
        have hstep := norm_sub_le_norm_sub_add_norm_sub ((P*T*P) (V v.val)) (F v) (W (Short v))
        have hstep' := norm_sub_le_norm_sub_add_norm_sub (F v) (PW (Short v)) (W (Short v))
        change ‖F v - W (Short v)‖ ≤ ‖E v‖ + ‖PW (Short v) - W (Short v)‖ at hstep'
        linarith
      _ ≤ C*C*B + ((d : ℝ)+6)*C*B + 4*(C*C*B) :=
        add_le_add (add_le_add hInput hOneSided) hOutput
      _ ≤ C*C*B + ((d : ℝ)+6)*(C*C)*B + 4*(C*C*B) := by
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC₂ (by positivity)) hB)) le_rfl
      _ = ((d : ℝ)+11)*C*C*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hC₀) hC₀) hB

end QG.Scalar.Fields
