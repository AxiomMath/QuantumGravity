import QG.Scalar.Fields.Newton.Spin.NewtonSpinCore
import QG.Scalar.Fields.Newton.Spin.ShortSpinTail

/-! The projected coherent spin polynomial at an arbitrary short weight. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- Extend the projected coherent identity to the common energy domain.
On the low spectral part the full nonconstant polynomial supplies the
weighted column. On the high part the physical operator and scalar are bounded. -/
theorem short_spin_compress {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r → L ≤ (j+1 : ℝ)*r →
      ∀ {f : Amp}, Amplitude f →
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
        normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j+1 →
        let e := normAmp (toEnergy c f)^2
        c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
        let J := S.jointEnergy c.hbar 1
        let V := (S.displacement (L • f)).trans (S.scaling L)
        let P := (S.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
        ∀ (T : Op H) (A : ℕ → Module.End ℂ (movingEnergyCore J)) {d : ℕ}, 4 ≤ d →
          ∀ {C b : ℝ}, M ≤ C → ‖T‖ ≤ C → |b| ≤ C → A 0 = (b : ℂ) • 1 →
          (∀ k ≤ d, ∀ m : ℕ, m ≤ 32 * (q + 1) → movingCoreBound (A k) m (m + 32*k) C) →
          (∀ {g : Amp}, Amplitude g → ∀ v : movingEnergyCore J, v.val = S.expVec g →
            P (T (V v.val)) = P (V ((∑ k ∈ Finset.range (d+1), ((L⁻¹ : ℝ) : ℂ)^k • A k) v).val)) →
          ShortJet J V (P*T*P) L b q (((d : ℝ)+4)*C*C) := by
  obtain ⟨M₀, hM₀, tail₀⟩ := short_spin_tail S c j ha q q (Nat.le_succ q)
  obtain ⟨M₁, _, tail₁⟩ := short_spin_tail S c j ha q (q+1) le_rfl
  refine ⟨max M₀ M₁, hM₀.trans (le_max_left _ _), ?_⟩
  intro L r hL hr hRatio f hf hfW hfE hLabel e hLow hUpper J V P T A d hd C b hMC hT hb h0 hA hCoherent
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hM₀C := (le_max_left M₀ M₁).trans hMC
  have hM₁C := (le_max_right M₀ M₁).trans hMC
  have hC : 1 ≤ C := hM₀.trans hM₀C
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have hWeight (m : ℕ) (v : movingEnergyCore J) : 0 ≤ shortWeight J L m v :=
    mul_nonneg (pow_nonneg hInv _) (norm_nonneg _)
  have hTail₀ (v : movingEnergyCore J) : ‖V v.val - P (V v.val)‖ ≤ C * shortWeight J L q v :=
    (tail₀ hL hr hRatio hf hfW hfE hLabel hLow hUpper v).trans
      (mul_le_mul_of_nonneg_right hM₀C (hWeight q v))
  have hTail₁ (v : movingEnergyCore J) : ‖V v.val - P (V v.val)‖ ≤ C * shortWeight J L (q+1) v :=
    (tail₁ hL hr hRatio hf hfW hfE hLabel hLow hUpper v).trans
      (mul_le_mul_of_nonneg_right hM₁C (hWeight (q+1) v))
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hP : ‖P‖ ≤ 1 := by
    have hIdem : IsIdempotentElem P := by
      show P * P = P
      dsimp only [P]
      rw [← (S.fock c.hbar).energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    exact IsStarProjection.norm_le _ ⟨hIdem, (S.fock c.hbar).energy.symm _ measurableSet_Iic⟩
  have hPApply (u : H.E) : ‖P u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP u
  let s : ℂ := (L⁻¹ : ℝ)
  let term (k : ℕ) := s^k • A k
  let B : Module.End ℂ (movingEnergyCore J) := ∑ k ∈ Finset.range (d+1), term k
  let W := V.toLinearMap.comp (movingEnergyCore J).subtype
  let Q := P.toLinearMap.comp (T.toLinearMap.comp W) - P.toLinearMap.comp (W.comp B)
  let D := ∑ k ∈ Finset.range (d+1), C
  have hs : ‖s‖ ≤ 1 := by
    rw [show ‖s‖ = L⁻¹ from Complex.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hL))]
    exact inv_le_one_of_one_le₀ hL
  have hB : movingCoreBound B 0 (32*d) D := by
    apply movingCoreBound_sum (Finset.range (d+1)) (fun k => s^k • A k) (fun _ => C)
    intro k hk
    have hk' : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hDegree : 32*k ≤ 32*d := Nat.mul_le_mul_left _ hk'
    apply movingCoreBound_mono_input hJ hDegree hC₀
    apply movingCoreBound_mono _ (movingCoreBound_smul (s^k) (by
      simpa only [Nat.zero_add] using hA k hk' 0 (Nat.zero_le _)))
    simpa only [norm_pow, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg s) hs (n := k)) hC₀
  have hZero (v : movingEnergyCore J) : movingCorePower J 0 v = v.val :=
    ((powerZero J _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph J 0 v)).symm
  have hInput (v : movingEnergyCore J) : ‖v.val‖ ≤ ‖movingCorePower J (32*d) v‖ := by
    have hOrder : (0 : ℝ) ≤ ((32*d : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨z, hz, hzN⟩ := powerMono hJ hOrder (movingCorePower_graph J (32*d) v)
    rwa [← (powerZero J _ _).mp hz] at hzN
  have hQBound (v : movingEnergyCore J) : ‖Q v‖ ≤ (C+D) * ‖movingCorePower J (32*d) v‖ := by
    have hLeft : ‖P (T (V v.val))‖ ≤ C * ‖movingCorePower J (32*d) v‖ := by
      refine (hPApply _).trans ((T.le_of_opNorm_le hT _).trans ?_)
      rw [V.norm_map]
      exact mul_le_mul_of_nonneg_left (hInput v) hC₀
    have hRight : ‖P (V (B v).val)‖ ≤ D * ‖movingCorePower J (32*d) v‖ := by
      refine (hPApply _).trans ?_
      rw [V.norm_map, ← hZero]
      exact hB v
    change ‖P (T (V v.val)) - P (V (B v).val)‖ ≤ _
    exact ((norm_sub_le _ _).trans (add_le_add hLeft hRight)).trans_eq (add_mul _ _ _).symm
  have hQZero := newton_spin_core S c.quantum Q (32*d) (C+D) hQBound (by
    intro z _ v hz
    change P (T (V v.val)) - P (V (B v).val) = 0
    exact sub_eq_zero.mpr (hCoherent (amplitude_valid c.quantum z) v hz))
  have hEq (v : movingEnergyCore J) : P (T (V v.val)) = P (V (B v).val) :=
    sub_eq_zero.mp (hQZero v)
  have hOp : ‖P * T * P‖ ≤ C := by
    calc
      _ ≤ ‖P * T‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ ‖P * T‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (norm_nonneg (P*T))
      _ ≤ ‖P‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ C := by simpa only [one_mul] using mul_le_mul hP hT (norm_nonneg T) zero_le_one
  let price := ((d : ℝ) + 4) * C * C
  have hDegree : 1 ≤ (d : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hPrice : C ≤ price := by
    have h := mul_le_mul_of_nonneg_right hDegree hC₀
    exact (by simpa only [one_mul] using h :
      C ≤ ((d : ℝ) + 4) * C).trans (le_mul_of_one_le_right (by positivity) hC)
  refine ⟨hOp.trans hPrice, hb.trans hPrice, ?_⟩
  intro v
  let x := shortWeight J L (q+1) v
  have hx : 0 ≤ x := hWeight _ _
  obtain ⟨l, h, hv, hl, hh⟩ := newton_jet_split J hJ hL (q+1) v
  let I := Finset.Ico 1 (d+1)
  let w : movingEnergyCore J := (∑ k ∈ I, term k) l
  have hCard : (I.card : ℝ) = d := by simp [I, Nat.card_Ico]
  have hsNorm : ‖s‖ = L⁻¹ := Complex.norm_of_nonneg hInv
  have hTerm (k : ℕ) (hk : k ∈ I) :
      L⁻¹ ^ q * ‖movingCorePower J (32*q) (term k l)‖ ≤ C*x := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    have hOrder : 32*q ≤ 32*(q+1) := by omega
    have hGraph := hA k (by omega) (32*q) hOrder l
    rw [← Nat.mul_add] at hGraph
    calc
      _ = L⁻¹ ^ (q+k) * ‖movingCorePower J (32*q) (A k l)‖ := by
        simp only [term, LinearMap.smul_apply, map_smul, norm_smul, norm_pow, hsNorm, pow_add, mul_assoc]
      _ ≤ L⁻¹ ^ (q+k) * (C * ‖movingCorePower J (32*(q+k)) l‖) :=
        mul_le_mul_of_nonneg_left hGraph (pow_nonneg hInv _)
      _ = C * shortWeight J L (q+k) l := by dsimp [shortWeight]; ring
      _ ≤ C*x := mul_le_mul_of_nonneg_left (hl (q+k) (by omega)) hC₀
  have hW : shortWeight J L q w ≤ (d : ℝ)*C*x := by
    simp only [shortWeight, w, LinearMap.sum_apply, map_sum]
    calc
      _ ≤ L⁻¹ ^ q * ∑ k ∈ I, ‖movingCorePower J (32*q) (term k l)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hInv _)
      _ = ∑ k ∈ I, L⁻¹ ^ q * ‖movingCorePower J (32*q) (term k l)‖ := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ I, C*x := Finset.sum_le_sum hTerm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hCard]; ring
  have hBsplit : B = term 0 + ∑ k ∈ I, term k := by
    change (∑ k ∈ Finset.range (d+1), term k) = _
    rw [← Finset.sum_range_add_sum_Ico term (by omega : 1 ≤ d+1), Finset.sum_range_one]
  have hPoly : B l = (b : ℂ) • l + w := by
    rw [hBsplit, LinearMap.add_apply]
    simp only [term, pow_zero, one_smul, h0, LinearMap.smul_apply, Module.End.one_apply, w]
  have hPolyOut : P (T (V l.val)) = P (b • V l.val + V w.val) := by
    rw [hEq l, hPoly]
    change P (V (((b : ℂ) • l.val) + w.val)) = _
    rw [map_add V, map_smul, Complex.coe_smul]
  have hCutL : ‖V l.val - P (V l.val)‖ ≤ C*x :=
    (hTail₁ l).trans (mul_le_mul_of_nonneg_left (hl (q+1) le_rfl) hC₀)
  have hCutW : ‖V w.val - P (V w.val)‖ ≤ C*((d : ℝ)*C*x) :=
    (hTail₀ w).trans (mul_le_mul_of_nonneg_left hW hC₀)
  have hInput : ‖(P*T*P) (V l.val) - P (T (V l.val))‖ ≤ C*(C*x) := by
    change ‖P (T (P (V l.val))) - P (T (V l.val))‖ ≤ _
    rw [← map_sub P, ← map_sub T]
    calc
      _ ≤ ‖T (P (V l.val) - V l.val)‖ := hPApply _
      _ ≤ C * ‖P (V l.val) - V l.val‖ := T.le_of_opNorm_le hT _
      _ ≤ _ := by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hCutL hC₀
  have hOutput : ‖P (b • V l.val + V w.val) - (b • V l.val + V w.val)‖ ≤
      C*(C*x) + C*((d : ℝ)*C*x) := by
    have hPSmul : P (b • V l.val) = b • P (V l.val) := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    have hSub : P (b • V l.val + V w.val) - (b • V l.val + V w.val) =
        b • (P (V l.val) - V l.val) + (P (V w.val) - V w.val) := by
      rw [map_add P, hPSmul, smul_sub]
      abel
    rw [hSub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hCutL hC₀)
    · rw [norm_sub_rev]
      exact hCutW
  let G := (P*T*P).toLinearMap.comp W - (b : ℂ) • W
  have hG (u : movingEnergyCore J) : G u = (P*T*P) (V u.val) - b • V u.val := by
    change (P*T*P) (V u.val) - (b : ℂ) • V u.val = _
    rw [Complex.coe_smul]
  have hLowBound : ‖G l - W w‖ ≤ ((d : ℝ)+2)*C*C*x := by
    rw [hG, sub_sub]
    change ‖(P*T*P) (V l.val) - (b • V l.val + V w.val)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P (T (V l.val))) _).trans ?_
    have hOutput' : ‖P (T (V l.val)) - (b • V l.val + V w.val)‖ ≤
        C*(C*x) + C*((d : ℝ)*C*x) := by
      rw [hPolyOut]
      exact hOutput
    exact (add_le_add hInput hOutput').trans_eq (by ring)
  have hHighNorm : ‖h.val‖ ≤ x := by
    simpa only [x, shortWeight, pow_zero, Nat.mul_zero, hZero, one_mul] using hh 0 (Nat.zero_le _)
  have hHighBound : ‖G h‖ ≤ 2*C*x := by
    rw [hG]
    calc
      _ ≤ ‖(P*T*P) (V h.val)‖ + ‖b • V h.val‖ := norm_sub_le _ _
      _ ≤ C * ‖V h.val‖ + C * ‖V h.val‖ :=
        add_le_add ((P*T*P).le_of_opNorm_le hOp _) (by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      _ ≤ C*x + C*x := by
        rw [V.norm_map]
        exact add_le_add (mul_le_mul_of_nonneg_left hHighNorm hC₀) (mul_le_mul_of_nonneg_left hHighNorm hC₀)
      _ = _ := by ring
  refine ⟨w, ?_, ?_⟩
  · change ‖(P*T*P) (V v.val) - (b • V v.val + V w.val)‖ ≤ price*x
    calc
      _ = ‖(G l - W w) + G h‖ := by
        rw [← sub_sub, ← hG, hv, map_add G]
        change ‖G l + G h - W w‖ = _
        congr 1
        abel
      _ ≤ ‖G l - W w‖ + ‖G h‖ := norm_add_le _ _
      _ ≤ ((d : ℝ)+2)*C*C*x + 2*C*x := add_le_add hLowBound hHighBound
      _ ≤ ((d : ℝ)+2)*C*C*x + 2*C*C*x := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hC) hx
      _ = _ := by dsimp [price]; ring
  · have hWCoeff : (d : ℝ)*C ≤ price := by
      refine (mul_le_mul_of_nonneg_right ?_ hC₀).trans (le_mul_of_one_le_right (by positivity) hC)
      exact le_add_of_nonneg_right (by positivity)
    exact hW.trans (mul_le_mul_of_nonneg_right hWCoeff hx)

end QG.Scalar.Fields
