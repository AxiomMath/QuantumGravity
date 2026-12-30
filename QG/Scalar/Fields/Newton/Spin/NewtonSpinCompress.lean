import QG.Scalar.Fields.Newton.Spin.NewtonSpinCore
import QG.Scalar.Fields.Newton.Spin.NewtonSpinTruncate
import QG.Scalar.Fields.Newton.Spin.NewtonSpinTail

/-! The projected coherent spin polynomial gives a cubic jet on the physical cut. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The coherent projected identity extends to the common energy domain
and supplies the jet estimate on the physically compressed operator. -/
theorem newton_spin_compress {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ M ≥ (1 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r → L ≤ (j+1 : ℝ)*r →
      ∀ {f : Amp}, Amplitude f →
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
        normAmp (weightAmp (labelWeight 322) f) ≤ j+1 →
        let e := normAmp (toEnergy c f)^2
        c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
        let J := S.jointEnergy c.hbar 1
        let V := (S.displacement (L • f)).trans (S.scaling L)
        let P := (S.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
        ∀ (T : Op H) (A : ℕ → Module.End ℂ (movingEnergyCore J)) {d : ℕ}, 4 ≤ d →
          ∀ {C b : ℝ}, M ≤ C → ‖T‖ ≤ C → |b| ≤ C → A 0 = (b : ℂ) • 1 →
          (∀ k ≤ d, ∀ m : ℕ, m ≤ 320 → movingCoreBound (A k) m (m + 32*k) C) →
          (∀ {g : Amp}, Amplitude g → ∀ v : movingEnergyCore J, v.val = S.expVec g →
            P (T (V v.val)) = P (V ((∑ k ∈ Finset.range (d+1), ((L⁻¹ : ℝ) : ℂ)^k • A k) v).val)) →
          NewtonJetBounds V (P*T*P) L b (A 1) (A 2) (A 3) (((d : ℝ)+16)*C*C) := by
  obtain ⟨M, hM, tail⟩ := newton_spin_tail S c j ha
  refine ⟨M, hM, ?_⟩
  intro L r hL hr hRatio f hf hfW hfE h322 e hLow hUpper J V P T A d hd C b hMC hT hb h0 hA hCoherent
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hC : 1 ≤ C := hM.trans hMC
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
  let B : Module.End ℂ (movingEnergyCore J) := ∑ k ∈ Finset.range (d+1), s^k • A k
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
      simpa only [Nat.zero_add] using hA k hk' 0 (by decide)))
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
  refine newton_spin_truncate J hJ V P T A hd hC hL hP hT hb h0 hA ?_ hEq
  intro v
  exact (tail hL hr hRatio hf hfW hfE h322 hLow hUpper v).trans
    (mul_le_mul_of_nonneg_right hMC (by positivity))

end QG.Scalar.Fields
