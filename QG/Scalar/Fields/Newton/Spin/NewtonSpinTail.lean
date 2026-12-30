import QG.Scalar.Fields.Newton.Activation.NewtonJetEnergyCut
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! The incident tail at the upper physical energy cut on the Newton spin column. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- At a fixed stage the near-band tail costs four inverse powers of the
dilation and only the sixteenth shifted joint-energy norm. -/
theorem newton_spin_tail {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (1 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r → L ≤ (j+1 : ℝ)*r →
      ∀ {f : Amp}, Amplitude f →
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
        normAmp (weightAmp (labelWeight 322) f) ≤ j+1 →
        let e := normAmp (toEnergy c f)^2
        c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
        let J := S.jointEnergy c.hbar 1
        let V := (S.displacement (L • f)).trans (S.scaling L)
        let P := (S.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
        ∀ v : movingEnergyCore J, ‖V v.val - P (V v.val)‖ ≤ C*(L⁻¹^4 * ‖movingCorePower J 16 v‖) := by
  let q : ℝ := j+1
  have hq : 0 < q := by dsimp [q]; positivity
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let b := c.mass*a / (4*q)
  have hb : 0 < b := div_pos (mul_pos hMass ha) (by positivity)
  obtain ⟨M, hLate⟩ := eventually_atTop.mp (newton_jet_energy_cut (c := c) S ha hb)
  let L₀ := max 1 (max M (q^4))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  let C := 2 * L₀^4
  have hC : 1 ≤ C :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_mul_of_one_le_right two_pos.le (one_le_pow₀ hL₀))
  refine ⟨C, hC, ?_⟩
  intro L r hL hr hRatio f hf hfW hfE h322 e hLow hUpper J V P v
  have hLpos := zero_lt_one.trans_le hL
  by_cases hLarge : L₀ ≤ L
  · have hqL : q^4 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLarge)
    have hSize : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) := by
      have hLower := (QG.Scalar.Laboratory.newton_lower_label (show 17 ≤ 322 by decide) hf (hfW 322)).2
      refine hLower.trans (h322.trans ?_)
      change q ≤ L^(1/4 : ℝ)
      calc
        _ = (q^4)^(1/4 : ℝ) := by
          rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq.le]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hqL (by norm_num)
    have hbL : b * L ≤ c.mass*a*r/4 := by
      calc
        _ ≤ b * (q*r) := mul_le_mul_of_nonneg_left hRatio hb.le
        _ = _ := by
          dsimp only [b]
          field_simp [hq.ne']
    have hbE : b ≤ e := by
      apply (mul_le_mul_iff_right₀ hLpos).mp
      linarith only [hbL, hLow]
    have hML : M ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
    let w := newtonJointToFree S c v
    have hw := movingCorePower_graph (S.fock c.hbar).energy 16 w
    have hTail := (hLate L hML hf hfW hfE hSize hbE (zero_lt_one.trans_le hr) hw).1 hUpper
    have hDecay : (L^10)⁻¹ ≤ L⁻¹^4 := by
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hLpos _) (pow_le_pow_right₀ hL (by decide))
    calc
      ‖V v.val - P (V v.val)‖ ≤ (L^10)⁻¹ * ‖movingCorePower (S.fock c.hbar).energy 16 w‖ := hTail
      _ ≤ L⁻¹^4 * ‖movingCorePower J 16 v‖ :=
        mul_le_mul hDecay (newton_joint_to_free_power S c 16 v) (norm_nonneg _) (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  · have hProjection : ‖P (V v.val)‖ ≤ ‖V v.val‖ :=
      (fromSpectral (S.fock c.hbar).energy).toEvents.contract measurableSet_Iic _
    have hNorm : ‖v.val‖ ≤ ‖movingCorePower J 16 v‖ := by
      obtain ⟨w, hw, hwN⟩ := powerMono (S.joint_nonnegative c.quantum zero_le_one)
        (by norm_num : (0 : ℝ) ≤ (16 : ℕ)) (movingCorePower_graph J 16 v)
      rwa [← (powerZero J _ _).mp hw] at hwN
    have hCoeff : 2 ≤ C * L⁻¹^4 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hLpos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le (le_of_not_ge hLarge) _) two_pos.le
    calc
      ‖V v.val - P (V v.val)‖ ≤ ‖V v.val‖ + ‖P (V v.val)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖V v.val‖ := by rw [two_mul]; exact add_le_add le_rfl hProjection
      _ = 2 * ‖v.val‖ := by rw [V.norm_map]
      _ ≤ 2 * ‖movingCorePower J 16 v‖ := mul_le_mul_of_nonneg_left hNorm two_pos.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

end QG.Scalar.Fields
