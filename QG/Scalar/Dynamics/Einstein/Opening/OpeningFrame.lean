import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! The unit-energy shell frame of a scaled opening direction. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- At radius `L*b^2`, the scaled opening direction has unit shell energy,
and the incident column is obtained by scaling the original graph vector. -/
theorem opening_unit_frame {c : Constants} {H : Hilbert} (S : Sectors H)
    {L b : ℝ} (hL : 1 ≤ L) (hb : 0 < b) (h₁ : b ≤ 1)
    (hFloor : L^(-1/10000:ℝ) ≤ b^2) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ j, Amplitude (weightAmp (labelWeight j) f))
    (hEnergy : normAmp (toEnergy c f)^2 = 1)
    (hSize : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/10000:ℝ)) :
    let T := L*b^2
    let g := b • f
    let k := newtonShellLabel g L T
    L^(9999/10000:ℝ) ≤ T ∧ T ≤ L ∧ Amplitude g ∧ normAmp (toEnergy c g)^2 = b^2 ∧
      Amplitude k ∧ (∀ j, Amplitude (weightAmp (labelWeight j) k)) ∧
      X 2 (toEnergy c k) ∧ normAmp (toEnergy c k)^2 = 1 ∧
      normAmp (weightAmp (labelWeight 17) k) ≤ T^(1/1024:ℝ) ∧
      ∀ {v : H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
        let z := S.scaling (L/T) v
        (S.fock c.hbar).energy.graphBound 16 z N ∧ ‖z‖ = ‖v‖ ∧
          S.scaling T (S.displacement (T • k) z) = S.scaling L (S.displacement (L • g) v) := by
  intro T g k
  have hL₀ := zero_lt_one.trans_le hL
  have hb₂ : 0 < b^2 := pow_pos hb _
  have hT : 0 < T := mul_pos hL₀ hb₂
  have hTLower : L^(9999/10000:ℝ) ≤ T := calc
    _ = L * L^(-1/10000:ℝ) := by
      rw [show (9999/10000:ℝ) = -1/10000 + 1 by norm_num, Real.rpow_add_one hL₀.ne']
      exact mul_comm _ _
    _ ≤ T := mul_le_mul_of_nonneg_left hFloor hL₀.le
  have hTUpper : T ≤ L :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le h₁) hL₀.le).trans_eq (mul_one L)
  let q := L/T
  have hq : 1 ≤ q := (one_le_div hT).mpr hTUpper
  have hq₀ := zero_lt_one.trans_le hq
  have hqEq : q = (b^2)⁻¹ := by
    change L/(L*b^2) = _
    field_simp [hL₀.ne', hb₂.ne']
  have hqUpper : q ≤ L^(1/10000:ℝ) := calc
    q = (b^2)⁻¹ := hqEq
    _ ≤ (L^(-1/10000:ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hL₀ _) hFloor
    _ = _ := by
      rw [← Real.rpow_neg hL₀.le]
      congr 1
      ring
  have hg : Amplitude g := line_valid hf b
  have hgW (j : ℕ) : Amplitude (weightAmp (labelWeight j) g) := by
    change Amplitude (weightAmp (labelWeight j) (b • f))
    rw [weightAmp_real_smul]
    exact line_valid (hfW j) b
  have hfE : Amplitude (toEnergy c f) := by
    have hZero : xWeight 0 (toEnergy c f) = toEnergy c f := by
      funext p
      simp [xWeight, weightedAmp]
    simpa only [X, hZero] using (QG.Scalar.Laboratory.newton_energy_label c 0 hf (hfW 1)).1
  have hgE : toEnergy c g = b • toEnergy c f := by
    funext p
    exact smul_comm (Real.sqrt (c.hbar * ‖p‖)) b (f p)
  have hgEnergy : normAmp (toEnergy c g)^2 = b^2 := by
    rw [hgE, normAmp_real_smul _ hfE, abs_of_pos hb, mul_pow, hEnergy, mul_one]
  obtain ⟨hk, _, hkEnergy⟩ := newton_shell_label_spec hL₀ hT hg (hgE ▸ line_valid hfE b)
  have hkUnit : normAmp (toEnergy c k)^2 = 1 := by
    change normAmp (toEnergy c (newtonShellLabel g L T))^2 = 1
    rw [hkEnergy, hgEnergy, show L/T = (b^2)⁻¹ from hqEq, inv_mul_cancel₀ hb₂.ne']
  have hDilation (j : ℕ) := response_dilated_label_weight_bound hq hg j (hgW j)
  have hkW (j : ℕ) : Amplitude (weightAmp (labelWeight j) k) := by
    change Amplitude (weightAmp (labelWeight j) (q • dilate q g))
    rw [weightAmp_real_smul]
    exact line_valid (hDilation j).1 q
  have hgSize : normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/10000:ℝ) := by
    change normAmp (weightAmp (labelWeight 17) (b • f)) ≤ _
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfW 17), abs_of_pos hb]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁).trans hSize
  have hkSize : normAmp (weightAmp (labelWeight 17) k) ≤ T^(1/1024:ℝ) := by
    change normAmp (weightAmp (labelWeight 17) (q • dilate q g)) ≤ _
    rw [weightAmp_real_smul, normAmp_real_smul _ (hDilation 17).1, abs_of_pos hq₀]
    calc
      _ ≤ q * (q * normAmp (weightAmp (labelWeight 17) g)) :=
        mul_le_mul_of_nonneg_left (hDilation 17).2 hq₀.le
      _ ≤ L^(1/10000:ℝ) * (L^(1/10000:ℝ) * L^(1/10000:ℝ)) := by
        have hgNorm : 0 ≤ normAmp (weightAmp (labelWeight 17) g) := Real.sqrt_nonneg _
        gcongr
      _ = L^(3/10000:ℝ) := by rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num
      _ ≤ (L^(9999/10000:ℝ))^(1/1024:ℝ) := by
        rw [← Real.rpow_mul hL₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hTLower (by norm_num)
  refine ⟨hTLower, hTUpper, hg, hgEnergy, hk, hkW,
    (QG.Scalar.Laboratory.newton_energy_label c 2 hk (hkW 3)).1, hkUnit, hkSize, ?_⟩
  intro v N hv z
  obtain ⟨y, hy, hyN⟩ := hv
  have hz := newton_shell_dilation_graph S hL₀ hT le_rfl (by simpa only [one_mul] using hTUpper) hy
  obtain ⟨w, hw, hwN⟩ := hz
  refine ⟨⟨w, hw, (by simpa only [one_pow, one_mul] using hwN : ‖w‖ ≤ ‖y‖).trans hyN⟩,
    (S.scaling (L/T)).norm_map v, ?_⟩
  have hColumn := congrArg (S.scaling T) (newton_shell_dilation S hL₀ hT hg v)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hColumn.symm

end QG.Scalar.Dynamics.Einstein
