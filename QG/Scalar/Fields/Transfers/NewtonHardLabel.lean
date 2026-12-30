import QG.Canonical.CellRegion
import QG.Scalar.Fields.Transfers.MovingOrderedWaitHard
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Polynomial bounds for the hard weight pulled back along the free dilation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- For dyads bounded by `B * L`, the hard weight in comoving variables
starts above the square-root scale and has the stated weighted label bounds. -/
theorem newton_hard_label (c : Constants) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, CellRegion.scale i ≤ B * L →
      let w := fun k : Space3 =>
        movingOrderedWait_hardWeight (c.hbar / c.mass) (CellRegion.scale i) (L⁻¹ • k)
      (∀ k, 0 ≤ w k ∧ w k ≤ (L^8)⁻¹ * (c.hbar * ‖k‖)^16) ∧
        ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
          let g := weightAmp w f
          Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
            Amplitude (weightAmp w (weightAmp (labelWeight 1) f)) ∧
            normAmp g ≤ c.hbar^16 * (L^8)⁻¹ * normAmp (weightAmp (labelWeight 17) f) ∧
            normAmp (weightAmp (labelWeight 1) g) ≤
              c.hbar^16 * (L^8)⁻¹ * normAmp (weightAmp (labelWeight 17) f) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let C : ℝ := c.mass * B ^ (-(1 / 3) : ℝ)
  have hC : 0 < C := mul_pos hMass (Real.rpow_pos_of_pos hB _)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually_ge_atTop C⁻¹]
    with L hL hLarge
  intro i hi w
  let r := CellRegion.scale i
  have hr : 0 < r := by unfold r CellRegion.scale; positivity
  have hCoefficient : 1 ≤ C * L ^ (1 / 6 : ℝ) := by
    calc
      1 = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hLarge hC.le
  have hPowers : L ^ (1 / 2 : ℝ) * L ^ (1 / 6 : ℝ) = L * L ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hL, mul_comm L, ← Real.rpow_add_one hL.ne']
    norm_num
  have hThreshold : L ^ (1 / 2 : ℝ) ≤ L * c.mass * r ^ (-(1 / 3) : ℝ) := by
    calc
      _ ≤ L ^ (1 / 2 : ℝ) * (C * L ^ (1 / 6 : ℝ)) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hL.le _) hCoefficient
      _ = C * (L ^ (1 / 2 : ℝ) * L ^ (1 / 6 : ℝ)) := by ring
      _ = L * c.mass * (B * L) ^ (-(1 / 3) : ℝ) := by
        rw [hPowers, Real.mul_rpow hB.le hL.le]
        unfold C
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hi (by norm_num)) (mul_nonneg hL.le hMass.le)
  have hWeight (k : Space3) : 0 ≤ w k ∧ w k ≤ (L^8)⁻¹ * (c.hbar * ‖k‖)^16 := by
    let hard : Set Space3 := {p | r ^ (-(1 / 3) : ℝ) ≤ c.hbar / c.mass * ‖p‖}
    change 0 ≤ hard.indicator (fun _ => 1) (L⁻¹ • k) ∧
      hard.indicator (fun _ => 1) (L⁻¹ • k) ≤ (L^8)⁻¹ * (c.hbar * ‖k‖)^16
    by_cases hk : L⁻¹ • k ∈ hard
    · rw [indicator_of_mem hk]
      refine ⟨zero_le_one, ?_⟩
      change r ^ (-(1 / 3) : ℝ) ≤ c.hbar / c.mass * ‖L⁻¹ • k‖ at hk
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hL.le)] at hk
      have hEdge : L * c.mass * r ^ (-(1 / 3) : ℝ) ≤ c.hbar * ‖k‖ := by
        calc
          _ ≤ (L * c.mass) * (c.hbar / c.mass * (L⁻¹ * ‖k‖)) :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg hL.le hMass.le)
          _ = _ := by field_simp [hL.ne', hMass.ne']
      have hPower : L^8 ≤ (c.hbar * ‖k‖)^16 := by
        calc
          _ = (L ^ (1 / 2 : ℝ))^16 := by
            rw [← Real.rpow_mul_natCast hL.le]
            norm_num
          _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL.le _) (hThreshold.trans hEdge) 16
      calc
        1 = (L^8)⁻¹ * L^8 := (inv_mul_cancel₀ (pow_ne_zero _ hL.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hPower (inv_nonneg.mpr (pow_nonneg hL.le _))
    · rw [indicator_of_notMem hk]
      exact ⟨le_rfl, mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le _))
        (pow_nonneg (mul_nonneg c.quantum.le (norm_nonneg k)) _)⟩
  refine ⟨hWeight, ?_⟩
  intro f hf hfW g
  let K := c.hbar^16 * (L^8)⁻¹
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg c.quantum.le _) (inv_nonneg.mpr (pow_nonneg hL.le _))
  have hw : Measurable w :=
    (movingOrderedWait_hardWeight_measurable (c.hbar / c.mass) r).comp (by fun_prop)
  have hRadial (k : Space3) : w k ≤ K * ‖k‖^16 := by
    calc
      _ ≤ (L^8)⁻¹ * (c.hbar * ‖k‖)^16 := (hWeight k).2
      _ = _ := by unfold K; rw [mul_pow]; ring
  have hLabel (k : Space3) : ‖k‖^16 * labelWeight 1 k ≤ labelWeight 17 k := by
    calc
      _ ≤ (1 + ‖k‖)^16 * labelWeight 1 k :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg k) (le_add_of_nonneg_left zero_le_one) _)
          (labelWeight_nonneg 1 k)
      _ = _ := by unfold labelWeight; rw [pow_one, ← mul_assoc, ← pow_succ]
  have hBase := weightAmp_budget hf hw (hfW 17) hK fun k => by
    rw [abs_of_nonneg (hWeight k).1, abs_of_nonneg (labelWeight_nonneg 17 k)]
    have hNorm : ‖k‖^16 ≤ ‖k‖^16 * labelWeight 1 k :=
      le_mul_of_one_le_right (pow_nonneg (norm_nonneg k) _) (labelWeight_ge_one 1 k)
    exact (hRadial k).trans (mul_le_mul_of_nonneg_left (hNorm.trans (hLabel k)) hK)
  have hWeighted := weightAmp_budget (w := fun k => w k * labelWeight 1 k) hf
    (hw.mul (LabelBounds.measurable_labelWeight 1)) (hfW 17) hK fun k => by
      rw [abs_of_nonneg (mul_nonneg (hWeight k).1 (labelWeight_nonneg 1 k)),
        abs_of_nonneg (labelWeight_nonneg 17 k)]
      calc
        _ ≤ (K * ‖k‖^16) * labelWeight 1 k :=
          mul_le_mul_of_nonneg_right (hRadial k) (labelWeight_nonneg 1 k)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLabel k) hK
  have hFirst : weightAmp (labelWeight 1) g = weightAmp (fun k => w k * labelWeight 1 k) f := by
    funext k
    simp only [g, weightAmp, smul_smul, Complex.ofReal_mul, mul_comm]
  have hSecond : weightAmp w (weightAmp (labelWeight 1) f) =
      weightAmp (fun k => w k * labelWeight 1 k) f := by
    funext k
    simp only [weightAmp, smul_smul, Complex.ofReal_mul]
  rw [hFirst, hSecond]
  exact ⟨hBase.1, hWeighted.1, hWeighted.1, hBase.2, hWeighted.2⟩

end QG.Scalar.Fields
