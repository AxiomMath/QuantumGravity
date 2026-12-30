import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Decay of the energy coordinates from the small scaled frequency band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Einstein
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private theorem frame_energy_band (c : Constants) {l : ℝ} (hl : 0 < l) (f : Amp) :
    normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l f)) =
      normAmp ({k : Space3 | c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖k‖}.indicator f) := by
  let U := {k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}
  let V := {k : Space3 | c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖k‖}
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hUnits : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  have hScale : l^(-(5/4):ℝ) * l = l^(-1/4:ℝ) := by
    calc
      l^(-(5/4):ℝ) * l = l^(-(5/4):ℝ) * l^(1:ℝ) := by rw [Real.rpow_one]
      _ = l^(-1/4:ℝ) := by rw [← Real.rpow_add hl]; norm_num
  have hMem (k : Space3) : l • k ∈ V ↔ k ∈ U := by
    change c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖l • k‖ ↔
      l^(-(5/4):ℝ) ≤ c.length * ‖k‖
    rw [norm_smul, Real.norm_of_nonneg hl.le, ← hUnits, ← hScale]
    rw [show c.mass * c.length * (l * ‖k‖) = c.mass * l * (c.length * ‖k‖) by ring,
      show c.mass * (l^(-(5/4):ℝ) * l) = c.mass * l * l^(-(5/4):ℝ) by ring]
    exact mul_le_mul_iff_right₀ (mul_pos hm hl)
  have hDilation : U.indicator (dilate l f) = dilate l (V.indicator f) := by
    funext k i
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk, dilate, dilate, indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk, dilate, indicator_of_notMem (mt (hMem k).mp hk)]
      simp
  change normAmp (U.indicator (dilate l f)) = normAmp (V.indicator f)
  rw [hDilation, normAmp_dilate hl]

private theorem frame_energy_norm (c : Constants) {l : ℝ} (hl : 0 < l) {f : Amp}
    (hf : Amplitude f) (hw : Amplitude (weightAmp (labelWeight 1) f)) :
    normAmp (toEnergy c f) ≤
      (Real.sqrt c.mass * l^(-1/8:ℝ)) * normAmp f +
      l^(1/16:ℝ) *
        normAmp ({k : Space3 | c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖k‖}.indicator f) +
      (c.hbar * l^(-1/16:ℝ)) * normAmp (weightAmp (labelWeight 1) f) := by
  classical
  let V := {k : Space3 | c.mass * l^(-1/4:ℝ) ≤ c.hbar * ‖k‖}
  let a := Real.sqrt c.mass * l^(-1/8:ℝ)
  let d := l^(1/16:ℝ)
  let e := c.hbar * l^(-1/16:ℝ)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hl.le _)
  have hd : 0 < d := Real.rpow_pos_of_pos hl _
  have he : 0 ≤ e := mul_nonneg c.quantum.le (Real.rpow_nonneg hl.le _)
  have hV : MeasurableSet V :=
    measurableSet_Ici.preimage (measurable_const.mul measurable_norm)
  have hCut := newton_indicator_amp hV hf
  have h₀ : Amplitude (a • f) := amplitude_smul (a : ℂ) hf
  have h₁ : Amplitude (d • V.indicator f) := amplitude_smul (d : ℂ) hCut
  have h₂ : Amplitude (e • weightAmp (labelWeight 1) f) := amplitude_smul (e : ℂ) hw
  have hEnergy : Amplitude (toEnergy c f) := by
    have hWeightZero : xWeight 0 (toEnergy c f) = toEnergy c f := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hWeightZero] using (newton_energy_label c 0 hf hw).1
  have hDom : normAmp (toEnergy c f) ≤
      normAmp (a • f + d • V.indicator f + e • weightAmp (labelWeight 1) f) := by
    apply normAmp_le_of_component_le hEnergy (amplitude_add (amplitude_add h₀ h₁) h₂)
    intro k i
    let E := c.hbar * ‖k‖
    have hE : 0 ≤ E := mul_nonneg c.quantum.le (norm_nonneg k)
    let w := labelWeight 1 k
    have hw₀ : 0 ≤ w := labelWeight_nonneg 1 k
    have hkw : ‖k‖ ≤ w := by
      unfold w labelWeight
      rw [pow_one]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _)))
    let s := if k ∈ V then d else 0
    have hs : 0 ≤ s := by
      dsimp only [s]
      split
      · exact hd.le
      · exact le_rfl
    have hCoeff : Real.sqrt E ≤ a + s + e * w := by
      by_cases hk : k ∈ V
      · rw [show s = d by exact ite_eq_left hk]
        by_cases h : Real.sqrt E ≤ d
        · linarith only [h, ha, mul_nonneg he hw₀]
        · have hInv : l^(-1/16:ℝ) * d = 1 := by
            dsimp only [d]
            rw [← Real.rpow_add hl]
            norm_num
          have hHigh : Real.sqrt E ≤ e * w := calc
            Real.sqrt E = (l^(-1/16:ℝ) * d) * Real.sqrt E := by rw [hInv, one_mul]
            _ ≤ (l^(-1/16:ℝ) * Real.sqrt E) * Real.sqrt E :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.rpow_nonneg hl.le _))
                (Real.sqrt_nonneg _)
            _ = l^(-1/16:ℝ) * E := by rw [mul_assoc, Real.mul_self_sqrt hE]
            _ = e * ‖k‖ := by dsimp only [E, e]; ring
            _ ≤ e * w := mul_le_mul_of_nonneg_left hkw he
          linarith only [hHigh, ha, hd.le]
      · have hSmall : E ≤ c.mass * l^(-1/4:ℝ) := (le_of_not_ge hk)
        have haEq : Real.sqrt (c.mass * l^(-1/4:ℝ)) = a := by
          rw [Real.sqrt_mul (show 0 ≤ c.mass from Real.sqrt_nonneg _),
            Real.sqrt_eq_rpow (l^(-1/4:ℝ)), ← Real.rpow_mul hl.le]
          norm_num [a]
        have hLow := (Real.sqrt_le_sqrt hSmall).trans_eq haEq
        linarith only [hLow, hs, mul_nonneg he hw₀]
    have hCutApply : d • (V.indicator f) k i = s • f k i := by
      by_cases hk : k ∈ V <;> simp [s, hk]
    have hApply : (a • f + d • V.indicator f + e • weightAmp (labelWeight 1) f) k i =
        (a + s + e * w) • f k i := by
      simp only [Pi.add_apply, Pi.smul_apply, weightAmp, hCutApply]
      change a • f k i + s • f k i + e • (w • f k i) = _
      rw [smul_smul, ← add_smul, ← add_smul]
    rw [hApply]
    change ‖Real.sqrt E • f k i‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (add_nonneg (add_nonneg ha hs) (mul_nonneg he hw₀))]
    exact mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
  refine hDom.trans ((normAmp_add_bound (amplitude_add h₀ h₁) h₂).trans ?_)
  refine (add_le_add (normAmp_add_bound h₀ h₁) le_rfl).trans_eq ?_
  rw [normAmp_real_smul a hf, normAmp_real_smul d hCut, normAmp_real_smul e hw,
    abs_of_nonneg ha, abs_of_nonneg hd.le, abs_of_nonneg he]

/-- The small dilated band and the uniform label weights force the rescaled
order-zero energy coordinates to converge to zero. -/
theorem broad_frame_energy_limit {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (hx : MiddleInput (fun _ => 1) x)
    (hBand : ∀ᶠ n in atTop, let l := L n
      normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator (dilate l (x n))) ≤ 4*l^(-1/8:ℝ)) :
    Tendsto (fun n => coordinates 0 (toEnergy c (((b n)^2)⁻¹ • x n))) atTop (𝓝 0) := by
  obtain ⟨D₀, hD₀, hSize₀⟩ := hx.size 0
  obtain ⟨D₁, _, hSize₁⟩ := hx.size 1
  let C := Real.sqrt c.mass * D₀ + 4 + c.hbar * D₁
  have hRate := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/32)).comp hL).const_mul C
  rw [mul_zero] at hRate
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRate
  filter_upwards [hL.eventually_ge_atTop 1, hb (1/64) (by norm_num), hSize₀, hSize₁, hBand]
    with n hn hbₙ h₀ h₁ hBandₙ
  let l := L n
  have hl : 0 < l := zero_lt_one.trans_le hn
  have hBare : normAmp (x n) ≤ D₀ := by
    refine (normAmp_le_of_component_le (hx.valid n) (hx.weighted n 0) ?_).trans ?_
    · intro k i
      simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (labelWeight_nonneg 0 k)]
      exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one 0 k)
    · simpa only [mul_one] using h₀
  have hWeighted : normAmp (weightAmp (labelWeight 1) (x n)) ≤ D₁ := by
    simpa only [mul_one] using h₁
  have hEnergy : normAmp (toEnergy c (x n)) ≤ C * l^(-1/16:ℝ) := by
    have hBand' := hBandₙ
    change normAmp ({k : Space3 | l^(-(5/4):ℝ) ≤ frequency c k}.indicator
      (dilate l (x n))) ≤ 4 * l^(-1/8:ℝ) at hBand'
    rw [frame_energy_band c hl] at hBand'
    refine (frame_energy_norm c hl (hx.valid n) (hx.weighted n 1)).trans ?_
    calc
      _ ≤ (Real.sqrt c.mass * l^(-1/8:ℝ)) * D₀ +
          l^(1/16:ℝ) * (4 * l^(-1/8:ℝ)) + (c.hbar * l^(-1/16:ℝ)) * D₁ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBare (by positivity))
          (mul_le_mul_of_nonneg_left hBand' (by positivity)))
          (mul_le_mul_of_nonneg_left hWeighted (mul_nonneg c.quantum.le (Real.rpow_nonneg hl.le _)))
      _ ≤ (Real.sqrt c.mass * l^(-1/16:ℝ)) * D₀ +
          l^(1/16:ℝ) * (4 * l^(-1/8:ℝ)) + (c.hbar * l^(-1/16:ℝ)) * D₁ := by
        have hPowers : l^(-1/8:ℝ) ≤ l^(-1/16:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPowers (Real.sqrt_nonneg _)) hD₀) le_rfl) le_rfl
      _ = C * l^(-1/16:ℝ) := by
        rw [show l^(1/16:ℝ) * (4 * l^(-1/8:ℝ)) = 4 * l^(-1/16:ℝ) by
          rw [mul_left_comm, ← Real.rpow_add hl]
          norm_num]
        dsimp only [C]
        ring
  let q := ((b n)^2)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (sq_nonneg _)
  have hb' : |b n|⁻¹ ≤ l^(1/64:ℝ) := by
    simpa only [zero_add, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg (b n)))] using hbₙ
  have hqBound : q ≤ l^(1/32:ℝ) := calc
    q = (|b n|⁻¹)^2 := by rw [inv_pow, sq_abs]
    _ ≤ (l^(1/64:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hb' 2
    _ = l^(1/32:ℝ) := by rw [← Real.rpow_mul_natCast hl.le]; norm_num
  have hCommute : toEnergy c (q • x n) = q • toEnergy c (x n) := by
    funext k
    change Real.sqrt (c.hbar * ‖k‖) • (q • x n k) =
      q • (Real.sqrt (c.hbar * ‖k‖) • x n k)
    exact smul_comm _ _ _
  have hX := (newton_energy_label c 0 (hx.valid n) (hx.weighted n 1)).1
  change ‖coordinates 0 (toEnergy c (q • x n))‖ ≤ C * l^(-(1/32):ℝ)
  rw [hCommute]
  calc
    _ ≤ xNorm 0 (q • toEnergy c (x n)) := coordinates_norm_le_xNorm (x_smul q hX)
    _ = q * normAmp (toEnergy c (x n)) := by
      rw [xNorm_smul q hX, abs_of_nonneg hq, xNorm_zero_eq_normAmp]
    _ ≤ l^(1/32:ℝ) * (C * l^(-1/16:ℝ)) :=
      mul_le_mul hqBound hEnergy (Real.sqrt_nonneg _) (Real.rpow_nonneg hl.le _)
    _ = C * l^(-(1/32):ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hl]
      norm_num

end QG.Scalar.Dynamics.Radiation
