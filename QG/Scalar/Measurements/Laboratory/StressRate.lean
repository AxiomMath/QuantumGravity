import QG.Scalar.Measurements.Laboratory.ReachedPrice
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! At the primary resolution the dimensionless stress price is a
subpower factor times the inverse physical scale. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private QG.Scalar.Fields.affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private QG.Scalar.Fields.radialSubpower_rpow from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private QG.Scalar.Fields.tubeRatio_subpower_const QG.Scalar.Fields.tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

/-- The cell controller and reached square-column norm can both grow
subpolynomially. For fixed row constant, the primary width eventually
exceeds two and the resolved stress price has exponent approaching −1
from above. -/
theorem eventually_stressEnvelope_rate (c : Constants) {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hSlow : subpower atTop physicalS (fun j => (n j : ℝ)) 0)
    {W : ℕ → ℝ} (hW : ∀ᶠ j in atTop, 0 ≤ W j) (hWSlow : subpower atTop physicalS W 0) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, 2 ≤ cell (physicalS j) (n j) * c.length / 1000 ∧
        (cell (physicalS j) (n j))^2 *
          stressEnvelope c (cell (physicalS j) (n j)) C (W j) ≤ (physicalS j)^(-1+θ j) := by
  have hS : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hSpos (j : ℕ) : 0 < physicalS j := by unfold physicalS; positivity
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let d (j : ℕ) := cell (physicalS j) (n j)
  let ρ (j : ℕ) := d j * c.length / 1000
  have hRadius (j : ℕ) : ρ j = physicalS j * c.length / (10000 * (n j : ℝ)) := by
    unfold ρ d cell link
    ring
  have hN : ∀ᶠ j in atTop, 1 ≤ (n j : ℝ) :=
    (hn.eventually (eventually_ge_atTop 1)).mono fun _ h => by exact_mod_cast h
  have hWidth : ∀ᶠ j in atTop, 2 ≤ ρ j := by
    have hLarge : ∀ᶠ j in atTop, 20000/c.length ≤ (physicalS j)^(1/2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hS).eventually_ge_atTop _
    filter_upwards [hN, hSlow (1/2) (by norm_num), hLarge] with j hn₁ hSlow hLarge
    have hn₀ := zero_lt_one.trans_le hn₁
    have hnHalf : (n j : ℝ) ≤ (physicalS j)^(1/2 : ℝ) := by
      simpa only [zero_add, abs_of_nonneg hn₀.le] using hSlow
    have hHalf : 20000 ≤ (physicalS j)^(1/2 : ℝ) * c.length :=
      (div_le_iff₀ hLength).mp hLarge
    have hSquare : (physicalS j)^(1/2 : ℝ) * (physicalS j)^(1/2 : ℝ) = physicalS j := by
      rw [← Real.rpow_add (hSpos j)]
      norm_num
    rw [hRadius, le_div_iff₀ (by positivity)]
    calc
      2 * (10000 * (n j : ℝ)) = 20000 * (n j : ℝ) := by ring
      _ ≤ 20000 * (physicalS j)^(1/2 : ℝ) := mul_le_mul_of_nonneg_left hnHalf (by norm_num)
      _ ≤ ((physicalS j)^(1/2 : ℝ) * c.length) * (physicalS j)^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg (hSpos j).le _)
      _ = physicalS j * c.length := by rw [mul_right_comm, hSquare]
  let b := max 1 c.length
  have hb : 1 ≤ b := le_max_left _ _
  have hb₀ := zero_lt_one.trans_le hb
  let L (s : ℝ) := (1 + Real.log b + Real.log s)^C
  have hLog : subpower atTop id (fun s => 1 + Real.log b + Real.log s) 0 := by
    simpa only [one_mul] using QG.Scalar.Fields.affineLog_subpower
      (add_nonneg zero_le_one (Real.log_nonneg hb)) (zero_le_one : (0 : ℝ) ≤ 1)
  have hPower : subpower atTop id L 0 :=
    QG.Scalar.Fields.radialSubpower_rpow hC hLog ((eventually_ge_atTop (1 : ℝ)).mono
      fun _ hs => add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hb)) (Real.log_nonneg hs))
  have hPowerDyadic : subpower atTop physicalS (fun j => L (physicalS j)) 0 :=
    fun ε hε => hS.eventually (hPower ε hε)
  let K := 10 * 1000^3 * C / c.length
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) hC) hLength.le
  have hFactor : subpower atTop physicalS (fun j => K * (n j : ℝ) * L (physicalS j) * W j) 0 :=
    QG.Scalar.Fields.tubeRatio_subpower_mul
      (QG.Scalar.Fields.tubeRatio_subpower_mul
        (QG.Scalar.Fields.tubeRatio_subpower_mul (QG.Scalar.Fields.tubeRatio_subpower_const K) hSlow)
        hPowerDyadic) hWSlow
  have hPrice (j : ℕ) (hn₀ : 0 < (n j : ℝ)) :
      (d j)^2 * stressEnvelope c (d j) C (W j) =
        K * (n j : ℝ) * (1 + Real.log (ρ j))^C * W j / physicalS j := by
    change (d j)^2 * (c.length^2 * (C * (ρ j)^(-3:ℤ) * (1 + Real.log (ρ j))^C * W j)) = _
    rw [hRadius]
    unfold d cell link K
    norm_num [zpow_neg]
    field_simp [hLength.ne', hn₀.ne', (hSpos j).ne']
    ring
  let ready (j k : ℕ) : Prop :=
    2 ≤ ρ j ∧
      (d j)^2 * stressEnvelope c (d j) C (W j) ≤ (physicalS j)^(-1+((k + 1 : ℕ) : ℝ)⁻¹)
  have hReady (k : ℕ) : ∀ᶠ j in atTop, ready j k := by
    let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hWidth, hN, hW, hFactor ε hε] with j hρ hn₁ hW hF
    have hn₀ := zero_lt_one.trans_le hn₁
    have hUpper : ρ j ≤ b * physicalS j := by
      rw [hRadius]
      calc
        physicalS j * c.length / (10000 * (n j : ℝ)) ≤ physicalS j * c.length :=
          div_le_self (mul_nonneg (hSpos j).le hLength.le) (by linarith)
        _ ≤ b * physicalS j := by
          rw [mul_comm b]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hSpos j).le
    have hρ₁ : 1 ≤ ρ j := (by norm_num : (1 : ℝ) ≤ 2).trans hρ
    have hLogRadius : Real.log (ρ j) ≤ Real.log b + Real.log (physicalS j) := by
      rw [← Real.log_mul hb₀.ne' (hSpos j).ne']
      exact Real.log_le_log (zero_lt_one.trans_le hρ₁) hUpper
    have hPow : (1 + Real.log (ρ j))^C ≤ L (physicalS j) := by
      apply Real.rpow_le_rpow (add_nonneg zero_le_one (Real.log_nonneg hρ₁)) _ hC
      linarith
    refine ⟨hρ, ?_⟩
    change (d j)^2 * stressEnvelope c (d j) C (W j) ≤ (physicalS j)^(-1+ε)
    rw [hPrice j hn₀, Real.rpow_add (hSpos j), Real.rpow_neg_one, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (hSpos j).le
    calc
      _ ≤ K * (n j : ℝ) * L (physicalS j) * W j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (mul_nonneg hK hn₀.le)) hW
      _ ≤ _ := (le_abs_self _).trans (by simpa only [zero_add] using hF)
  obtain ⟨k, _, _, _, _, hθ, hReady⟩ := QG.Scalar.Laboratory.exists_labDiagonal ready hReady
  exact ⟨fun j => ((k j + 1 : ℕ) : ℝ)⁻¹, hθ, hReady⟩

end QG.Scalar.Measurements.Laboratory
