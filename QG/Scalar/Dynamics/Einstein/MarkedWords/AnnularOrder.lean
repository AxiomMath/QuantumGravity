import QG.ScalarModel.Processes
import QG.Spectral.Core
import QG.Spectral.Continuous

/-! Summing equal-order spectral estimates over the closed dyadic band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel QG.Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

/-- The number of dyadic pieces through the closed incident cap is at
most this logarithmic factor. -/
def annularLoss (cap : ℝ) : ℝ := 2 + Real.log cap / Real.log 2

theorem annularLoss_nonneg {cap : ℝ} (hcap : 1 ≤ cap) : 0 ≤ annularLoss cap := by
  unfold annularLoss
  exact add_nonneg (by norm_num)
    (div_nonneg (Real.log_nonneg hcap) (Real.log_nonneg (by norm_num)))

private theorem annular_projection_split {H : Hilbert} (E : Spectrum H)
    {R U : ℝ} (hRU : R ≤ U) (v : H.E) :
    E.P (Iic R) v + E.P (Ioc R U) v = E.P (Iic U) v := by
  have hInd : ind (Iic R) + ind (Ioc R U) = ind (Iic U) := by
    ext r
    by_cases hr : r ≤ R
    · simp [ind, hr, hr.trans hRU, not_lt_of_ge hr]
    · by_cases hu : r ≤ U
      · simp [ind, hr, hu, lt_of_not_ge hr]
      · simp [ind, hr, hu]
  rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioc,
    ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioc), hInd,
    boundedInd E measurableSet_Iic]

private theorem annular_projection_contract {H : Hilbert} (E : Spectrum H)
    {U : Set ℝ} (hU : MeasurableSet U) (v : H.E) : ‖E.P U v‖ ≤ ‖v‖ := by
  rw [← boundedInd E hU, ← one_mul ‖v‖]
  exact (E.bounded (ind U)).le_of_opNorm_le (boundedNorm E (indBB hU) zero_le_one
    (fun r => by by_cases hr : r ∈ U <;> simp [ind, hr])) v

private theorem annular_incident_norm {H : Hilbert} (E : Spectrum H)
    {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R) {v z : H.E}
    (hBand : ∀ᵐ r ∂E.law v, R ≤ 1 + r) (hz : Graph (E.power p) v z) :
    ‖v‖ ≤ R ^ (-p) * ‖z‖ := by
  obtain ⟨u, hu, hNorm⟩ := graphOfDomination bbOne.1 (powerMeas p) hz
    (Real.rpow_nonneg hR.le _) (hBand.mono fun r hr => by
      have hBase : 0 ≤ 1 + r := hR.le.trans hr
      simp only [Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hBase _)]
      calc
        1 = R ^ (-p) * R ^ p := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hr hp)
          (Real.rpow_nonneg hR.le _))
  rwa [graphUnique hu (graphOne E v)] at hNorm

/-- Summing at equal spectral order pays one logarithmic cutoff factor.
The original almost-everywhere support in `S` is inherited on every
projected column by restriction of its measured spectral law. -/
theorem response_annular_order {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {p C cap : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hcap : 1 ≤ cap)
    (S : Set ℝ) (P : H.E → ℝ → Prop)
    (hMono : ∀ v, Monotone (P v))
    (hAdd : ∀ u v b d, P u b → P v d → P (u + v) (b + d))
    (hBand : ∀ R : ℝ, 1 ≤ R → R ≤ cap → ∀ v : H.E,
      (∀ᵐ r ∂E.law v, r ∈ S ∧ R ≤ 1 + r ∧ r ≤ 2 * R ∧ r ≤ cap) →
      P v (C * R^p * ‖v‖))
    {v z : H.E} (hSupport : ∀ᵐ r ∂E.law v, r ∈ S ∧ r ≤ cap)
    (hz : Graph (E.power p) v z) :
    P v (annularLoss cap * C * ‖z‖) := by
  let D := C * ‖z‖
  have hD : 0 ≤ D := mul_nonneg hC (norm_nonneg _)
  have hRestrict {U : Set ℝ} (hU : MeasurableSet U) :
      ∀ᵐ r ∂E.law (E.P U v), r ∈ U ∧ r ∈ S ∧ r ≤ cap := by
    rw [projLaw E hU]
    exact (ae_restrict_mem hU).and (ae_mono Measure.restrict_le_self hSupport)
  have hProj {U : Set ℝ} (hU : MeasurableSet U) {R : ℝ} (hR : 1 ≤ R) (hRc : R ≤ cap)
      (hUband : ∀ᵐ r ∂E.law (E.P U v), r ∈ S ∧ R ≤ 1 + r ∧ r ≤ 2 * R ∧ r ≤ cap) :
      P (E.P U v) D := by
    have hR₀ := zero_lt_one.trans_le hR
    have hNorm := annular_incident_norm E hp hR₀ (hUband.mono fun _ hr => hr.2.1)
      (projectionGraph hU (powerMeas p) hz)
    apply hMono _ _ (hBand R hR hRc _ hUband)
    calc
      _ ≤ (C * R^p) * (R^(-p) * ‖E.P U z‖) :=
        mul_le_mul_of_nonneg_left hNorm (mul_nonneg hC (Real.rpow_nonneg hR₀.le _))
      _ = C * ‖E.P U z‖ := by
        rw [show (C * R^p) * (R^(-p) * ‖E.P U z‖) =
          C * (R^p * R^(-p)) * ‖E.P U z‖ by ring,
          ← Real.rpow_add hR₀, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ D := mul_le_mul_of_nonneg_left (annular_projection_contract E hU z) hC
  have hBase : P (E.P (Iic (1 : ℝ)) v) D := by
    apply hProj measurableSet_Iic le_rfl hcap
    filter_upwards [hRestrict (measurableSet_Iic (a := (1 : ℝ))), positiveAE hE (E.P (Iic 1) v)]
      with r hr hr₀
    exact ⟨hr.2.1, by linarith, by linarith only [show r ≤ 1 from hr.1], hr.2.2⟩
  have hStep {i : ℕ} {U : ℝ} (hi : (2 : ℝ)^i ≤ U) (hU : U ≤ cap) (hU' : U ≤ (2 : ℝ)^(i+1)) :
      P (E.P (Ioc ((2 : ℝ)^i) U) v) D := by
    apply hProj measurableSet_Ioc (one_le_pow₀ (by norm_num)) (hi.trans hU)
    filter_upwards [hRestrict (measurableSet_Ioc (a := (2 : ℝ)^i) (b := U))] with r hr
    have hr' : (2 : ℝ)^i < r ∧ r ≤ U := hr.1
    refine ⟨hr.2.1, by linarith only [hr'.1], hr'.2.trans ?_, hr.2.2⟩
    simpa only [pow_succ, mul_comm (2 : ℝ)] using hU'
  have hGrid (i : ℕ) (hi : (2 : ℝ)^i ≤ cap) :
      P (E.P (Iic ((2 : ℝ)^i)) v) (((i : ℝ) + 1) * D) := by
    induction i with
    | zero => simpa only [pow_zero, Nat.cast_zero, zero_add, one_mul] using hBase
    | succ i ih =>
      have hi' : (2 : ℝ)^i ≤ (2 : ℝ)^(i+1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
      have h := hAdd _ _ _ _ (ih (hi'.trans hi)) (hStep hi' hi le_rfl)
      rw [annular_projection_split E hi' v] at h
      convert h using 1
      push_cast
      ring
  have hExists : ∃ i : ℕ, cap < (2 : ℝ)^i := pow_unbounded_of_one_lt cap (by norm_num)
  let m := Nat.find hExists
  have hm : cap < (2 : ℝ)^m := Nat.find_spec hExists
  have hm₀ : m ≠ 0 := by
    intro hZero
    rw [hZero, pow_zero] at hm
    exact hm.not_ge hcap
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
  have hTop : (2 : ℝ)^n ≤ cap := le_of_not_gt (Nat.find_min hExists (by omega : n < m))
  have hBelowNext : cap ≤ (2 : ℝ)^(n+1) := by simpa only [hn] using hm.le
  have h := hAdd _ _ _ _ (hGrid n hTop) (hStep hTop le_rfl hBelowNext)
  rw [annular_projection_split E hTop v,
    projectionFixed E measurableSet_Iic (hSupport.mono fun _ hr => hr.2)] at h
  have hCount : (n : ℝ) ≤ Real.log cap / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hTop
  apply hMono v _ h
  calc
    _ = ((n : ℝ) + 2) * D := by ring
    _ ≤ annularLoss cap * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      unfold annularLoss
      linarith only [hCount]
    _ = _ := by unfold D; ring

/-- The dyadic count preserves subpower growth at the upper end of the
middle incident band. -/
theorem response_annular_loss {L C : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hC : subpower atTop L C 0) :
    subpower atTop L (fun n => annularLoss ((L n) ^ (9/10 : ℝ)) * C n) 0 := by
  intro ε hε
  have hε₂ := half_pos hε
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog : ∀ᶠ t : ℝ in atTop, |Real.log t| ≤ (Real.log 2 / 2) * |t^(ε/2)| := by
    simpa only [Real.norm_eq_abs] using
      (isLittleO_log_rpow_atTop hε₂).def (half_pos hTwo)
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually hLog, hC (ε/2) hε₂,
    ((tendsto_rpow_atTop hε₂).comp hL).eventually_ge_atTop 4] with n hn hLogN hCN hFloor
  have hL₀ := zero_lt_one.trans_le hn
  change 4 ≤ (L n)^(ε/2 : ℝ) at hFloor
  have hLoss : annularLoss ((L n)^(9/10 : ℝ)) ≤ (L n)^(ε/2 : ℝ) := by
    have hLogN' : Real.log (L n) ≤ (Real.log 2 / 2) * (L n)^(ε/2 : ℝ) := by
      exact (le_abs_self _).trans
        (by simpa only [abs_of_nonneg (Real.rpow_nonneg hL₀.le _)] using hLogN)
    have hSmall : (9/10 : ℝ) * Real.log (L n) / Real.log 2 ≤ (L n)^(ε/2 : ℝ) / 2 := by
      apply (div_le_iff₀ hTwo).mpr
      calc
        _ ≤ Real.log (L n) := mul_le_of_le_one_left (Real.log_nonneg hn) (by norm_num)
        _ ≤ _ := hLogN'.trans_eq (by ring)
    rw [annularLoss, Real.log_rpow hL₀]
    linarith only [hSmall, hFloor]
  rw [abs_mul, abs_of_nonneg (annularLoss_nonneg (Real.one_le_rpow hn (by norm_num))), zero_add]
  rw [zero_add] at hCN
  calc
    _ ≤ (L n)^(ε/2 : ℝ) * (L n)^(ε/2 : ℝ) :=
      mul_le_mul hLoss hCN (abs_nonneg _) (Real.rpow_nonneg hL₀.le _)
    _ = (L n)^ε := by rw [← Real.rpow_add hL₀, show ε/2+ε/2 = ε by ring]

end QG.Scalar.Fields
