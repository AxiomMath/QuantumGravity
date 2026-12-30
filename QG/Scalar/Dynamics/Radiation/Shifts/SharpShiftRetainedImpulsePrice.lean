import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

/-! Physical graph prices on the two incident types and the old output. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private retained_impulse_test_exists from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT
open private energy_marginal from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "obs" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral obs S
local notation "event" => responseRetainedEvent top order
local notation "row" => responseRetainedVector S C R₀ patch top order
set_option quotPrecheck false in
local notation "ρ" => fun i : ResponseRetainedRow => r i.2.1
set_option quotPrecheck false in
local notation "dyad" => fun i : ResponseRetainedRow => (2 : ℝ)^i.2.2

private theorem retained_impulse_radius_one (i : ResponseRetainedRow) : 1 ≤ ρ i := by
  unfold r
  exact one_le_pow₀ (by norm_num)

private def retained_impulse_cap_factor (c : Constants) (C : ℝ) : ℝ :=
  2 + c.mass * (2 * C^(5/3 : ℝ) + C^2 + 17*C + 1)

private theorem retained_impulse_row_ceiling (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀)
    (v : x.H.E) (i : ResponseRetainedRow) (hv : row v i ≠ 0) :
    1 + responseRetainedRowCeiling c C i ≤ (retained_impulse_cap_factor c C - 1) * (ρ i)^(5/3 : ℝ) := by
  obtain ⟨n,k,j,ht⟩ := retained_impulse_test_exists S C R₀ patch top order v i hv
  have hri := retained_impulse_radius_one i
  have hri₀ := zero_le_one.trans hri
  have hC₀ := zero_lt_one.trans_le hC
  have hd : 0 ≤ dyad i := by positivity
  have hM : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hRp : 1 ≤ (ρ i)^(5/3 : ℝ) := Real.one_le_rpow hri (by norm_num)
  have hHi := hR₀.trans ht.1
  have hLog : 1 ≤ Real.log (ρ i) := by
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hHi
  have hDiv : ρ i / Real.sqrt (Real.log (ρ i)) ≤ ρ i := by
    apply div_le_self hri₀
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLog
  have hPower : ρ i ≤ (ρ i)^(5/3 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hri (by norm_num : (1:ℝ) ≤ 5/3))
  have hLowPower : (ρ i)^(56/100 : ℝ) ≤ (ρ i)^(5/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hri (by norm_num)
  have hCeil : responseRetainedRowCeiling c C i ≤
      c.mass * (2*C^(5/3:ℝ)+C^2+17*C+1) * (ρ i)^(5/3:ℝ) := by
    unfold responseRetainedRowCeiling
    dsimp only
    apply max_le (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    by_cases hi : i.1 = 2
    · simp only [responseRetainedTest, hi, ite_true] at ht
      rw [ite_eq_left hi]
      have hDom := Real.rpow_le_rpow (Real.rpow_nonneg hd _) ht.2.2.1
        (by norm_num : (0:ℝ) ≤ 5/3)
      rw [← Real.rpow_mul hd, show (3/5:ℝ)*(5/3)=1 by norm_num, Real.rpow_one,
        Real.mul_rpow hC₀.le hri₀] at hDom
      have hK := mul_le_mul_of_nonneg_left (hDiv.trans hPower) hC₀.le
      calc
        _ ≤ 2*(C^(5/3:ℝ)*(ρ i)^(5/3:ℝ)) + 16*(C*(ρ i)^(5/3:ℝ)) + (ρ i)^(5/3:ℝ) := by
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDom (by norm_num))
            (mul_le_mul_of_nonneg_left hK (by norm_num))) hLowPower
        _ ≤ _ := by nlinarith only [mul_nonneg hC₀.le (zero_le_one.trans hRp),
          mul_nonneg (sq_nonneg C) (zero_le_one.trans hRp)]
    · simp only [responseRetainedTest, hi, ite_false] at ht
      rw [ite_eq_right hi]
      have hDom := (div_le_iff₀ hC₀).mp ht.2.1
      calc
        _ ≤ C * ((ρ i)^(5/3:ℝ) * C) := mul_le_mul_of_nonneg_left hDom hC₀.le
        _ ≤ _ := by
          have hc : C^2 ≤ 2*C^(5/3:ℝ)+C^2+17*C+1 := by
            linarith only [hC₀.le, Real.rpow_nonneg hC₀.le (5/3:ℝ)]
          rw [show C * ((ρ i)^(5/3:ℝ)*C) = C^2 * (ρ i)^(5/3:ℝ) by ring]
          exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans hRp)
  calc
    _ ≤ (ρ i)^(5/3:ℝ) + c.mass * (2*C^(5/3:ℝ)+C^2+17*C+1) * (ρ i)^(5/3:ℝ) := add_le_add hRp hCeil
    _ = _ := by unfold retained_impulse_cap_factor; ring

/-- Both kinds of retained input pay the full shifted physical graph at the
ordinary order (3q/5), from the original retained clock price. -/
theorem sharp_retained_impulse_row_graph (hF : x.F = S.fock c.hbar)
    (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (v : x.H.E) (i : ResponseRetainedRow) :
    (impulseShiftedEnergy x.F.energy s).graphBound (3/5*q) (row v i)
      ((retained_impulse_cap_factor c C)^(3/5*q) * (ρ i+s)^q * ‖row v i‖) := by
  let E := x.F.energy
  let m := 3/5*q
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hE : E.nonnegative := by
    change x.F.energy.nonnegative
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  by_cases hZ : row v i = 0
  · rw [hZ, norm_zero, mul_zero]
    exact ⟨0, graphMem.mpr ((impulseShiftedEnergy E s).power m).graph.zero_mem, by simp⟩
  let cap := responseRetainedRowCeiling c C i
  let K := retained_impulse_cap_factor c C
  have hC₀ := zero_lt_one.trans_le hC
  have hK₀ : 0 ≤ K := by
    have hM : 0 ≤ c.mass := Real.sqrt_nonneg _
    unfold K retained_impulse_cap_factor
    positivity
  have hCap : E.P (Iic cap) (row v i) = row v i :=
    responseRetained_row_cap S C R₀ patch top order hF v i
  have hSupport : ∀ᵐ e ∂E.law (row v i), e ∈ Iic cap := by
    rw [← hCap, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hR := retained_impulse_radius_one i
  have hBase : 1 ≤ ρ i+s := hR.trans (le_add_of_nonneg_right hs)
  have hCapped := retained_impulse_row_ceiling S C R₀ patch top order hC hR₀ v i hZ
  have hA : (ρ i)^(5/3:ℝ) ≤ (ρ i+s)^(5/3:ℝ) := Real.rpow_le_rpow
    (zero_le_one.trans hR) (le_add_of_nonneg_right hs) (by norm_num)
  have hB : s ≤ (ρ i+s)^(5/3:ℝ) := by
    apply (le_add_of_nonneg_left (zero_le_one.trans hR)).trans
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hBase (by norm_num : (1:ℝ) ≤ 5/3))
  have hK1 : 0 ≤ K-1 := by
    have hM : 0 ≤ c.mass := Real.sqrt_nonneg _
    unfold K retained_impulse_cap_factor
    linarith only [mul_nonneg hM (by positivity : 0 ≤ 2*C^(5/3:ℝ)+C^2+17*C+1)]
  have hBound : 1+cap+s ≤ K * (ρ i+s)^(5/3:ℝ) := by
    have h₁ := hCapped.trans (mul_le_mul_of_nonneg_left hA hK1)
    change 1+cap ≤ (K-1) * (ρ i+s)^(5/3 : ℝ) at h₁
    linarith only [h₁,hB,show (K-1)*(ρ i+s)^(5/3:ℝ)+(ρ i+s)^(5/3:ℝ) =
      K*(ρ i+s)^(5/3:ℝ) by ring]
  obtain ⟨y,hy,hyN⟩ := graphOfDomination ((powerMeas m).comp
    (show Measurable (fun e : ℝ => s+e) by fun_prop)) bbOne.1 (graphOne E (row v i))
    (show 0 ≤ K^m*(ρ i+s)^q by positivity) (by
      filter_upwards [hSupport,positiveAE hE (row v i)] with e he he₀
      have hE' : 0 ≤ 1+(s+e) := by positivity
      simp only [Function.comp_apply,powerSymbol,Complex.norm_real, Pi.one_apply,norm_one,mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hE' _)]
      calc
        _ ≤ (K*(ρ i+s)^(5/3:ℝ))^m :=
          Real.rpow_le_rpow hE' (by linarith only [hBound, (show e ≤ cap from he)]) hm
        _ = _ := by rw [Real.mul_rpow hK₀ (Real.rpow_nonneg (zero_le_one.trans hBase) _),
          ← Real.rpow_mul (zero_le_one.trans hBase), show (5/3:ℝ)*m=q by unfold m; ring])
  exact ⟨y,(impulseShiftedEnergy_graph E s m _ _).mpr hy,hyN⟩

private theorem retained_impulse_old_floor (hF : x.F = S.fock c.hbar)
    (v : x.H.E) (i : ResponseRetainedRow) (hi : i.1 ≠ 2) :
    x.F.energy.P (Iio (c.mass * (dyad i/C))) (row v i) = 0 := by
  let J : Set (ℝ × (ResponseRetainedRow → Prop)) := Prod.fst ⁻¹' Iio (c.mass * (dyad i/C))
  have hJ : MeasurableSet J := measurable_fst measurableSet_Iio
  have hD := responseRetainedEvent_measurable top order i
  rw [← energy_marginal S C R₀ patch hF measurableSet_Iio]
  change (((σ).P J) * ((σ).P (event i))) v = 0
  rw [← (σ).inter _ _ hJ hD]
  apply ((obs).event_zero_iff S (hJ.inter hD) v).mpr
  intro n
  exact Eventually.of_forall fun k j hk => by
    have h := (responseRetainedEvent_test top order i hk.2).2
    change responseRetainedTest c C R₀ patch i k j at h
    simp only [responseRetainedTest, hi, ite_false] at h
    have hM : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have hEnergy := (div_eq_iff hM.ne').mp (freeTotal_div_mass c k)
    rw [mul_comm] at hEnergy
    have hLo : c.mass * (dyad i/C) ≤ (freeTotal c.hbar k).1 :=
      (mul_le_mul_of_nonneg_left h.2.2.2.1.1 hM.le).trans_eq hEnergy.symm
    exact (not_lt_of_ge hLo hk.1).elim

/-- The unshifted part of the old output price is dominated by the shifted
physical graph at order (3q/5). -/
theorem sharp_retained_impulse_old_output (hF : x.F = S.fock c.hbar)
    (hC : 1 ≤ C) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) {v y : x.H.E}
    (hGraph : Graph ((impulseShiftedEnergy x.F.energy s).power (3/5*q)) v y)
    (i : ResponseRetainedRow) (hi : i.1 ≠ 2) :
    (ρ i)^q * ‖row v i‖ ≤ (C^2/c.mass)^(3/5*q) * ‖row y i‖ := by
  let E := x.F.energy
  let M := C^2 / c.mass
  let m := 3/5*q
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hM₀ : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hC₀ := zero_lt_one.trans_le hC
  have hM : 0 ≤ M := by unfold M; positivity
  have hr := retained_impulse_radius_one i
  by_cases hz : row v i = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  obtain ⟨n,k,j,ht⟩ := retained_impulse_test_exists S C R₀ patch top order v i hz
  simp only [responseRetainedTest, hi, ite_false] at ht
  have hEnergy : ∀ᵐ e ∂E.law (row v i), c.mass * (dyad i/C) ≤ e := by
    have hNull := (lawZero E measurableSet_Iio (row v i)).mpr
      (retained_impulse_old_floor S C R₀ patch top order hF v i hi)
    apply ae_iff.mpr
    simpa only [not_le, Iio] using hNull
  have hG : Graph (E.mult (fun e => powerSymbol m (s+e))) (row v i) (row y i) := by
    have hy := impulseShiftedEnergy_graph E s m _ _ |>.mp hGraph
    change Graph (x.F.energy.mult _) _ _ at hy ⊢
    rw [hF] at hy ⊢
    exact (obs).energy_graph S ((powerMeas m).comp (by fun_prop))
      (responseRetainedEvent_measurable top order i) hy
  let a : ℂ := ((ρ i)^q : ℝ)
  have hDom : ∀ᵐ e ∂E.law (row v i), ‖a‖ ≤ M^m * ‖powerSymbol m (s+e)‖ := by
      filter_upwards [hEnergy] with e he
      have he₀ : 0 ≤ e := (mul_nonneg hM₀.le (div_nonneg (by positivity) hC₀.le)).trans he
      have hBase : 0 ≤ 1+(s+e) := by positivity
      have hLow : (ρ i)^(5/3:ℝ) ≤ M*(1+(s+e)) := by
        calc
          _ ≤ C*dyad i := ht.2.2.1
          _ = M*(c.mass*(dyad i/C)) := by unfold M; field_simp [hC₀.ne', hM₀.ne']
          _ ≤ M*(1+(s+e)) := mul_le_mul_of_nonneg_left (by linarith) hM
      simp only [powerSymbol,Complex.norm_real, a,
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hBase _)]
      rw [← Real.mul_rpow hM hBase, ← show (5/3:ℝ)*m=q by unfold m; ring,
        Real.rpow_mul (zero_le_one.trans hr)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hr) _) hLow hm
  obtain ⟨u,hu,huN⟩ := graphOfDomination (show Measurable (fun _ : ℝ => a) from measurable_const)
    ((powerMeas m).comp (show Measurable (fun e : ℝ => s+e) by fun_prop)) hG
    (Real.rpow_nonneg hM m) hDom
  rw [graphUnique hu (graphConst E (row v i) a), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)] at huN
  exact huN

end QG.Scalar.Dynamics.Radiation
