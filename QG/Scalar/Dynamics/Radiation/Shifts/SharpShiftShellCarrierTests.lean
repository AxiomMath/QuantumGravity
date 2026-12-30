import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted

/-! The occupied, radial window and trial tests require a fixed mass in the low legs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Canonical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

open private fitted_energy_eq_body fitted_legEnergy_eq_frequency from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

/-- Sum of frequencies at or below the specified frequency threshold. -/
def shellCarrierLow (c : Constants) (B : ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => frequency c (k i) ≤ B), frequency c (k i)

theorem shell_carrier_low_le_outside (c : Constants) {B : ℝ} {I : Set ℝ}
    {n : ℕ} (k : Shell n) (h : ∀ e ∈ I, B < e) :
    shellCarrierLow c B k ≤ (responseBandSums c I k).1 := by
  unfold shellCarrierLow responseBandSums
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum fun i _ => by
    by_cases hi : frequency c (k i) ≤ B
    · rw [ite_eq_left hi, ite_eq_right (fun he => (h _ he).not_ge hi)]
    · rw [ite_eq_right hi]
      split_ifs
      · exact le_rfl
      · exact frequency_nonneg c (k i)

private theorem shell_carrier_log_power {b A ε : ℝ} (hb : 0 ≤ b) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ E : ℝ in atTop, 1 + Real.log (b+A*E) ≤ E^ε := by
  let q := ε/2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hArg : Tendsto (fun E : ℝ => b+A*E) atTop atTop := by
    exact tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hA)
  have hLog := hArg.eventually ((isLittleO_log_rpow_atTop hq).bound zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hArg.eventually_ge_atTop (1 : ℝ), hLog,
    (tendsto_rpow_atTop hq).eventually_ge_atTop (1+(b+A)^q)] with E hE hOne hLog hGrow
  have hE₀ := zero_lt_one.trans_le hE
  have hArg₀ : 0 ≤ b+A*E := zero_le_one.trans hOne
  have hx : b+A*E ≤ (b+A)*E := by nlinarith
  have hℓ : 0 ≤ Real.log (b+A*E) := Real.log_nonneg hOne
  have hBound : Real.log (b+A*E) ≤ ((b+A)*E)^q := by
    exact (by simpa only [Real.norm_of_nonneg hℓ, Real.norm_of_nonneg (Real.rpow_nonneg hArg₀ q),
      one_mul] using hLog : Real.log (b+A*E) ≤ (b+A*E)^q).trans
      (Real.rpow_le_rpow hArg₀ hx hq.le)
  calc
    _ ≤ 1+((b+A)*E)^q := add_le_add_right hBound 1
    _ ≤ (1+(b+A)^q)*E^q := by
      rw [Real.mul_rpow (by positivity) hE₀.le, add_mul, one_mul]
      linarith only [Real.one_le_rpow hE hq.le]
    _ ≤ E^q*E^q := mul_le_mul_of_nonneg_right hGrow (by positivity)
    _ = _ := by rw [← Real.rpow_add hE₀]; congr 1; dsimp only [q]; ring

private theorem shell_carrier_trial_stage (W : RadialDelay.Windows) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ E : ℝ in atTop, ∀ r > 0, E/r ∈ Icc (a/2) (2*a) →
      (W.stage r : ℝ)/r ≤ E^(-(1/2) : ℝ) := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp
    (W.slow.and (shell_carrier_log_power (b := 1) (A := 1) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*a*r₀),
    shell_impulse_eventual_rpow_le (A := (1/(2*a))^(-(3/4) : ℝ)) (B := 1)
      (show -(3/4 : ℝ) < -(1/2 : ℝ) by norm_num) zero_lt_one] with E hE hFloor hPower
  intro r hr hBand
  have ha' : 0 < 2*a := by positivity
  have hEr : E/(2*a) ≤ r := by
    apply (div_le_iff₀ ha').mpr
    simpa only [mul_comm r] using (div_le_iff₀ hr).mp hBand.2
  have hs : r₀ ≤ r := ((le_div_iff₀ ha').mpr (by simpa only [mul_comm r₀] using hFloor)).trans hEr
  obtain ⟨hSlow,hLog⟩ := hr₀ r hs
  calc
    _ ≤ r^(1/4 : ℝ)/r := div_le_div_of_nonneg_right (hSlow.trans (by simpa only [one_mul] using hLog)) hr.le
    _ = r^(-(3/4) : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one r]
      rw [← Real.rpow_sub hr]
      congr 1
      norm_num
    _ ≤ (E/(2*a))^(-(3/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hE ha') hEr (by norm_num)
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by positivity) hE.le]
      simpa only [one_mul] using hPower

/-- On a total-energy shell, a small low-frequency sum excludes the carrier,
the full pulse window, and every fitted trial dyad at once. -/
theorem shell_carrier_tests (c : Constants) (W : RadialDelay.Windows)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) (F : CellRegion.Profiles) {a : ℝ} (ha : 0 < a)
    (start : ℝ) (m : ℕ) :
    ∀ᶠ E : ℝ in atTop, ∀ {n : ℕ} (k : Shell n), Body.energy c k = E →
      shellCarrierLow c (E^(-(1/2) : ℝ)) k ≤ E/100 →
      ¬CellRegion.carrier c W start k ∧ k ∉ RadialDelay.windowSet c W n ∧
        k ∉ CellRegion.activeSet c W F a start m n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shell_carrier_log_power (b := 0) (A := 1) (ε := 1/6) le_rfl zero_lt_one (by norm_num),
    shell_carrier_log_power (b := Real.exp 1) (A := 1) (ε := 1/4) (by positivity) zero_lt_one (by norm_num),
    shell_carrier_trial_stage W ha] with E hE hLogCarrier hLogWindow hStageBound
  have hE₀ := zero_lt_one.trans_le hE
  intro n k hTotal hLow
  let L := E^(-(1/2) : ℝ)
  have hEL : E^(1/2 : ℝ)/E = L := by
    conv_lhs => arg 2; rw [← Real.rpow_one E]
    rw [← Real.rpow_sub hE₀]
    congr 1
    norm_num
  have hPhys : RadialDelay.energy c k = E := (fitted_energy_eq_body c k).trans hTotal
  have hCarrier : ¬CellRegion.carrier c W start k := by
    intro h
    obtain ⟨_,_,_,_,lo,hi,_,_,hHi,_,hMass⟩ := h
    rw [hPhys] at hHi hMass
    simp only [one_mul, zero_add] at hLogCarrier
    have hℓ : 0 ≤ Real.log E := Real.log_nonneg hE
    have hPower : (Real.log E)^3 ≤ E^(1/2 : ℝ) := by
      have hL : Real.log E ≤ E^(1/6 : ℝ) := by linarith only [hLogCarrier]
      calc
        _ ≤ (E^(1/6 : ℝ))^3 := pow_le_pow_left₀ hℓ hL 3
        _ = _ := by rw [← Real.rpow_natCast (E^(1/6 : ℝ)) 3, ← Real.rpow_mul hE₀.le]; norm_num
    have hHiL : hi ≤ L := hHi.trans ((div_le_div_of_nonneg_right hPower hE₀.le).trans_eq hEL)
    have hMass' : E/4 ≤ shellCarrierLow c L k := hMass.trans (by
      simp only [fitted_legEnergy_eq_frequency, shellCarrierLow]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.trans hHiL⟩)
        (fun i _ _ => frequency_nonneg c (k i)))
    linarith only [hMass', hLow, hE₀]
  have hWindow : k ∉ RadialDelay.windowSet c W n := by
    intro h
    have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (by decide : 0 < 5).trans_le h.1)
    have hnE : E^2/(n : ℝ) ≤ Real.log (Real.exp 1+E) := by simpa only [hPhys] using h.2.2.1.2
    have hEach (i : Fin n) : (n : ℝ)*frequency c (k i)/E ≤ Real.log (Real.exp 1+E) := by
      simpa only [hPhys, fitted_legEnergy_eq_frequency] using h.2.2.2.1 i
    let l := Real.log (Real.exp 1+E)
    have hl : 0 ≤ l := Real.log_nonneg (by linarith only [hE, Real.exp_pos 1])
    simp only [one_mul] at hLogWindow
    have hSq : l^2 ≤ E^(1/2 : ℝ) := by
      have hL : l ≤ E^(1/4 : ℝ) := by dsimp only [l]; linarith only [hLogWindow]
      calc
        _ ≤ (E^(1/4 : ℝ))^2 := pow_le_pow_left₀ hl hL 2
        _ = _ := by rw [← Real.rpow_natCast (E^(1/4 : ℝ)) 2, ← Real.rpow_mul hE₀.le]; norm_num
    have hEvery (i : Fin n) : frequency c (k i) ≤ L := calc
      _ ≤ E*l/n := (le_div_iff₀ hn).mpr (by
        simpa only [mul_comm] using (div_le_iff₀ hE₀).mp (hEach i))
      _ ≤ l^2/E := (div_le_div_iff₀ hn hE₀).mpr (by
        have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp hnE) hl
        convert h using 1 <;> ring)
      _ ≤ L := (div_le_div_of_nonneg_right hSq hE₀.le).trans_eq hEL
    have hAll : shellCarrierLow c L k = E := by
      simpa only [shellCarrierLow, Finset.sum_filter, ite_eq_left (hEvery _)] using (show (∑ i, frequency c (k i)) = E from hTotal)
    linarith only [hAll, hLow, hE₀]
  refine ⟨hCarrier,hWindow,?_⟩
  rintro ⟨i,_,h⟩
  let r := CellRegion.scale i
  let j := W.stage r
  have hr : 0 < r := by unfold r CellRegion.scale; positivity
  have hBand : E/r ∈ Icc (a/2) (2*a) := by simpa only [hPhys] using h.2.2.2.1
  have hU : a/8 ≤ CellRegion.U c F j r k := h.2.2.2.2.1
  have hj : 3 ≤ j := hStage r hr
  have hJL := hStageBound r hr hBand
  have hEach (i : Fin n) :
      RadialDelay.legEnergy c (k i) * F.lambda j (CellRegion.omega c r (k i))^2 ≤
        if frequency c (k i) ≤ L then frequency c (k i) else 0 := by
    have hh := frequency_nonneg c (k i)
    rw [fitted_legEnergy_eq_frequency]
    by_cases hi : frequency c (k i) ≤ L
    · rw [ite_eq_left hi]
      exact mul_le_of_le_one_right hh
        ((pow_le_pow_left₀ (F.lambdaRange ..).1 (F.lambdaRange ..).2 2).trans_eq (by norm_num))
    · rw [ite_eq_right hi]
      have hω : (j : ℝ) < CellRegion.omega c r (k i) := by
        exact (div_lt_iff₀ hr).mp (hJL.trans_lt (lt_of_not_ge hi)) |>.trans_eq (by
          simp only [CellRegion.omega, frequency]; ring)
      have hz : F.lambda j (CellRegion.omega c r (k i)) = 0 := by
        by_contra hNZ
        exact hω.not_gt (F.lambdaSupport j hj (subset_tsupport _ (Function.mem_support.mpr hNZ))).2
      rw [hz, zero_pow (by decide : 2 ≠ (0:ℕ)), mul_zero]
  have hSum : (∑ i, RadialDelay.legEnergy c (k i) * F.lambda j (CellRegion.omega c r (k i))^2) ≤
      shellCarrierLow c L k := by
    rw [shellCarrierLow, Finset.sum_filter]
    exact Finset.sum_le_sum (fun i _ => hEach i)
  have hReq : E/16 ≤ shellCarrierLow c L k := by
    have hU' := (le_div_iff₀ hr).mp hU
    have hR := (div_le_iff₀ hr).mp hBand.2
    linarith only [hU', hR, hSum]
  linarith only [hReq, hLow, hE₀]

end QG.Scalar.Dynamics.Radiation
