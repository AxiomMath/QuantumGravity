import QG.Scalar.Dynamics.Radiation.Shifts.ShiftedTail
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Integration.Placement.RelativeOrders

/-! Tail at incident order 5/3 for the true physical charge. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

private theorem charge_tail_price {L s ρ σ : ℝ} (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hρ : ρ ≤ 1) (hσ : L^σ ≤ s)
    (hGap : 1/120 - ρ*(5/3) ≤ -1 - 1/200 + σ*(1/3)) :
    L^(1/120 : ℝ)*((1+s)*(L^ρ)⁻¹ + L⁻¹)^(5/3 : ℝ) ≤
      L⁻¹*s^2*(3 : ℝ)^(5/3 : ℝ)*L^(-(1/200) : ℝ) := by
  have hLp := zero_lt_one.trans_le hL
  have hsp := zero_lt_one.trans_le hs
  have hr : L^ρ ≤ L := by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL hρ
  have hBase : (1+s)*(L^ρ)⁻¹ + L⁻¹ ≤ 3*s*(L^ρ)⁻¹ := by
    have hi := one_div_le_one_div_of_le (by positivity) hr
    rw [one_div, one_div] at hi
    linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (L^ρ)⁻¹)]
  have hScale : L^(1/120 : ℝ)*((L^ρ)⁻¹)^(5/3 : ℝ) ≤
      L⁻¹ * L^(-(1/200) : ℝ) * s^(1/3 : ℝ) := by
    calc
      _ = L^(1/120 - ρ*(5/3) : ℝ) := by
        rw [Real.rpow_sub hLp, Real.rpow_mul hLp.le, Real.inv_rpow (by positivity),
          div_eq_mul_inv _ ((L^ρ)^(5/3 : ℝ))]
      _ ≤ L^(-1 - 1/200 + σ*(1/3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hGap
      _ = L⁻¹ * L^(-(1/200) : ℝ) * (L^σ)^(1/3 : ℝ) := by
        rw [Real.rpow_add hLp, sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_neg_one,
          Real.rpow_mul hLp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hσ (by norm_num)) (by positivity)
  have hS : s^(1/3 : ℝ) * s^(5/3 : ℝ) = s^2 := by
    rw [← Real.rpow_add hsp, show (1/3 + 5/3 : ℝ) = 2 by norm_num, Real.rpow_two]
  calc
    _ ≤ L^(1/120 : ℝ)*(3*s*(L^ρ)⁻¹)^(5/3 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hBase (by norm_num)) (by positivity)
    _ = L^(1/120 : ℝ)*((L^ρ)⁻¹)^(5/3 : ℝ) * (3*s)^(5/3 : ℝ) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 3*s) (by positivity)]
      ring
    _ ≤ L⁻¹ * L^(-(1/200) : ℝ) * s^(1/3 : ℝ) * (3*s)^(5/3 : ℝ) :=
      mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hsp.le, ← hS]; ring

/-- On either side of the clock split, a shifted physical estimate with
loss 1/120 gives a single decaying price for the entire projected tail.
The order-one comparison is on the original maximal domain. -/
theorem largeCharge_tail_of_shifted (w : Field x) (d : History) (L b : ℕ → ℝ)
    (small : ℕ → Prop) [DecidablePred small]
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (hBroad : ∀ᶠ n in atTop, ¬ small n → (L n)^(99/100 : ℝ) ≤ countScale L b n)
    (hEnergy : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ 1 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hShift : ∀ᶠ n in atTop, ShiftedWord x.F.energy (exitRun w d (L n) (b n))
      (countScale L b n) 1 (C * (L n)^(1/120 : ℝ))) :
    ∃ price : ℕ → ℝ, Tendsto price atTop (𝓝 0) ∧
      let cap (n : ℕ) := if small n then (L n)^(9/10 : ℝ) else (L n)^(41/100 : ℝ)
      ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power (5/3)) v z →
        ∃ y, Graph x.D.energy.operator (exitRun w d (L n) (b n)
          (x.F.scaling (L n) (x.F.energy.P (Ioi (cap n-1)) v))) y ∧
          ‖y‖ ≤ (L n*b n^4)*price n*‖z‖ := by
  obtain ⟨K,hK,hE⟩ := hEnergy
  let A := K*C*(3:ℝ)^(5/3 : ℝ)
  refine ⟨fun n => A * (L n)^(-(1/200) : ℝ), ?_, ?_⟩
  · simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/200)).comp hL).const_mul A
  intro cap
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_ge_atTop 1), hBroad, hShift] with n hLn hsn hb hV
  intro v z hz
  have hLp := zero_lt_one.trans_le hLn
  have hs₀ := zero_lt_one.trans_le hsn
  have hR : 1 ≤ cap n := by
    dsimp only [cap]
    split <;> exact Real.one_le_rpow hLn (by norm_num)
  let P := x.F.energy.P (Ioi (cap n-1))
  have hHigh : ∀ᵐ e ∂x.F.energy.law (P v), cap n < 1+e := by
    filter_upwards [response_projection_supported x.F.energy
      (measurableSet_Ioi (a := cap n-1)) v] with e he
    have he' : cap n-1 < e := he
    linarith
  have hz' : Graph (x.F.energy.power (5*1/3)) (P v) (P z) := by
    rw [mul_one]
    exact projectionGraph measurableSet_Ioi (powerMeas _) hz
  obtain ⟨y, hy, hyN⟩ := hV.tail S hF hs₀.le hLp hR zero_le_one (by positivity) hHigh hz'
  rw [mul_one] at hyN
  obtain ⟨r, hr, hrN⟩ := (transportBound (sharpReturn_energy_transport x) 1 _ _).mpr
    (hE _ (mem_univ _) _ hy)
  obtain ⟨g,hg,hgN⟩ := graphOfDomination freqMeas (powerMeas 1) hr zero_le_one
    ((positiveAE (sharpReturn_trueEnergy_nonnegative x) _).mono fun e he => by
      simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg he,
        Real.norm_of_nonneg (add_nonneg zero_le_one he), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
  rw [one_mul] at hgN
  refine ⟨g,hg,hgN.trans (hrN.trans ?_)⟩
  let s := countScale L b n
  have hPrice : (L n)^(1/120 : ℝ)*((1+s)*(cap n)⁻¹ + (L n)⁻¹)^(5/3 : ℝ) ≤
      (L n)⁻¹*s^2*(3:ℝ)^(5/3 : ℝ)*(L n)^(-(1/200) : ℝ) := by
    dsimp only [cap]
    split
    · exact charge_tail_price (σ := 0) hLn hsn (by norm_num)
        (by simpa only [Real.rpow_zero]) (by norm_num)
    · next h => exact charge_tail_price hLn hsn (by norm_num) (hb h) (by norm_num)
  have hEq : (L n)⁻¹*s^2 = L n*b n^4 := by
    dsimp only [s, countScale]
    field_simp
  have hzN : ‖P z‖ ≤ ‖z‖ := response_projection_contract x.F.energy measurableSet_Ioi z
  apply (mul_le_mul_of_nonneg_left hyN hK).trans
  calc
    _ = K*C * ((L n)^(1/120 : ℝ)*((1+s)*(cap n)⁻¹ + (L n)⁻¹)^(5/3 : ℝ)) * ‖P z‖ :=
      by dsimp only [s]; ring
    _ ≤ K*C * ((L n)⁻¹*s^2*(3:ℝ)^(5/3 : ℝ)*(L n)^(-(1/200) : ℝ)) * ‖z‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPrice (by positivity)) hzN (norm_nonneg _) (by positivity)
    _ = _ := by rw [hEq]; dsimp only [A]; ring

end QG.Scalar.Dynamics.Radiation
