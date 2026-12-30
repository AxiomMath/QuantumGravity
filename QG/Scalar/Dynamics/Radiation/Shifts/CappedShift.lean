import QG.Scalar.Dynamics.Radiation.Shifts.CappedOrders
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftedTail

/-! Closing the unrestricted input graph from a moving ball and the physical shift. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- The literal comoving exit before choosing a scalar phase. -/
abbrev comovingExit (w : Field x) (d : History) (L b : ℕ → ℝ) (n : ℕ) : Op x.H :=
  comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))

private theorem cap_tail_price {L m K s : ℝ} (hL : 1 ≤ L) (hm : 0 < m)
    (hs : 0 ≤ s) (hK : 2+s ≤ K) :
    L^m * (L^(m/4)*((1+s)*(L^(3/4 : ℝ))⁻¹ + L⁻¹)^(5*m/3)) ≤ K^(5*m/3) := by
  have hLp := zero_lt_one.trans_le hL
  have hK₀ : 0 ≤ K := by linarith
  have hBase : (1+s)*(L^(3/4 : ℝ))⁻¹ + L⁻¹ ≤ K*L^(-(3/4) : ℝ) := by
    rw [← Real.rpow_neg hLp.le, ← Real.rpow_neg_one]
    have hi := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1:ℝ) ≤ -(3/4))
    linarith [mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ L^(-(3/4) : ℝ))]
  calc
    _ ≤ L^m * (L^(m/4)*(K*L^(-(3/4) : ℝ))^(5*m/3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hBase (by positivity)) (by positivity)) (by positivity)
    _ = (L^m * L^(m/4) * L^(-(3/4)*(5*m/3))) * K^(5*m/3) := by
      rw [Real.mul_rpow hK₀ (by positivity), Real.rpow_mul hLp.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add hLp, ← Real.rpow_add hLp,
        show m + m/4 + -(3/4)*(5*m/3) = 0 by ring, Real.rpow_zero, one_mul]

/-- At the cut L^(3/4), the margin m/4 in the shifted price is
exactly paid by inverse dilation and the 5m/3 input. -/
theorem outgoingOrders_of_cap_and_shift (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hCap : CappedOrders x L (comovingExit w d L b))
    (hShift : ∀ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ShiftedWord x.F.energy (exitRun w d (L n) (b n)) (countScale L b n) m
        (C * (L n)^(m/4))) :
    OutgoingOrders x (comovingExit w d L b) := by
  intro m hm
  obtain ⟨B,hB⟩ := hb
  let K := 2 + max B 0
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨A,hA,ha⟩ := hCap m (5*m/3) hm (by linarith) (3/4) (by norm_num) (by norm_num)
  obtain ⟨C,hC,hc⟩ := hShift m hm
  refine ⟨A+C*K^(5*m/3),by positivity,?_⟩
  filter_upwards [ha,hc,hL.eventually (eventually_ge_atTop 1)] with n hLow hV hn
  intro v z hz
  let E := x.F.energy
  let U := comovingExit w d L b n
  let R := (L n)^(3/4 : ℝ)
  let T := E.P (Ioi (R-1))
  have hLp := zero_lt_one.trans_le hn
  have hs : 0 ≤ countScale L b n := mul_nonneg hLp.le (sq_nonneg _)
  have hHigh : ∀ᵐ e ∂E.law (T v), R < 1+e := by
    filter_upwards [response_projection_supported E (measurableSet_Ioi (a := R-1)) v]
      with e he
    have he' : R-1 < e := he
    linarith
  have hR : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
  obtain ⟨y,hy,hyN⟩ := hV.tail S hF hs hLp hR hm.le (by positivity) hHigh
    (projectionGraph measurableSet_Ioi (powerMeas _) hz)
  have hU : E.graphBound m (U (T v)) ((L n)^m * ‖y‖) := by
    change x.F.energy.graphBound m
      ((x.F.scaling (L n)).symm (exitRun w d (L n) (b n) (x.F.scaling (L n) (T v)))) _
    rw [hF] at hy ⊢
    have hi := sharpReturn_inverseScaling_power c S hLp hm.le hy
    rw [max_eq_right hn] at hi
    exact hi
  have hPrice := cap_tail_price hn hm hs
    (show 2+countScale L b n ≤ K from add_le_add_right ((hB n).trans (le_max_left B 0)) 2)
  have hTail : E.graphBound m (U (T v)) (C*K^(5*m/3)*‖z‖) := by
    obtain ⟨u,hu,huN⟩ := hU
    refine ⟨u,hu,huN.trans ((mul_le_mul_of_nonneg_left hyN (by positivity : 0 ≤ (L n)^m)).trans ?_)⟩
    calc
      _ = C * ((L n)^m * ((L n)^(m/4)*((1+countScale L b n)*R⁻¹+(L n)⁻¹)^(5*m/3))) *
        ‖T z‖ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hPrice hC)
        (response_projection_contract E measurableSet_Ioi z) (norm_nonneg _) (by positivity)
  have hSplit : E.P (Iic (R-1)) v + T v = v := by
    simpa only [compl_Iic] using response_projection_complement (x := x)
      (Iic (R-1)) measurableSet_Iic v
  have hFirst : E.graphBound m (U (E.P (Iic (R-1)) v)) (A*‖z‖) := hLow v z hz
  have hSum := outgoing_graph_add E hFirst hTail
  rw [← map_add, hSplit, ← add_mul] at hSum
  exact hSum

end QG.Scalar.Dynamics.Radiation
