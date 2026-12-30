import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy

/-! Shifted free-energy graphs on the original Fock space. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

def impulseShiftedEnergy (E : Spectrum H) (s : ℝ) : Spectrum H :=
  (marginal E (show Measurable (fun e : ℝ => s+e) by fun_prop)).spectral

theorem impulseShiftedEnergy_graph (E : Spectrum H) (s p : ℝ) (v z : H.E) :
    Graph ((impulseShiftedEnergy E s).power p) v z ↔
      Graph (E.mult fun e => powerSymbol p (s+e)) v z :=
  marginalGraph E (show Measurable (fun e : ℝ => s+e) by fun_prop) (powerMeas p) v z

theorem impulseShiftedEnergy_nonnegative {E : Spectrum H} (hE : E.nonnegative)
    {s : ℝ} (hs : 0 ≤ s) : (impulseShiftedEnergy E s).nonnegative := by
  change E.P ((fun e : ℝ => s+e) ⁻¹' Iio 0) = 0
  ext v
  change E.P ((fun e : ℝ => s+e) ⁻¹' Iio 0) v = 0
  apply (lawZero E (measurableSet_Iio.preimage
    (show Measurable (fun e : ℝ => s+e) by fun_prop)) v).mp
  apply measure_mono_null (t := Iio 0)
  · intro e he
    change s+e < 0 at he
    change e < 0
    linarith
  · exact (lawZero E measurableSet_Iio v).mpr (by rw [hE, zero_apply])

theorem impulse_power_from_shift {E : Spectrum H} (hE : E.nonnegative)
    {s p q : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hpq : p ≤ q)
    {v z : H.E} (hz : Graph ((impulseShiftedEnergy E s).power q) v z) :
    E.graphBound p v ((1+s)^(-(q-p)) * ‖z‖) := by
  apply graphOfDomination (powerMeas p) ((powerMeas q).comp (by fun_prop))
    ((impulseShiftedEnergy_graph E s q v z).mp hz) (by positivity)
  filter_upwards [positiveAE hE v] with e he
  have hBase : 0 < 1+(s+e) := by positivity
  have hA : 0 < 1+s := by positivity
  change ‖powerSymbol p e‖ ≤ (1+s)^(-(q-p)) * ‖powerSymbol q (s+e)‖
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (by positivity : 0 ≤ 1+e) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
  rw [Real.rpow_neg hA.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hA _)]
  calc
    _ ≤ (1+(s+e))^p * (1+(s+e))^(q-p) := by
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hp)
        (Real.rpow_le_rpow hA.le (by linarith) (sub_nonneg.mpr hpq))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hBase]; congr 1; ring

theorem impulse_shift_from_power {E : Spectrum H} (hE : E.nonnegative)
    {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {v z : H.E} (hz : Graph (E.power m) v z) :
    (impulseShiftedEnergy E s).graphBound m v (2^m * (‖z‖ + (1+s)^m * ‖v‖)) := by
  let a : ℂ := ((1+s)^m : ℝ)
  have hSum := graphAdd (powerMeas m) measurable_const hz (graphConst E v a)
  have hShift : Measurable (fun e => powerSymbol m (s+e)) := (powerMeas m).comp (by fun_prop)
  obtain ⟨y, hy, hn⟩ := graphOfDomination hShift ((powerMeas m).add measurable_const)
    hSum (show 0 ≤ (2 : ℝ)^m by positivity) (by
      filter_upwards [positiveAE hE v] with e he
      have hA : 0 ≤ 1+s := by positivity
      have hK : 0 ≤ 1+e := by positivity
      have hS : 0 ≤ 1+(s+e) := by positivity
      simp only [powerSymbol, Real.rpow_natCast, a, Pi.add_apply, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hS _),
        Real.norm_of_nonneg (add_nonneg (pow_nonneg hK _) (pow_nonneg hA _))]
      rcases le_total (1+e) (1+s) with h | h
      · calc
          _ ≤ (2*(1+s))^m := pow_le_pow_left₀ hS (by linarith) m
          _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (by positivity)
      · calc
          _ ≤ (2*(1+e))^m := pow_le_pow_left₀ hS (by linarith) m
          _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_right (by positivity))
  exact ⟨y, (impulseShiftedEnergy_graph E s m v y).mpr hy, hn.trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1+s)^m)]))
      (by positivity))⟩

/-- A unitary with an ordinary graph bound inherits a uniform bound on
the shifted graph at the same integer order. -/
theorem impulse_shift_of_power_bound {E : Spectrum H} (hE : E.nonnegative)
    {s : ℝ} (hs : 0 ≤ s) (m : ℕ) (U : Unitary H H)
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ v z, Graph (E.power m) v z → E.graphBound m (U v) (C * ‖z‖))
    {v z : H.E} (hz : Graph ((impulseShiftedEnergy E s).power m) v z) :
    (impulseShiftedEnergy E s).graphBound m (U v) (2^m * (C+1) * ‖z‖) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨y, hy, hyN⟩ := impulse_power_from_shift hE hs hm le_rfl hz
  simp only [sub_self, neg_zero, Real.rpow_zero, one_mul] at hyN
  obtain ⟨x, hx, hxN⟩ := hU _ _ hy
  obtain ⟨w, hw, hwN⟩ := impulse_shift_from_power hE hs m hx
  obtain ⟨v', hv', hvN⟩ := impulse_power_from_shift hE hs (show (0 : ℝ) ≤ 0 from le_rfl) hm hz
  rw [← (powerZero E _ _).mp hv', sub_zero, Real.rpow_neg (by positivity),
    Real.rpow_natCast] at hvN
  refine ⟨w, hw, hwN.trans ?_⟩
  rw [U.norm_map, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hvB := mul_le_mul_of_nonneg_left hvN (show 0 ≤ (1+s)^m by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (1+s)^m ≠ 0), one_mul] at hvB
  linarith [mul_le_mul_of_nonneg_left hyN hC]

end QG.Scalar.Dynamics.Radiation
