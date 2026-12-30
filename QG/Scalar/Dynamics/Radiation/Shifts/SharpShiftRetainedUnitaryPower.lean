import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitary

/-! Ordinary real graph prices and their shifted retained estimates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem retained_shift_from_power {H : Hilbert} {E : Spectrum H}
    (hE : E.nonnegative) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    {v y : H.E} (hy : Graph (E.power m) v y) :
    (impulseShiftedEnergy E s).graphBound m v (2^m * (‖y‖ + (1+s)^m * ‖v‖)) := by
  let a : ℂ := ((1+s)^m : ℝ)
  have hSum := graphAdd (powerMeas m) measurable_const hy (graphConst E v a)
  have hShift : Measurable (fun e => powerSymbol m (s+e)) := (powerMeas m).comp (by fun_prop)
  obtain ⟨z, hz, hn⟩ := graphOfDomination hShift ((powerMeas m).add measurable_const)
    hSum (show 0 ≤ (2 : ℝ)^m by positivity) (by
      filter_upwards [positiveAE hE v] with e he
      have hA : 0 ≤ 1+s := by positivity
      have hK : 0 ≤ 1+e := by positivity
      have hS : 0 ≤ 1+(s+e) := by positivity
      simp only [powerSymbol, a, Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hS m),
        Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg hK m) (Real.rpow_nonneg hA m))]
      rcases le_total (1+e) (1+s) with h | h
      · calc
          _ ≤ (2*(1+s))^m := Real.rpow_le_rpow hS (by linarith) hm
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hA]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hK m))
              (by positivity)
      · calc
          _ ≤ (2*(1+e))^m := Real.rpow_le_rpow hS (by linarith) hm
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hK]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hA m))
              (by positivity))
  refine ⟨z, (impulseShiftedEnergy_graph E s m v z).mpr hz, hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1+s)^m)]

/-- A nonnegative real graph order propagates at every nonnegative shift on
the same physical energy spectrum. -/
theorem sharp_retained_shifted_power_of_power (hE : x.F.energy.nonnegative)
    {s m M : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hM : 0 ≤ M) (U : Unitary x.H x.H)
    (hU : ∀ v y : x.H.E, Graph (x.F.energy.power m) v y →
      x.F.energy.graphBound m (U v) (M * ‖y‖)) :
    RetainedShiftPowerBound s m U (2^m*(M+1)) := by
  intro v z hz
  obtain ⟨y, hy, hyN⟩ := impulse_power_from_shift hE hs hm le_rfl hz
  simp only [sub_self, neg_zero, Real.rpow_zero, one_mul] at hyN
  obtain ⟨u, hu, huN⟩ := hU v y hy
  obtain ⟨w, hw, hwN⟩ := retained_shift_from_power hE hs hm hu
  obtain ⟨v', hv', hvN⟩ := impulse_power_from_shift hE hs (show (0 : ℝ) ≤ 0 from le_rfl) hm hz
  rw [← (powerZero x.F.energy _ _).mp hv', sub_zero, Real.rpow_neg (by positivity)] at hvN
  have hShift : (1+s)^m * ‖v‖ ≤ ‖z‖ := by
    have hvB := mul_le_mul_of_nonneg_left hvN (show 0 ≤ (1+s)^m by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (1+s)^m ≠ 0), one_mul] at hvB
  refine ⟨w, hw, hwN.trans ?_⟩
  rw [U.norm_map, mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (huN.trans (mul_le_mul_of_nonneg_left hyN hM)) hShift) (by positivity)

/-- The countable retained square price from an ordinary real power bound.
Both the cutoff and the constant are uniform in the shift and the unitary. -/
theorem sharp_shift_retained_unitary_of_power (S : Sectors x.H) (C : ℝ)
    (hF : x.F = S.fock c.hbar) (hC : 1 ≤ C) {q : ℝ} (hq : 0 ≤ q) (B : ℝ) :
    ∃ R₁ ≥ Real.exp 1, ∃ K ≥ (1 : ℝ), ∀ Rmin ≥ R₁,
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
        (top : ℝ) (order : ResponseRetainedRow ≃ ℕ) (U : Unitary x.H x.H),
        RetainedTTTransport B U → ∀ {s M : ℝ}, 0 ≤ s → 0 ≤ M →
        (∀ v y, Graph (x.F.energy.power (3/5*q)) v y →
          x.F.energy.graphBound (3/5*q) (U v) (M * ‖y‖)) → ∀ v : x.H.E,
        let col := responseRetainedVector S C Rmin patch top order
        let w := fun i : ResponseRetainedRow => (r i.2.1+s)^q
        Summable (fun i => (w i)^2 * ‖col v i‖^2) →
          let z := ∑' i, col v i
          let g := fun i => (w i)^2 * ‖col (U z) i‖^2
          Summable g ∧ (∑' i, g i) ≤ K*(1+M^2) * ∑' i, (w i)^2 * ‖col v i‖^2 := by
  let m := 3/5*q
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨R₁,hR₁,K,hK,hRet⟩ := sharp_shift_retained_unitary_of_shifted_power S C hF hC hq B
  let D : ℝ := 1 + 2 * (2^m)^2
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨R₁,hR₁,K*D,one_le_mul_of_one_le_of_one_le hK hD,?_⟩
  intro Rmin hRmin patch top order U hTT s M hs hM hPower v col w hPrice z g
  have hE : x.F.energy.nonnegative := by rw [hF]; exact (S.energyScale c.quantum).nonnegative
  have hP := sharp_retained_shifted_power_of_power hE hs hm hM U hPower
  obtain ⟨hSum,hNorm⟩ := hRet Rmin hRmin patch top order U hTT hs
    (show 0 ≤ 2^m*(M+1) by positivity) hP v hPrice
  have hFactor : 1+(2^m*(M+1))^2 ≤ D*(1+M^2) := by
    have hFirst : (M+1)^2 ≤ 2*(1+M^2) := by nlinarith [sq_nonneg (M-1)]
    calc
      _ = 1+(2^m)^2*(M+1)^2 := by ring
      _ ≤ (1+M^2)+(2^m)^2*(2*(1+M^2)) :=
        add_le_add (le_add_of_nonneg_right (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hFirst (sq_nonneg _))
      _ = _ := by unfold D; ring
  refine ⟨hSum,hNorm.trans ?_⟩
  rw [mul_assoc K D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor (zero_le_one.trans hK))
    (tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end QG.Scalar.Dynamics.Radiation
