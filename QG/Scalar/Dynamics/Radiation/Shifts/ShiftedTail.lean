import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Dilation of the shifted whole-word estimate on unbounded incident energies. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open private closing_scaled_multiplier
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- Physical graph estimate of Volume II, shifted annular impulses. The shift applies to
the incident energy before any letter of the word. -/
def ShiftedWord (E : Spectrum H) (V : Unitary H H) (s m C : ℝ) : Prop :=
  ∀ v z : H.E, Graph (E.mult fun e => powerSymbol (5*m/3) (s + e)) v z →
    E.graphBound m (V v) (C * ‖z‖)

private theorem tail_symbol {s L R e p : ℝ} (hs : 0 ≤ s) (hL : 0 < L)
    (hR : 1 ≤ R) (he : R < 1+e) (hp : 0 ≤ p) :
    ‖powerSymbol p (s + e/L)‖ ≤ ((1+s)*R⁻¹ + L⁻¹)^p * ‖powerSymbol p e‖ := by
  have hE : 0 ≤ e := by linarith
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hOne : 1 ≤ R⁻¹*(1+e) := by
    rw [inv_mul_eq_div, le_div_iff₀ hRp, one_mul]
    exact he.le
  simp only [powerSymbol, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + (s + e/L)) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  calc
    _ = (1+s)*1 + e/L := by ring
    _ ≤ (1+s)*(R⁻¹*(1+e)) + (1+e)/L :=
      add_le_add (mul_le_mul_of_nonneg_left hOne (by positivity))
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL.le)
    _ = _ := by ring

/-- On the high comoving projection the physical shifted input is
controlled at the original incident order, including arbitrary upper energies. -/
theorem shifted_incident_tail (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {s L R p : ℝ} (hs : 0 ≤ s) (hL : 0 < L) (hR : 1 ≤ R) (hp : 0 ≤ p)
    {v z : x.H.E} (hhigh : ∀ᵐ e ∂x.F.energy.law v, R < 1+e)
    (hz : Graph (x.F.energy.power p) v z) :
    ∃ y, Graph (x.F.energy.mult fun e => powerSymbol p (s + e)) (x.F.scaling L v) y ∧
      ‖y‖ ≤ ((1+s)*R⁻¹ + L⁻¹)^p * ‖z‖ := by
  let f (e : ℝ) := powerSymbol p (s + e/L)
  have hf : Measurable f := (powerMeas p).comp (by fun_prop)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨y, hy, hyN⟩ := graphOfDomination hf (powerMeas p) hz
    (by positivity : 0 ≤ ((1+s)*R⁻¹ + L⁻¹)^p)
    (hhigh.mono fun _ he => tail_symbol hs hL hR he hp)
  rw [hF] at hy ⊢
  refine ⟨S.scaling L y, ?_, ((S.scaling L).norm_map y).le.trans hyN⟩
  have h := closing_scaled_multiplier c S hL hf hy
  have heq : (fun e => f (L*e)) = fun e => powerSymbol p (s+e) := by
    funext e
    dsimp only [f]
    rw [mul_comm, mul_div_cancel_right₀ _ hL.ne']
  rw [heq] at h
  exact h

/-- Tail before inverse dilation. This form also applies to the charge
estimate at order one. -/
theorem ShiftedWord.tail {V : Unitary x.H x.H} {s L R m C : ℝ}
    (hV : ShiftedWord x.F.energy V s m C)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 ≤ s) (hL : 0 < L) (hR : 1 ≤ R) (hm : 0 ≤ m) (hC : 0 ≤ C)
    {v z : x.H.E} (hhigh : ∀ᵐ e ∂x.F.energy.law v, R < 1+e)
    (hz : Graph (x.F.energy.power (5*m/3)) v z) :
    x.F.energy.graphBound m (V (x.F.scaling L v))
      (C * ((1+s)*R⁻¹ + L⁻¹)^(5*m/3) * ‖z‖) := by
  obtain ⟨y, hy, hyN⟩ := shifted_incident_tail S hF hs hL hR (by positivity) hhigh hz
  obtain ⟨w, hw, hwN⟩ := hV _ _ hy
  exact ⟨w, hw, hwN.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hyN hC)⟩

/-- The high-tail field of the bounded-count price. It uses the
physical word at loss m/4 and holds for every phase. -/
theorem outgoing_tail_of_shifted (w : Field x) (d : History) (L b γ : ℕ → ℝ)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hShift : ∀ᶠ n in atTop, ShiftedWord x.F.energy (exitRun w d (L n) (b n))
      (countScale L b n) m (C * (L n)^(m/4))) :
    ∀ᶠ n in atTop, ∀ v z : x.H.E,
      (∀ᵐ e ∂x.F.energy.law v, (L n)^(9/10 : ℝ) < 1+e) →
      Graph (x.F.energy.power (5*m/3)) v z →
      x.F.energy.graphBound m (rareReturnOutgoingActual w d L b γ n v)
        (C*(L n)^(m+m/4)*(((1+countScale L b n)*(L n)^(-(9/10) : ℝ)
          +(L n)^(-(1:ℝ)))^(5*m/3))*‖z‖) := by
  filter_upwards [hShift, hL.eventually (eventually_ge_atTop 1)] with n hV hn
  intro v z hhigh hz
  have hLp := zero_lt_one.trans_le hn
  have hs : 0 ≤ countScale L b n := mul_nonneg hLp.le (sq_nonneg _)
  obtain ⟨y, hy, hyN⟩ := hV.tail S hF hs hLp
    (Real.one_le_rpow hn (by norm_num)) hm.le (by positivity) hhigh hz
  have hScaled : x.F.energy.graphBound m
      ((x.F.scaling (L n)).symm (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
      ((L n)^m * ‖y‖) := by
    rw [hF] at hy ⊢
    have hi := sharpReturn_inverseScaling_power c S hLp hm.le hy
    rw [max_eq_right hn] at hi
    exact hi
  obtain ⟨u, hu, huN⟩ := hScaled
  refine ⟨cis (-γ n) • u, ?_, ?_⟩
  · exact graphMem.mpr ((x.F.energy.power m).graph.smul_mem (cis (-γ n)) (graphMem.mp hu))
  · have hPhase : ‖cis (-γ n)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [norm_smul, hPhase, one_mul]
    refine huN.trans ((mul_le_mul_of_nonneg_left hyN (by positivity : 0 ≤ (L n)^m)).trans_eq ?_)
    rw [Real.rpow_add hLp, Real.rpow_neg hLp.le, Real.rpow_neg_one]
    ring

end QG.Scalar.Dynamics.Radiation
