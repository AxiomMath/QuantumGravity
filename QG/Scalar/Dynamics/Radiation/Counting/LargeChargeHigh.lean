import QG.Scalar.Dynamics.Radiation.Counting.QuietPrices
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftedCharge

/-! A common physical price for closing lists. The eighth graph of the true
energy on the broad branch follows from this price and the energy map. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private closing_scaled_multiplier
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- Use the shift at arbitrary small losses on the same history in both
the bounded and divergent regimes. Strengths may vanish at some dates. -/
def PhysicalShift (w : Field x) : Prop :=
  ∀ {d}, closing c d → ∀ m ζ : ℝ, 0 < m → 0 < ζ → ∃ C ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ t : ℝ, |t| ≤ 1 → ShiftedWord x.F.energy (exitRun w d l t) (l*t^2) m (C*l^ζ)

theorem PhysicalShift.bounded {w : Field x} (h : PhysicalShift w) : ClosingShift w := by
  intro L b hL hb d hd m hm
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC,hV⟩ := h hd m (m/4) hm (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hL.eventually hV, hL.eventually_gt_atTop B, hL.eventually_gt_atTop 0]
    with n hV hLn hL₀
  apply hV
  have hb₁ : b n ^ 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ hL₀.le
    rw [mul_one]
    exact (hB n).trans_lt hLn
  exact le_of_not_gt fun h => by nlinarith [sq_abs (b n)]

theorem PhysicalShift.small {w : Field x} (h : PhysicalShift w) {d : History}
    (hd : closing c d) (hb : SmallSignal L b) {m : ℝ} (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ShiftedWord x.F.energy (exitRun w d (L n) (b n))
      (countScale L b n) m (C*(L n)^(1/120:ℝ)) := by
  obtain ⟨C,hC,hV⟩ := h hd m (1/120) hm (by norm_num)
  refine ⟨C,hC,?_⟩
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hb.2).abs
  filter_upwards [hb.1.eventually hV, hAbs.eventually (ge_mem_nhds zero_lt_one)] with n hV ht
  exact hV _ ht

private theorem broad_incident (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {l t : ℝ} (hl : 1 ≤ l) (ht : |t| ≤ 1) {v : x.H.E}
    (hv : ∀ᵐ e ∂x.F.energy.law v, 1+e ≤ l^(41/100:ℝ)) :
    ∃ z, Graph (x.F.energy.mult fun e => powerSymbol (5*8/3) (l*t^2+e))
      (x.F.scaling l v) z ∧ ‖z‖ ≤ (3*l)^(40/3:ℝ)*‖v‖ := by
  let f (e : ℝ) := powerSymbol (5*8/3) (l*t^2+e/l)
  have hf : Measurable f := (powerMeas _).comp (by fun_prop)
  have hl₀ := zero_lt_one.trans_le hl
  have ht₁ : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hCap : l^(41/100:ℝ) ≤ l := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl
      (show (41/100:ℝ) ≤ 1 by norm_num)
  have hBound : ∀ᵐ e ∂x.F.energy.law v,
      ‖f e‖ ≤ (3*l)^(40/3:ℝ)*‖(1:ℝ → ℂ) e‖ := by
    filter_upwards [hv,positiveAE (freeOrbit x.F c.quantum).positive v] with e he he₀
    simp only [f, powerSymbol, Pi.one_apply, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+(l*t^2+e/l)) _)]
    rw [show (5*8/3:ℝ) = 40/3 by norm_num]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hDiv : e/l ≤ 1 := (div_le_one hl₀).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left ht₁ hl₀.le]
  have hOne : Graph (x.F.energy.mult (1:ℝ → ℂ)) v v := by
    simpa only [boundedOne] using graphBounded x.F.energy bbOne v
  obtain ⟨z,hz,hzn⟩ := graphOfDomination hf bbOne.1 hOne (by positivity) hBound
  rw [hF] at hz ⊢
  refine ⟨S.scaling l z, ?_, ((S.scaling l).norm_map z).le.trans hzn⟩
  have h := closing_scaled_multiplier c S hl₀ hf hz
  have heq : (fun e => f (l*e)) = fun e => powerSymbol (5*8/3) (l*t^2+e) := by
    funext e
    dsimp only [f]
    rw [mul_comm l e, mul_div_cancel_right₀ _ hl₀.ne']
  rw [heq] at h
  exact h

/-- Actual physical energy, with its eighth maximal graph, uniformly
on the entire pre-dilation input through L^.41. -/
theorem largeCharge_eighth_of_shifted (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hb : SmallSignal L b)
    (hEnergy : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ 8 8)
    {C : ℝ} (hC : 0 ≤ C)
    (hShift : ∀ᶠ n in atTop, ShiftedWord x.F.energy (exitRun w d (L n) (b n))
      (countScale L b n) 8 (C*(L n)^(1/120 : ℝ))) :
    ∃ H ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v,
        1+e ≤ (L n)^(41/100 : ℝ)) →
      x.D.energy.graphBound 8 (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        (H*(L n)^(40/3+1/120 : ℝ)*‖v‖) := by
  obtain ⟨K,hK,hE⟩ := hEnergy
  refine ⟨K*C*(3:ℝ)^(40/3:ℝ), by positivity, ?_⟩
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hb.2).abs
  filter_upwards [hShift, hb.1.eventually (eventually_ge_atTop 1),
    hAbs.eventually (ge_mem_nhds zero_lt_one)] with n hV hL ht
  intro v hv
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨y,hy,hyn⟩ := broad_incident S hF hL ht hv
  obtain ⟨z,hz,hzn⟩ := hV _ _ hy
  obtain ⟨z',hz',hzn'⟩ := (transportBound (sharpReturn_energy_transport x) 8 _ _).mpr
    (hE _ (mem_univ _) _ hz)
  refine ⟨z',hz',hzn'.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hzn hK).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyn
    (show 0 ≤ C * (L n)^(1/120:ℝ) by positivity)) hK).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hLp.le, Real.rpow_add hLp]
  ring

end QG.Scalar.Dynamics.Radiation
