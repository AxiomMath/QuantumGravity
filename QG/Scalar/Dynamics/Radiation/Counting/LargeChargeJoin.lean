import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Passing from capped incident prices to the full physical return law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private closing_band_incident_norm from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c}

/-- Include the genuine unbounded incident tail, then replace the fitted
centre at the scale of the mean charge. -/
theorem largeCharge_of_dyadic_and_tail (w : Field x) (d : History) (r : Amp)
    {L b cap bandPrice tailPrice : ℕ → ℝ} {M : ℕ → Four}
    (hA : ∀ᶠ n in atTop, 0 < L n * b n ^ 4)
    (hCap : Tendsto cap atTop atTop)
    (hBandPrice : Tendsto bandPrice atTop (𝓝 0))
    (hTailPrice : Tendsto tailPrice atTop (𝓝 0))
    (hM : Tendsto M atTop (𝓝 (meanCharge c r)))
    (hBand : ∀ᶠ n in atTop, 0 ≤ bandPrice n ∧
      ∀ j : ℕ, (2 : ℝ)^j ≤ cap n → ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧ 1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ cap n) →
      let a := L n * b n ^ 4
      CenteredChargeBound x (a • M n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        (a * bandPrice n * ((2 : ℝ)^j)^(3/2 : ℝ) * ‖v‖))
    (hTail : ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power (5/3)) v z →
      ∃ y, Graph x.D.energy.operator (exitRun w d (L n) (b n)
        (x.F.scaling (L n) (x.F.energy.P (Ioi (cap n-1)) v))) y ∧
          ‖y‖ ≤ (L n * b n ^ 4) * tailPrice n * ‖z‖)
    {v : x.H.E} (hv : v ∈ (x.F.energy.power (5/3)).domain) :
    LargeCharge w d r L b v := by
  obtain ⟨z,hz⟩ := graphExists.mp hv
  let p : ℝ := 5/3
  let q : ℝ := 3/2
  let K : ℝ := 1+(1-(2 : ℝ)^(q-p))⁻¹
  let P (n : ℕ) : ℝ :=
    (bandPrice n*K + (tailPrice n + ‖M n‖*(cap n)^(-p)))*‖z‖ +
      ‖M n - meanCharge c r‖*‖v‖
  have hCapPrice : Tendsto (fun n => (cap n)^(-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [p])).comp hCap
  have hMPrice : Tendsto (fun n => ‖M n - meanCharge c r‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hM.sub (tendsto_const_nhds (x := meanCharge c r))).norm
  have hP : Tendsto P atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero] using
      (((hBandPrice.mul_const K).add (hTailPrice.add (hM.norm.mul hCapPrice))).mul_const ‖z‖).add
        (hMPrice.mul_const ‖v‖)
  intro ε hε
  filter_upwards [hA, hCap.eventually (eventually_ge_atTop 1), hBand, hTail,
    hP.eventually_lt_const hε] with n ha hcap hb ht hPε
  dsimp only
  let a : ℝ := L n*b n^4
  let E := x.F.energy
  let V := (x.F.scaling (L n)).trans (exitRun w d (L n) (b n))
  let U := unitaryOp V
  let lo := E.P (Iic (cap n-1)) v
  let hi := E.P (Ioi (cap n-1)) v
  have hLo : CenteredChargeBound x (a • M n) (U lo) (a*bandPrice n*K*‖z‖) :=
    centeredCharge_dyadic_cap E (freeOrbit x.F c.quantum).positive U (a • M n)
      (by norm_num [p]) (by norm_num [p,q]) hcap (mul_nonneg ha.le hb.1) hb.2 hz
  have hHiNorm : ‖hi‖ ≤ (cap n)^(-p)*‖z‖ := by
    have hAE : ∀ᵐ e ∂E.law hi, cap n ≤ 1+e := by
      filter_upwards [response_projection_supported E (measurableSet_Ioi (a := cap n-1)) v]
        with e he
      have he' : cap n-1 < e := he
      linarith
    have hcap₀ := zero_lt_one.trans_le hcap
    exact (closing_band_incident_norm E (by norm_num [p]) hcap₀ hAE
      (projectionGraph measurableSet_Ioi (powerMeas p) hz)).trans
        (mul_le_mul_of_nonneg_left (response_projection_contract E measurableSet_Ioi z) (by positivity))
  have hUNorm (u : x.H.E) : ‖U u‖ = ‖u‖ := V.norm_map u
  obtain ⟨y,hy,hyN⟩ := ht v z hz
  have hHi : CenteredChargeBound x (a • M n) (U hi)
      (a * (tailPrice n + ‖M n‖*(cap n)^(-p)) * ‖z‖) := by
    apply (CenteredChargeBound.of_energy (C := a • M n)
      (show Graph x.D.energy.operator (U hi) y from hy)).mono
    rw [hUNorm, norm_smul, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ a * tailPrice n * ‖z‖ + (a*‖M n‖) * ((cap n)^(-p)*‖z‖) :=
        add_le_add hyN (mul_le_mul_of_nonneg_left hHiNorm (by positivity))
      _ = _ := by ring
  have hSplit : lo + hi = v := by
    simpa only [lo, hi, compl_Iic] using
      response_projection_complement (x := x) (Iic (cap n-1)) measurableSet_Iic v
  have hTotal := hLo.add hHi
  rw [← map_add, hSplit] at hTotal
  have hRecentered := hTotal.recenter (C' := a • meanCharge c r)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, hUNorm] at hRecentered
  apply hRecentered.rms
  calc
    _ = a * P n := by dsimp [P]; ring
    _ < a * ε := mul_lt_mul_of_pos_left hPε ha

end QG.Scalar.Dynamics.Radiation
