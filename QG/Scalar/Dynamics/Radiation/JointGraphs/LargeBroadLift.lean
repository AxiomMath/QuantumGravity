import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergyTail
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadTailRates

/-! Strong limits and rapid clipping from polynomial energy bounds. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Convergence on all sufficiently large energy windows extends to the
higher energy graph when the window bounds are uniform in the sequence. -/
theorem broad_strong_of_energy {H : Hilbert} (E : Spectrum H) {k m : ℕ} (hkm : k < m)
    (T : ℕ → Op H)
    (hT : ∀ᶠ A : ℝ in atTop, ∀ u, E.P (Iic A) u = u →
      (∀ n, ‖T n u‖ ≤ A^k * ‖u‖) ∧ ∃ y, Tendsto (fun n => T n u) atTop (𝓝 y))
    {v z : H.E} (hv : Graph (E.power m) v z) :
    ∃ y, Tendsto (fun n => T n v) atTop (𝓝 y) := by
  let b (A : ℝ) := (2 : ℝ)^(k+1) * A^k * (A^m)⁻¹ * ‖z‖
  have hExponent : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
  have hDecay : Tendsto b atTop (𝓝 0) := by
    have hPower := tendsto_rpow_neg_atTop (sub_pos.mpr hExponent)
    have hScaled : Tendsto
        (fun A : ℝ => (2 : ℝ)^(k+1) * A^(-((m : ℝ) - k)) * ‖z‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hPower.const_mul ((2 : ℝ)^(k+1))).mul_const ‖z‖
    refine hScaled.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
    rw [neg_sub, Real.rpow_sub (zero_lt_one.trans_le hA)]
    simp only [b, Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hT
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have hThird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨B, hB, hBA, hSmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop A₀).and (hDecay.eventually_lt_const hThird))).exists
  let w := E.P (Iic B) v
  have hw : E.P (Iic B) w = w := by
    dsimp only [w]
    rw [← mul_apply_eq_comp, ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hTail (n : ℕ) : dist (T n v) (T n w) < ε / 3 := by
    rw [dist_eq_norm]
    exact (broad_energy_tail E hkm hB (T n)
      (fun A hAB u hu => (hA₀ A (hBA.trans hAB) u hu).1 n) hv).trans_lt hSmall
  obtain ⟨y, hy⟩ := (hA₀ B hBA w hw).2
  obtain ⟨j, hj⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq (ε / 3) hThird
  refine ⟨j, fun n hn => ?_⟩
  calc
    _ ≤ dist (T n v) (T n w) + dist (T n w) (T j w) + dist (T j w) (T j v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (T j w) (T j v)]
      linarith only [hTail n, hj n hn, hTail j]

/-- At the broad laboratory cap, clipping costs a rapidly decaying error
uniformly over operators with the given degree on every larger window. -/
theorem BroadInputs.rapid_clip {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L a) (h : BroadInputs x L R D v)
    (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let B := L n^(201/200 : ℝ)
      let u := pulseLabFrame x S (L n) (a n) (v n)
      ∀ T : Op x.H, (∀ A ≥ B, ∀ w, x.F.energy.P (Iic A) w = w → ‖T w‖ ≤ A^k * ‖w‖) →
        ‖T u - T (x.F.energy.P (Iic B) u)‖ ≤ L n^(-p) * D n := by
  obtain ⟨m, hkm, hRate⟩ := broad_energy_tail_rate (k := k) p hp
  obtain ⟨C, hC, hMoment⟩ := h.moment S hF hL ha m
  filter_upwards [hL.eventually_ge_atTop 1, h.1, hMoment, hL.eventually (hRate C hC)]
    with n hLn hInput hMoment hRate
  intro B u T hT
  obtain ⟨z, hz, hzNorm⟩ := hMoment
  have hB : 1 ≤ B := Real.one_le_rpow hLn (by norm_num)
  have hD : 0 ≤ D n := (norm_nonneg (v n)).trans hInput.2.2
  calc
    _ ≤ (2 : ℝ)^(k+1) * B^k * (B^m)⁻¹ * ‖z‖ :=
      broad_energy_tail x.F.energy hkm hB T hT hz
    _ ≤ (2 : ℝ)^(k+1) * B^k * (B^m)⁻¹ * (C * D n * L n^m) :=
      mul_le_mul_of_nonneg_left hzNorm (by positivity [zero_le_one.trans hB])
    _ ≤ _ := hRate hD

end QG.Scalar.Dynamics.Radiation
