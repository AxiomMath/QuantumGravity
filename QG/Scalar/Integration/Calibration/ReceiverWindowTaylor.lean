import QG.Scalar.Integration.Calibration.ReceiverFiniteRows
import QG.Scalar.Integration.Operations.InstalledDyadicClockSchedule
import QG.Scalar.Fields.Transfers.MovingScheduledGateGraph

/-! Quadratic expansion of both physical receiver windows on their common
entered columns. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Recognition QG.Spectral QG.Scalar.Fields
open private chiBB from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private receiverMass_pos from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

open private gateProfile gateAngle from QG.Scalar.Integration.Operations.DyadicSquareGates
open private intervalStep from QG.Scalar.Fields.Occupation.NumberRow
open private scheduleGateAngle from QG.Scalar.Fields.Transfers.MovingDyadicGate

/-- The common clock and the spectral Taylor argument use the same
normalized gate profile on each active dyad. -/
theorem StageSchedule.installedDyadicClockSchedule_normalizedGate {A : ScheduleInputs}
    (S : StageSchedule A) (σ : Schedule)
    (hStep : ∀ j, S.dyadicDepth (j + 1) = S.dyadicDepth j ∨
      S.dyadicDepth (j + 1) = S.dyadicDepth j + 1) {j : ℕ} (hj : σ.floor ≤ j) :
    (S.installedDyadicClockSchedule σ hStep).χ j =
      fun t => normalizedScheduleGate (t / r j) := by
  funext t
  change dyadicGate σ.floor j t = normalizedScheduleGate (t / r j)
  rw [dyadicGate, ite_eq_left hj]
  unfold gateProfile gateAngle normalizedScheduleGate scheduleGateAngle intervalStep
  norm_num [div_eq_mul_inv]
  ring_nf
  simp

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- The quadratic column, with the exact first and second spectral
insertions on the original entered vector. -/
def receiverWindowQuadratic (χ : ℝ → ℝ) (a : ℝ) (v u₁ u₂ : x.H.E) : x.H.E :=
  (χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ + ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂

private theorem receiver_aperture_ratio {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {j : ℕ} (hj : j ∈ receiverDyadicAperture s (L * a / c.mass)) :
    |L / (c.mass * r j)| ≤ 16 / a := by
  have hm := receiverMass_pos c
  have hr : 0 < r j := by unfold r; positivity
  rw [abs_of_pos (div_pos hL (mul_pos hm hr)), div_le_div_iff₀ (mul_pos hm hr) ha]
  have hlo := (mem_receiverDyadicAperture.mp hj).2.1
  have hp := (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hlo
  have h := (div_le_iff₀ hm).mp hp
  nlinarith only [h]

/-- On a normalized schedule and within the physical aperture, both
windows have a quadratic approximation with a uniform coefficient times
the norm of the same third centered insertion. The coefficient depends
on the smooth windows and the positive lower bound for the center. -/
theorem receiverWindowTaylor_of_centeredGraphs (h : Canonical.BH.Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Cn Cw : ℝ, 0 ≤ Cn ∧ 0 ≤ Cw ∧
      ∀ {L a : ℝ} (_ : 0 < L) (_ : a₀ ≤ a) {j : ℕ},
        j ∈ receiverDyadicAperture s (L * a / c.mass) →
        ∀ {v u₁ u₂ u₃ : x.H.E},
          let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
          let χ (t : ℝ) := s.χ j (L * t / c.mass)
          let ξ (t : ℝ) := h.ξ ((L * t / c.mass) / r j)
          Graph (x.F.energy.mult d) v u₁ →
          Graph (x.F.energy.mult (d ^ 2)) v u₂ →
          Graph (x.F.energy.mult (d ^ 3)) v u₃ →
          ‖freeWindow x (s.χ j) v - receiverWindowQuadratic χ a v u₁ u₂‖ ≤ Cn * ‖u₃‖ ∧
          ‖freeWindow x (fun t => h.ξ (t / r j)) v - receiverWindowQuadratic ξ a v u₁ u₂‖ ≤
            Cw * ‖u₃‖ := by
  obtain ⟨N, hN, hNder⟩ := dyadicScheduleGate_derivative_bound 3
  have hξcompact : HasCompactSupport h.ξ :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (h.wide.2.1.trans Ioo_subset_Icc_self)
  obtain ⟨W, hW, hWder⟩ := hξcompact.exists_bound_iteratedFDeriv
    (contDiff_infty.mpr h.wide.1) 3
  let B := (16 / a₀) ^ 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨N * B / 6, W * B / 6, by positivity, by positivity,
    fun {L a} hL ha {j} hj {v u₁ u₂ u₃} => ?_⟩
  let χ (t : ℝ) := s.χ j (L * t / c.mass)
  let ξ (t : ℝ) := h.ξ ((L * t / c.mass) / r j)
  let β := L / (c.mass * r j)
  have hβ : |β| ^ 3 ≤ B := by
    apply pow_le_pow_left₀ (abs_nonneg _) _ 3
    exact (receiver_aperture_ratio hL (ha₀.trans_le ha) hj).trans
      (div_le_div_of_nonneg_left (by norm_num) ha₀ ha)
  have hjf := (mem_receiverDyadicAperture.mp hj).1
  have hχ : ContDiff ℝ 3 χ :=
    ((s.support j).1 3).comp ((contDiff_const.mul contDiff_id).div_const _)
  have hξ : ContDiff ℝ 3 ξ :=
    (h.wide.1 3).comp (((contDiff_const.mul contDiff_id).div_const _).div_const _)
  have hχder (t : ℝ) : |iteratedDeriv 3 χ t| ≤ N * B := by
    have he : s.χ j = dyadicScheduleGate s.floor j := by
      funext t
      rw [hSchedule j hjf]
      exact (ite_eq_left hjf).symm
    rw [show χ = fun t => dyadicScheduleGate s.floor j (L * t / c.mass) by
      simp only [χ, he]]
    exact (hNder s.floor j 3 le_rfl L c.mass t).trans (mul_le_mul_of_nonneg_left hβ hN)
  have hξder (t : ℝ) : |iteratedDeriv 3 ξ t| ≤ W * B := by
    have he : ξ = fun t => h.ξ (β * t) := by
      funext t
      simp only [ξ, β, div_eq_mul_inv, mul_inv_rev]
      ring_nf
    rw [he, iteratedDeriv_comp_const_mul (h.wide.1 3), abs_mul, abs_pow, mul_comm (|β| ^ 3)]
    have hW' : |iteratedDeriv 3 h.ξ (β * t)| ≤ W := by
      simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
        hWder 3 le_rfl (β * t)
    exact mul_le_mul hW' hβ (pow_nonneg (abs_nonneg _) _) hW
  have hξb : IsBoundedBorel (fun t => (h.ξ ((t / c.mass) / r j) : ℂ)) :=
    wideWindow_borel h j
  intro d χ₀ ξ₀ hd₁ hd₂ hd₃
  have hx (t : ℝ) : L * (t / L) / c.mass = t / c.mass := by rw [mul_div_cancel₀ _ hL.ne']
  have hχb' : IsBoundedBorel (fun t => (χ (t / L) : ℂ)) := by
    simpa only [χ, hx] using chiBB c s j
  have hξb' : IsBoundedBorel (fun t => (ξ (t / L) : ℂ)) := by
    simpa only [ξ, hx] using hξb
  have ht := measurable_id.div_const L
  obtain ⟨zn, hn, hnb⟩ := moving_spectral_gate_taylor x.F.energy ht hχ hχb'
    (mul_nonneg hN hB) hχder a bbOne.1 hd₁ hd₂ hd₃ (graphOne x.F.energy u₃)
  obtain ⟨zw, hw, hwb⟩ := moving_spectral_gate_taylor x.F.energy ht hξ hξb'
    (mul_nonneg hW hB) hξder a bbOne.1 hd₁ hd₂ hd₃ (graphOne x.F.energy u₃)
  rw [graphUnique hn (graphOne x.F.energy _)] at hnb
  rw [graphUnique hw (graphOne x.F.energy _)] at hwb
  exact ⟨by simpa only [χ, χ₀, id_eq, hx, freeWindow, receiverWindowQuadratic] using hnb,
    by simpa only [ξ, ξ₀, id_eq, hx, freeWindow, receiverWindowQuadratic] using hwb⟩

end QG.Scalar.Integration
