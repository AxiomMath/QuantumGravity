import QG.Scalar.Integration.Calibration.RegisteredCalibrationExterior

/-! Subpower support for one actual calibration colour. For every
bounded-energy vector, all signed times agree with a finite prefix
that respects every layer cap. No generator norm enters the bound. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredCalibration

open ScalarModel Canonical.RadialDelay Scattering Scattering.ParticleCalibration
open NormedSpace Boson
open Scattering.RadialRegistration (base)
open private hardEnergy_le exteriorCut_fixed from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixReach
open private past_eq_of_energy_threshold from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFuture

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem retained {K : ℕ → Op x.H} {i m : ℕ} (U : Colour K i)
    {b M : ℝ} (hm : b < (2:ℝ)^(m*m-m)) (hb : b ≤ M)
    {f : Space3 → ℝ} (hf : Measurable f) (hprice : ∀ z, f z ≤ c.hbar * ‖z‖)
    (hc : ∀ d, d < m*m → Commute (K d) (exteriorCut x hf M))
    (t : ℝ) {v : x.H.E} (hv : boundedEnergy x b v) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (U.run t v) k ≠ 0 → k ∈ exterior f M n := by
  let Q := exteriorCut x hf M
  have input : Q v = v := by
    apply exteriorCut_fixed
    intro r
    filter_upwards [(boundedEnergy_iff b v).mp hv r] with k hk hout
    apply hk
    rw [freeTotal_time]
    exact (hb.trans_lt (lt_of_not_ge hout)).trans_le (Finset.sum_le_sum fun i _ => hprice (k i))
  have hgen : Commute (generator K i m) Q :=
    Commute.sum_left _ _ _ fun d hd => hc d (Nat.sqrt_lt.mp (mem_dyads.mp hd).1)
  have hgroup : Q (U.run t v) = U.run t v := by
    rw [U.orbit m t v (past_eq_of_energy_threshold x i hm le_rfl hv)]
    have h := DFunLike.congr_fun ((hgen.symm.smul_right Complex.I).smul_right t).exp_right.eq v
    exact h.trans (congrArg
      (fun u : x.H.E => (exp (t • (Complex.I • generator K i m)) : Op x.H) u) input)
  filter_upwards [exteriorCut_wave x hf M n (U.run t v)] with k hk hn
  by_contra hout
  rw [ite_eq_right hout, hgroup] at hk
  exact hn hk

variable {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    (P : Calibration c W start D first F)

theorem orbit (i : ℕ) {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (hm : b < (2:ℝ)^(m*m-m))
    (t : ℝ) {v : completedHilbert.E} (hv : boundedEnergy (base c) b v) :
    boundedEnergy (base c) ((((m*m:ℕ):ℝ)+2) * (b + (2:ℝ)^((m+1)^2)))
      ((P.colour i).run t v) := by
  let M := b + (2:ℝ)^((m+1)^2)
  have hM : (2:ℝ)^((m+1)^2) ≤ M := le_add_of_nonneg_left hb
  have hb' : b ≤ M := le_add_of_nonneg_right (by positivity)
  apply (boundedEnergy_iff _ _).mpr
  intro n
  have h := retained (P.colour i) hm hb' (hardEnergy_measurable c) (hardEnergy_le c)
    (fun d _ => (P.row d).hard M) t hv n
  have h₀ := retained (P.colour i) hm hb' (soft_measurable c (m*m)) (soft_le c _)
    (fun _ hd => tail_exterior M P hd hM) t hv n
  have h₁ (l : ℕ) := retained (P.colour i) hm hb' (layer_measurable c l)
    (fun z => (layer_le c l z).trans (soft_le c l z))
    (fun _ hd => layer_exterior M P hd hM l) t hv n
  filter_upwards [h, h₀, ae_all_iff.mpr h₁] with k hh ht hl he
  by_contra hne
  exact (not_le_of_gt he) (layers_total (hh hne) (ht hne) (fun l => hl l hne))

end QG.Scalar.Integration.RegisteredCalibration
