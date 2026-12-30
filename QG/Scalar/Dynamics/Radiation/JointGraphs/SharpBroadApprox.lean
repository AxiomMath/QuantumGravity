import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadCore

/-! Approximation and dilation bounds for broad input sequences. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

set_option autoImplicit false

/-- Cutting at the square of the large scale preserves all incident estimates
and gives one core sequence with error smaller than any fixed inverse power. -/
theorem BroadInputs.core {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    let E := (completedSectors.fock c.hbar).energy
    ∃ u : ℕ → movingEnergyCore E, BroadInputs (base c) L R D (fun n => (u n).val) ∧
      (∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - (u n).val‖ ≤ (L n)^(-p) * D n) := by
  classical
  dsimp only
  choose u hu huNorm huGraph using
    fun n => broad_core_cut c (T := (L n)^2) (v n)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · exact h.1.mono fun n ⟨hR, hRmax, hv⟩ => ⟨hR, hRmax, (huNorm n).trans hv⟩
  · intro m
    exact (h.2 m).mono fun n hn => huGraph n m hn
  · intro p hp
    obtain ⟨m, hm⟩ := exists_nat_ge (p + 1)
    filter_upwards [hL.eventually_ge_atTop 2, h.1, h.2 m] with n hn hInput hMoment
    obtain ⟨hR, hRad, hNorm⟩ := hInput
    obtain ⟨z, hz, hzNorm⟩ := hMoment
    let l := L n
    let E := (completedSectors.fock c.hbar).energy
    have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
    have hlpos := zero_lt_one.trans_le hl
    have hD := (norm_nonneg _).trans hNorm
    have hRad' : R n ≤ l := hRad.trans (by
      rw [← Real.rpow_one l]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    have hzNorm' : ‖z‖ ≤ 2 * D n * l^m := hzNorm.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hRad' m)
        (by positivity))
    have hSplit : v n - (u n).val = E.P (Ioi (l^2)) (v n) := by
      rw [hu n]
      apply sub_eq_iff_eq_add.2
      rw [add_comm]
      have hComplement := response_projection_complement (x := base c)
        (Iic (l^2)) measurableSet_Iic (v n)
      rw [compl_Iic] at hComplement
      exact hComplement.symm
    have hFactor : (l^2)^(-(m : ℝ)) * l^m = l^(-(m : ℝ)) := by
      rw [← Real.rpow_natCast l 2, ← Real.rpow_natCast l m, ← Real.rpow_mul hlpos.le,
        ← Real.rpow_add hlpos]
      congr 1
      push_cast
      ring
    rw [hSplit]
    refine (softFlight_high_tail E (Nat.cast_nonneg m) (sq_nonneg l) hz).trans ?_
    calc
      _ ≤ (l^2)^(-(m : ℝ)) * (2 * D n * l^m) :=
        mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hlpos) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg m)))
          hzNorm' (norm_nonneg _) (Real.rpow_nonneg (sq_nonneg l) _)
      _ = (2 * l^(-(m : ℝ))) * D n := by rw [← hFactor]; ring
      _ ≤ (l * l^(-(m : ℝ))) * D n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)) hD
      _ = l^(1 - (m : ℝ)) * D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD

/-- Incident moments are bounded uniformly over all dilations above the
incident radius, with any fixed positive power of the large scale. -/
theorem BroadInputs.scaled {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D (fun n => (v n).val))
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {X : ℝ} (hX : 1 ≤ X), R n ≤ X →
      ‖movingCorePower (completedSectors.fock c.hbar).energy m (broadCoreScale c hX (v n))‖ ≤
        (L n)^η * D n := by
  have hGrow := ((tendsto_rpow_atTop hη).comp hL).eventually_ge_atTop (3 * (2 : ℝ)^m)
  filter_upwards [h.1, h.2 m, hGrow] with n hInput hMoment hLarge
  obtain ⟨hR, _, hNorm⟩ := hInput
  intro X hX hRX
  have hD := (norm_nonneg _).trans hNorm
  exact (broad_core_scale c m hR hRX (v n) hNorm hMoment).trans
    (mul_le_mul_of_nonneg_right hLarge hD)

end QG.Scalar.Dynamics.Radiation
