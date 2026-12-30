import QG.Scalar.Dynamics.Einstein.Transport.OrbitFrequencyBand
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMissed
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin

/-! Simultaneous one-leg, energy and squared-frequency support for unit-strength orbit entries. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (energy Windows)
open Scattering.RadialRegistration (base)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
open private softGuard_energy_square softGuard_square_leg from
  QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private orbit_lab_cuts from QG.Scalar.Dynamics.Einstein.Transport.OrbitMissed

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Imposing the strict square band on the simultaneous broad cuts preserves
all three cuts and the incident norm bound. -/
theorem orbit_leg_square {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L (fun _ => 1) x) (W : Windows) (hL : Tendsto L atTop atTop)
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    {H : ℝ} (hH : 0 < H) (hSmall : ∀ᶠ n in atTop,
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤ H * (W.stage (L n^5) : ℝ)^(-α)) :
    ∃ K > (0 : ℝ), ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E},
      BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
          RareReturnLegCap (base c) ((L n)^(-(57/100) : ℝ)) z ∧
          boundedEnergy (base c) ((L n)^(201/200 : ℝ)) z ∧
          BroadHighCap (base c) ((L n)^(1/100 : ℝ) / L n) ((L n)^(1/100 : ℝ) * R n / L n) z ∧
          ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
            energy c k ≤ L n^(101/100 : ℝ) ∧
              (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
  obtain ⟨K, hK, hBand⟩ := orbit_frequency_band hx W hL hα hα' hH hSmall
  obtain ⟨_, hy, _⟩ := orbit_entry_labels W hL hx
  refine ⟨K, hK, ?_⟩
  intro R D v hv p hp
  have hp' := add_pos hp one_pos
  have hExponent : (0 : ℝ) < 1/100 := by norm_num
  filter_upwards [hL.eventually_ge_atTop 3, hL.eventually (broad_energy_join c),
    hBand hv (p+1) hp', orbit_lab_cuts completedSectors rfl hL hy hv hExponent hExponent hp']
    with n hLarge hJoin hSquare hCuts
  intro u
  obtain ⟨w, hw, hSquareSupport⟩ := hSquare
  obtain ⟨e₀, he, hNorm, hLeg, hEnergy, hHigh⟩ := hCuts
  let e : completedHilbert.E := e₀
  let d : ℝ := L n^(-(p+1))*D n
  let B : ℝ := L n^(201/200 : ℝ)
  let J : ℝ := K * (W.stage (L n^5) : ℝ)^(-α) / c.length^2
  let Q : Op completedHilbert := (responseSquareObservable.spectral completedSectors).P (Iio J)
  have hLength : 0 < c.length^2 := sq_pos_of_pos
    (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  have hFreq (m : ℕ) (k : Shell m) :
      responseSquareObservable.value m k ∈ Iio J ↔
        (∑ i, frequency c (k i)^2) < K * (W.stage (L n^5) : ℝ)^(-α) := by
    have hEq : (∑ i, frequency c (k i)^2) = c.length^2 * responseSquareObservable.value m k := by
      simp only [frequency, mul_pow, responseSquareObservable, Finset.mul_sum]
    rw [mem_Iio, hEq, mul_comm (c.length^2)]
    exact lt_div_iff₀ hLength
  have hWave (a : completedHilbert.E) (m : ℕ) : ∀ᵐ k ∂volume,
      completedSectors.wave m (Q a) k = if responseSquareObservable.value m k ∈ Iio J
        then completedSectors.wave m a k else 0 :=
    responseSquareObservable.spectral_event completedSectors (Iio J) measurableSet_Iio m a
  have hFix : Q w = w := by
    apply completedSectors.ext
    intro m
    filter_upwards [hWave w m, hSquareSupport m] with k hk hs
    by_cases hKeep : responseSquareObservable.value m k ∈ Iio J
    · exact hk.trans (ite_eq_left hKeep)
    · have hZero : completedSectors.wave m w k = 0 := by
        by_contra hNonzero
        exact hKeep ((hFreq m k).mpr (hs hNonzero))
      exact (hk.trans (ite_eq_right hKeep)).trans hZero.symm
  have hContract (a : completedHilbert.E) : ‖Q a‖ ≤ ‖a‖ :=
    response_projection_contract (x := base c) (responseSquareObservable.spectral completedSectors)
      measurableSet_Iio a
  have hDistance : ‖w - e‖ ≤ d+d :=
    (norm_sub_le_norm_sub_add_norm_sub w u e).trans
      (add_le_add ((norm_sub_rev w u).trans_le hw) he)
  have hProjected : ‖w - Q e‖ ≤ d+d := by
    rw [← hFix, ← map_sub]
    exact (hContract (w-e)).trans hDistance
  have hNear : ‖u - Q e‖ ≤ 3*d := calc
    _ ≤ ‖u-w‖ + ‖w-Q e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ d+(d+d) := add_le_add hw hProjected
    _ = _ := by ring
  have hEnergy' : boundedEnergy (base c) B (Q e) := by
    have hComm := softGuard_energy_square (x := base c) completedSectors rfl
      (measurableSet_Iic (a := B)) J e
    change (base c).F.energy.P (Iic B) (Q e) = Q ((base c).F.energy.P (Iic B) e) at hComm
    exact hComm.trans (congrArg (fun a => Q a) hEnergy)
  have hLeg' := softGuard_square_leg (x := base c) completedSectors rfl J hLeg
  have hHigh' : BroadHighCap (base c) ((L n)^(1/100 : ℝ) / L n)
      ((L n)^(1/100 : ℝ) * R n / L n) (Q e) := by
    intro m
    filter_upwards [hWave e m, hHigh m] with k hk hs σ hNonzero
    by_cases hKeep : responseSquareObservable.value m k ∈ Iio J
    · exact hs σ (fun hZero => hNonzero ((congrFun (hk.trans (ite_eq_left hKeep)) σ).trans hZero))
    · exact (hNonzero (congrFun (hk.trans (ite_eq_right hKeep)) σ)).elim
  have hZero : ‖Q e - Q e‖ ≤ (0 : ℝ) := by simp
  obtain ⟨a, ha, hEnergySupport⟩ := hJoin hZero hZero hEnergy'
  have hEq : Q e = a := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [mul_zero] using ha) (norm_nonneg _)))
  rw [← hEq] at hEnergySupport
  have hL₀ : 0 < L n := lt_of_lt_of_le (by norm_num) hLarge
  have hError := hNear.trans (broad_tail_absorb hL₀ hLarge ((norm_nonneg _).trans hNorm))
  refine ⟨Q e, hError, (hContract e).trans hNorm, hLeg', hEnergy', hHigh', fun m => ?_⟩
  filter_upwards [hWave e m, hEnergySupport m] with k hk hEnergyWave hNonzero
  refine ⟨(hEnergyWave hNonzero).1, (hFreq m k).mp ?_⟩
  by_contra hOutside
  exact hNonzero (hk.trans (ite_eq_right hOutside))

end QG.Scalar.Dynamics.Einstein
