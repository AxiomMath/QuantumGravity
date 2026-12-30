import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport
import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.Delay.DelayFockTransfer
import QG.Scalar.Scattering.Clustering.FastShiftSpin

/-! The gated adjoint vanishes on hard output waves at every occupation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical Canonical.HardShift
open private gatedShiftBlock hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private spectator_of_wave_support from QG.Scalar.Scattering.Radial.CollisionSupportTransfer
open private rareReturn_cut_spectator from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport

/-- The hard shift can only emit a soft leg. A capped output with every
leg above that radius is annihilated by the gated adjoint at every free date. -/
theorem datedShift_adjoint_miss {c : Constants} {x : Realized c} {B E : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2) (hE : 0 < E) {v : x.H.E}
    (he : boundedEnergy x E v)
    (hv : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      ∀ j, E * (E / c.mass)^4 < ‖c.hbar • k j‖) (t : ℝ) :
    (hardShiftGatedRaising hB hb).adjoint (x.F.free t v) = 0 := by
  let V := x.F.free t v
  have hFreeEnergy : x.F.energy.P (Iic E) V = V := by
    dsimp only [V]
    rw [delayFreeCommutation_of_energyProjection x measurableSet_Iic, show x.F.energy.P (Iic E) v = v from he]
  let hard (n : ℕ) : Set (Shell n) := {k | ∀ j, E * (E / c.mass)^4 < ‖c.hbar • k j‖}
  have hSupport (N : ℕ) : CollisionWaveSupported x hard (LowerClock.cut x B N V) := by
    intro n
    filter_upwards [LowerClock.cut_wave x B N n V,
      fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v, hv n] with k hCut hFree hHard hne
    apply hHard
    intro hZero
    apply hne
    change x.F.wave n V k = _ at hFree
    rw [hCut, hFree, hZero, smul_zero]
    split_ifs <;> rfl
  have hNonneg {n : ℕ} (k : Shell n) : 0 ≤ (total k).1 := by
    rw [total, Prod.fst_sum]
    exact Finset.sum_nonneg fun i _ => norm_nonneg (k i)
  apply ext_inner_right ℂ
  intro u
  change ⟪(hardShiftGatedRaising hB hb).adjoint V, u⟫_ℂ = ⟪(0 : x.H.E), u⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hardShiftGatedRaising_series]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro n
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hb
  unfold gatedShiftBlock RadialForms.lifted
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro a _
  have hEnergy := rareReturn_cut_spectator (B := B) (S := Iic E) (n+3) measurableSet_Iic 3 n V a
  rw [hFreeEnergy] at hEnergy
  apply integral_eq_zero_of_ae
  filter_upwards [spectator_of_wave_support (hSupport (n+3)) 3 n a, hEnergy]
    with k hk hEk
  have hPull := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) c.quantum.ne'
  have hSpectator : 0 ≤ (freeTotal c.hbar k).1 := by
    rw [freeTotal_eq_total]
    exact hNonneg _
  unfold LowerClock.shiftPair sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [hPull.ae hk, hPull.ae hEk] with q hq hEq
  apply Finset.sum_eq_zero
  intro s _
  change conj (cartesian c (spectator (r := 3) x (P V) k a) q s) *
    cartesian c (raise d (spectator (r := 2) x (P u) k a)) q s = 0
  by_cases hz : cartesian c (spectator (r := 3) x (P V) k a) q s = 0
  · simp only [hz, map_zero, zero_mul]
  · have hSlice : spectator (r := 3) x (P V) k a (c.hbar • q) ≠ 0 := by
      intro hZero
      exact hz (by simp only [cartesian, hZero, Pi.zero_apply, zero_div])
    have hCap : (total (c.hbar • q)).1 + (freeTotal c.hbar k).1 ≤ E := by
      by_contra hOutside
      exact hSlice (hEq.trans (ite_eq_right hOutside))
    let e := (total (c.hbar • q)).1
    have heE : e ≤ E := le_trans (le_add_of_nonneg_right hSpectator) hCap
    have he0 : 0 ≤ e := hNonneg _
    have hScale : e * (e / c.mass)^4 ≤ E * (E / c.mass)^4 := by
      have hDiv : 0 ≤ e / c.mass := div_nonneg he0 (planck_pos c).le
      exact mul_le_mul heE (pow_le_pow_left₀ hDiv
        (div_le_div_of_nonneg_right heE (planck_pos c).le) 4) (pow_nonneg hDiv _) hE.le
    have hRaised : raise d (spectator (r := 2) x (P u) k a) (c.hbar • q) s = 0 := by
      by_contra hne
      obtain ⟨i, _, hi⟩ := fastShift_raise_soft d _ _ _ hne
      have hHard : E * (E / c.mass)^4 < ‖(c.hbar • q) i‖ := by
        have hAt := hq hSlice
        change ∀ j, E * (E / c.mass)^4 < ‖c.hbar • (Fin.append (c.hbar⁻¹ • (c.hbar • q)) k) j‖ at hAt
        simpa only [inv_smul_smul₀ c.quantum.ne', Pi.smul_apply, Fin.append_left] using
          hAt (Fin.castAdd n i)
      exact (not_lt_of_ge (hi.trans hScale)) hHard
    have hCartesian : cartesian c (raise d (spectator (r := 2) x (P u) k a)) q s = 0 := by
      simp only [cartesian, hRaised, zero_div]
    simp only [hCartesian, mul_zero]

end QG.Scalar.Scattering
