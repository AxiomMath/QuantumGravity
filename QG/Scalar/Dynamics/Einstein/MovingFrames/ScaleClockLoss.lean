import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockGraph
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockNorm
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockFrame
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleError

/-! On a reached input the radial insertion costs R³/L³.
The physical duration is L times the signed duration. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Canonical Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

theorem ScaleColumn.unit_bound {u : ℕ → H.E} (hu : ScaleColumn E s 1 u)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ‖u n‖ ≤ s.L n ^ η ∧ E.graphBound k (u n) (s.L n ^ η * s.R n ^ k) := by
  obtain ⟨C,_,h⟩ := hu.2 k (η/2) (half_pos hη)
  filter_upwards [hu.norm hη, h, s.range,
    ((tendsto_rpow_atTop (half_pos hη)).comp s.large).eventually_ge_atTop C]
    with n hn hk hr hc
  have hR := zero_le_one.trans hr.1
  have hL := (zero_lt_one.trans_le hr.1).trans_le hr.2
  change C ≤ (s.L n)^(η/2) at hc
  refine ⟨by simpa using hn,bound_enlarge (hk k le_rfl) ?_⟩
  rw [mul_comm (s.L n ^ η),Pi.one_apply,mul_one]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
  exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL.le _)).trans_eq
    (by rw [← Real.rpow_add hL,add_halves])

theorem ScaleColumn.free (x : Realized c) (T : ℝ)
    {p : ℕ → ℝ} {v : ℕ → x.H.E} (hv : ScaleColumn x.F.energy s p v) :
    ScaleColumn x.F.energy s p (fun n => responseFree x T (v n)) := by
  refine ⟨hv.1,fun m ε hε => ?_⟩
  obtain ⟨C,hC,h⟩ := hv.2 m ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn j hj
  obtain ⟨z,hz,hz'⟩ := hn j hj
  obtain ⟨hg,hN⟩ := response_free_energyGraph (x := x) j T hz
  exact ⟨_,hg,hN.trans_le hz'⟩

def ResponseSoftPoint (c : Constants) (stage : ℝ → ℕ) (ε : ℝ) (M : ℕ → ℝ)
    (s : ResponseScale) (p : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop, SmoothEnergy (p n) ∧ (∀ m, xNorm m (p n) ≤ M m) ∧ Amplitude (toAmp c (p n)) ∧
    xNorm 1 (p n) ^ 2 * (1 + (stage ((s.L n)^5) : ℝ)) ≤ ε

theorem response_reached_clock_loss (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (s : ResponseScale) (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ (p : ℕ → Amp), ResponseSoftPoint c R₀.d.windows.stage ε M s p →
      ∀ (T : ℝ) (u : ℕ → x.H.E), ScaleColumn x.F.energy s 1 u →
      ∀ ξ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
        ‖responseParticleStep f S (s.L n) T (p n) (u n) - responseFree x T (u n)‖ ≤
          C * (s.L n)^ξ * s.clock n := by
  obtain ⟨ε,hε,h⟩ :=
    response_reached_clock_norm R₀ S hF hControl hLower hUpper hOrder
  refine ⟨ε,hε,fun s M hM p hp T u hu ξ hξ => ?_⟩
  obtain ⟨k,_,hBound⟩ := h M hM (half_pos hξ)
  refine ⟨|T|/c.hbar,div_nonneg (abs_nonneg _) c.quantum.le,?_⟩
  filter_upwards [hp, s.band, s.large.eventually_ge_atTop 1, s.large.eventually hBound,
    hu.unit_bound k (half_pos hξ)] with n hy hr hL hB hu
  have hR := hr.2.trans (Real.rpow_le_rpow_of_exponent_le hL
    (show (2/3 : ℝ) ≤ 9/10 by norm_num))
  have hL₀ := zero_lt_one.trans_le hL
  rw [responseParticleStep_eq_softMovingClock]
  apply (hB hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hr.1 hR hu.1 hu.2 T).trans_eq
  have hPower : s.L n ^ (-2+ξ/2) * s.L n ^ (ξ/2) = s.L n ^ ξ / (s.L n)^2 := by
    rw [← Real.rpow_add hL₀,show -2+ξ/2+ξ/2 = ξ + -2 by ring,Real.rpow_add hL₀,
      Real.rpow_neg hL₀.le,Real.rpow_two,div_eq_mul_inv]
  unfold ResponseScale.clock
  calc
    _ = |T| / c.hbar * (s.L n ^ (-2+ξ/2) * s.L n ^ (ξ/2)) * (s.R n)^3 := by ring
    _ = _ := by rw [hPower]; ring

end QG.Scalar.Fields
