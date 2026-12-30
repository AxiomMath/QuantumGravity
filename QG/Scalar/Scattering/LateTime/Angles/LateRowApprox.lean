import QG.Scalar.Scattering.LateTime.Waves.LateCartesianReturn
import QG.Scalar.Scattering.LateTime.Waves.LateWaveSum
import QG.Scalar.Scattering.Shifts.FieldChart
import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! Lift a scalar Cartesian approximation to the physical packet.
The return through the raw column and the occupation projection is
contractive in L². The screen uses one inverse power of the leg floor. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private FieldChart.lintegral_norm_sq_toLp from QG.Scalar.Scattering.Shifts.FieldChart

variable {c : Constants} {x : Realized c} {l n L N : ℕ} {E B ε D : ℝ}

def LateRowApprox (c : Constants) (E ε D : ℝ) (f : Shell n × Shell (2+l) → ℂ) : Prop :=
  ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ g : Shell n × Shell (2+l) → ℂ, ContDiff ℝ 1 g ∧
    (∀ y, g y ≠ 0 → let q : Shell (2+l+n) := Fin.append y.2 y.1
      ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧ ∀ i, δ ≤ ‖q i‖) ∧
    (∀ y, ‖g y‖ ≤ D*δ ∧ ‖fderiv ℝ g y‖ ≤ D*δ) ∧
    (∫⁻ y, ENNReal.ofReal (‖f y - g y‖ ^ 2) ∂(volume : Measure (Shell n)).prod volume) ≤
      ENNReal.ofReal (ε^2)

private theorem late_row_compact {g : Shell n × Shell (2+l) → ℂ}
    (hg : ∀ y, g y ≠ 0 → ‖(Fin.append y.2 y.1 : Shell (2+l+n))‖ ≤ 1) : HasCompactSupport g := by
  have hc := isCompact_closedBall (0 : Shell n × Shell (2+l)) 1
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro y hy
  have h := hg y hy
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    simpa only [Fin.append_right] using (norm_le_pi_norm (Fin.append y.2 y.1)
      (Fin.natAdd (2+l) j)).trans h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  simpa only [Fin.append_left] using (norm_le_pi_norm (Fin.append y.2 y.1)
    (Fin.castAdd n j)).trans h

private theorem late_row_error {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {z : Lp ℂ 2 ν} {f g : Y → ℂ} (hz : ⇑z =ᵐ[ν] f)
    (hg : MemLp g 2 ν) (he : 0 ≤ ε)
    (h : (∫⁻ y, ENNReal.ofReal (‖f y - g y‖ ^ 2) ∂ν) ≤ ENNReal.ofReal (ε^2)) :
    ‖z - hg.toLp g‖ ≤ ε := by
  apply (sq_le_sq₀ (norm_nonneg _) he).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp
  have hu := FieldChart.lintegral_norm_sq_toLp (Lp.memLp (z - hg.toLp g))
  rw [Lp.toLp_coeFn] at hu
  rw [← hu]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
  filter_upwards [Lp.coeFn_sub z (hg.toLp g),hz,hg.coeFn_toLp] with y hsub hz' hg'
  simp only [hsub,Pi.sub_apply,hz',hg']

theorem late_row_return (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff) (a : Spins n) (j : Spins (2+l))
      {E ε D B : ℝ} {N L : ℕ}, 0 ≤ ε → 0 ≤ D → E < B →
      B ≤ c.mass * Real.exp (-((L : ℝ)^2)) → 2+l+n ≤ N → 2+l+n ≤ L →
      ∀ (f : Shell n × Shell (2+l) → ℂ) (z : LowerClockCartesianL2 l n),
        ⇑z =ᵐ[(volume : Measure (Shell n)).prod volume] f →
        LateRowApprox c E ε D f → LateWaveApprox x L E ε (C*D)
          ((LowerClock.cut x B N).adjoint ((lowerClock_rawColumn ϑ l n a j).adjoint z)) := by
  obtain ⟨C,hC,h⟩ := late_screen_return c l n
  refine ⟨C,hC,?_⟩
  intro x ϑ a j E ε D B N L he hd hE hB hN hL f z hz hf
  obtain ⟨δ,hδ,g,hg,hs,hg',herr⟩ := hf
  have hmem : MemLp g 2 ((volume : Measure (Shell n)).prod volume) :=
    hg.continuous.memLp_of_hasCompactSupport (late_row_compact fun y hy => (hs y hy).1)
  let A := lowerClock_rawColumn (x := x) ϑ l n a j
  have hA : ‖A.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul] using lateRawColumn_le ϑ l n a j v
  have hw := h (x := x) ϑ a j hδ (mul_nonneg hd hδ.1.le) hE hB hN hL g
    (hmem.toLp g) hmem.coeFn_toLp hg hs hg'
  rw [← mul_assoc,mul_div_cancel_right₀ _ hδ.1.ne'] at hw
  refine ⟨_,?_,hw⟩
  rw [← map_sub,← map_sub,lowerClock_cut_adjoint]
  refine (lowerClock_cut_contract _ _ _).trans ((A.adjoint.le_opNorm _).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (late_row_error hz hmem he herr)

end QG.Scalar.Scattering
