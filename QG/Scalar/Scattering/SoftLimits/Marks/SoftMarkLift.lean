import QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-! The free-conjugated gated raising entry for a single incident occupation. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical Canonical.HardShift

open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private lowerClock_free_finiteCount lowerClock_free_boundedEnergy
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private liftSectors spectator_smul from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private lowerClock_shiftPair_free from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
open private hardShift_time_marked_memLp from QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound
open private hardShiftFreeMultiply_congr from QG.Scalar.Scattering.Shifts.HardShiftPairLimits
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem softMarkLift_cut_wave {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N)
    {E : ℝ} (hE : E < B) (hc : E ≤ c.mass * Real.exp (-((N : ℝ)^2)))
    {w : x.H.E} (hw : boundedEnergy x E w) :
    x.F.wave m (LowerClock.cut x B N w) =ᵐ[volume] x.F.wave m w := by
  have hmpos : 0 < m := by omega
  have hcap : E ≤ c.mass * Real.exp (-((m : ℝ)^2)) :=
    hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hmN) 2)))
      (Real.sqrt_nonneg _))
  filter_upwards [LowerClock.cut_wave x B N m w, (boundedEnergy_iff E w).mp hw m,
    ae_shell_leg_ne_zero m] with p hcut hwave hleg
  rw [hcut]
  by_cases hp : (freeTotal c.hbar p).1 ≤ E
  · have hpos : 0 < (freeTotal c.hbar p).1 := by
      let _ : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
      rw [freeTotal_eq_total, total, Prod.fst_sum]
      exact Finset.sum_pos (fun j _ => norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' (hleg j)))
        Finset.univ_nonempty
    have hmem : (freeTotal c.hbar p).1 ∈ LowerClock.energySlice c B m := by
      rw [LowerClock.energySlice_eq B m hmpos]
      exact ⟨⟨hpos, hp.trans_lt hE⟩, hp.trans hcap⟩
    exact ite_eq_left ⟨Finset.mem_Icc.mpr ⟨hm, hmN⟩, hmem⟩
  · rw [hwave (lt_of_not_ge hp), ite_self]

private theorem softMarkLift_zero (d : Data c B) (n : ℕ) {w : x.H.E}
    (hw : x.F.wave (2+n) w =ᵐ[volume] 0) (v : x.H.E) :
    RadialForms.lifted x (LowerClock.shiftPair d) n w v = 0 := by
  have hzero : x.F.wave (2+n) (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, liftSectors] using (liftSectors x).wave_smul (2+n) (0 : ℂ) (0 : x.H.E)
  rw [lowerClock_shiftLift_congr d n (hw.trans hzero.symm) EventuallyEq.rfl]
  have hterm (i : Spins n) :
      (∫ k : Shell n, LowerClock.shiftPair d (spectator x (0 : x.H.E) k i)
        (spectator x v k i)) = 0 := by
    rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [spectator_smul (r := 2) (0 : ℂ) (0 : x.H.E) i] with k hk
    have he : spectator (r := 2) x (0 : x.H.E) k i =ᵐ[volume]
        (0 : ℂ) • spectator (r := 2) x (0 : x.H.E) k i := by
      simpa only [zero_smul] using hk
    rw [lowerClock_shiftPair_congr d he EventuallyEq.rfl, lowerClock_shiftPair_smul_left,
      zero_mul]
  simp only [RadialForms.lifted, hterm, Finset.sum_const_zero, mul_zero]

/-- At low energy and a single incident occupation, free conjugation leaves
exactly the marked active pair entry with fixed Cartesian spectators. -/
theorem softMark_lift (hB : 0 < B) (hb : B ≤ c.mass/2)
    {N n : ℕ} (hn : 3+n ≤ N) {E : ℝ} (hE : E < B)
    (hc : E ≤ c.mass * Real.exp (-((N : ℝ)^2)))
    {u v : x.H.E} (hu : boundedEnergy x E u) (hv : boundedEnergy x E v)
    (hvN : finiteCount x N v)
    (hz : ∀ k ∈ Finset.range (N-2), k ≠ n → x.F.wave (2+k) u =ᵐ[volume] 0)
    (t : ℝ) :
    ⟪v, delayFreeConjugate x (hardShiftGatedRaising hB hb) t u⟫_ℂ =
      (RadialForms.coefficient 2 3 n : ℂ) *
        (∑ i : Spins n, ∫ k : Shell n, (Real.sqrt 3 : ℂ) *
          sectorInner (cartesian c (spectator x v k i))
            (cartesian c
              (hardShiftFreeMarked c B c.mass t (spectator x u k i)))) := by
  let d := hardShiftData c hB hb
  have hcutU (k : ℕ) (hk : k ∈ Finset.range (N-2)) :
      x.F.wave (2+k) (LowerClock.cut x B N (x.F.free t u)) =ᵐ[volume]
        x.F.wave (2+k) (x.F.free t u) :=
    softMarkLift_cut_wave (by omega) (by have := Finset.mem_range.mp hk; omega)
      hE hc (lowerClock_free_boundedEnergy t hu)
  rw [delayFreeConjugate_apply, ← delay_free_adjoint t, ContinuousLinearMap.adjoint_inner_right,
    hardShiftGatedRaising_entry hB hb _ _ (lowerClock_free_finiteCount t hvN)]
  change (∑ k ∈ Finset.range (N-2), RadialForms.lifted x (LowerClock.shiftPair d) k
    (LowerClock.cut x B N (x.F.free t u)) (LowerClock.cut x B N (x.F.free t v))) = _
  have hmem : n ∈ Finset.range (N-2) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem n hmem]
  · rw [lowerClock_shiftLift_congr d n (hcutU n hmem)
      (softMarkLift_cut_wave (by omega) hn hE hc (lowerClock_free_boundedEnergy t hv))]
    unfold RadialForms.lifted
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨S, hS, hScreen, hEq⟩ := exists_hardShiftSpectator_representative n u i
    have hG (j : Spins 3) :=
      (hardShiftFreeMarked_spectator_sq_le hB hb (planck_pos c) le_rfl
        n u i S hS hScreen hEq j t).1
    have hM := ae_all_iff.mpr fun j : Spins 3 =>
      hardShift_time_marked_memLp hB hb t S j hS (hG j)
    apply integral_congr_ae
    filter_upwards [lowerClock_shiftPair_free hB hb n u v i t S hEq hM, hEq] with k hpair hUk
    rw [hpair]
    have hm := marked_congr d (hardShiftFreeMultiply_congr (c := c) hUk t)
    have hmarked : hardShiftFreeMarked c B c.mass t (spectator x u k i) =ᵐ[volume]
        hardShiftFreeMarked c B c.mass t (S k) := by
      simp only [hardShiftFreeMarked_eq_conjugate c hB hb]
      filter_upwards [hm] with p hp
      exact congrArg (fun f : Spins 3 → ℂ => fun j =>
        forward c.hbar (-t) (total p).1 * f j) hp
    rw [Boson.sectorInner_congr EventuallyEq.rfl (hardShift_cartesian_congr c hmarked)]
  · intro k hk hkn
    apply softMarkLift_zero d k
    refine (hcutU k hk).trans ?_
    filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+k) u,
      hz k hk hkn] with p hfree hzero
    change x.F.wave (2+k) (x.F.free t u) p = _ at hfree
    change x.F.wave (2+k) u p = 0 at hzero
    simp only [hfree, hzero, smul_zero, Pi.zero_apply]

end QG.Scalar.Scattering
