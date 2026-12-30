import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows

/-! Contractivity, support and commutation for the laboratory wave cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem broad_wave_commute_multiplier {Q : ∀ m, Shell m → Prop}
    {P M : Op completedHilbert} (hP : BroadWaveMask Q P)
    (f : ∀ m, Shell m → ℂ)
    (hM : ∀ m v, ∀ᵐ k ∂volume,
      completedSectors.wave m (M v) k = f m k • completedSectors.wave m v k) :
    Commute P M := by
  apply ContinuousLinearMap.ext
  intro v
  change P (M v) = M (P v)
  apply completedSectors.ext
  intro m
  filter_upwards [hP.2 (M v) m, hP.2 v m, hM m v, hM m (P v)] with k hp hq hm hn
  by_cases h : Q m k
  · rw [hp.1 h, hn, hq.1 h, hm]
  · rw [hp.2 h, hn, hq.2 h, smul_zero]

/-- The wave cut is a contraction that preserves the finite-count
filtration, commutes with energy cuts, and fixes its supported columns. -/
theorem broad_wave_ops (c : Constants) {Q : ∀ m, Shell m → Prop}
    {P : Op completedHilbert} (hP : BroadWaveMask Q P) :
    ‖P‖ ≤ 1 ∧
      (∀ n v, finiteCount (base c) n v → finiteCount (base c) n (P v)) ∧
      (∀ I : Set ℝ, MeasurableSet I → Commute P ((base c).F.energy.P I)) ∧
      (∀ v, (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 → Q m k) → P v = v) ∧
      (∀ v m, ∀ᵐ k ∂volume, completedSectors.wave m (P v) k ≠ 0 → Q m k) := by
  refine ⟨P.opNorm_le_bound zero_le_one (fun v => by simpa only [one_mul] using hP.1 v),
    ?_, ?_, ?_, ?_⟩
  · intro n v hv
    apply (finiteCount_iff (x := base c) n _).mpr
    intro m hm
    filter_upwards [hP.2 v m, (finiteCount_iff (x := base c) n v).mp hv m hm] with k hk hz
    change completedSectors.wave m (P v) k = (0 : Spins m → ℂ)
    change completedSectors.wave m v k = (0 : Spins m → ℂ) at hz
    by_cases h : Q m k
    · exact (hk.1 h).trans hz
    · exact hk.2 h
  · intro I hI
    refine broad_wave_commute_multiplier hP
      (fun _ k => if (freeTotal c.hbar k).1 ∈ I then 1 else 0) ?_
    intro m v
    filter_upwards [(broad_wave_energy c hI).2 v m] with k hk
    by_cases h : (freeTotal c.hbar k).1 ∈ I
    · rw [ite_eq_left h, one_smul]
      exact hk.1 h
    · rw [ite_eq_right h, zero_smul]
      exact hk.2 h
  · intro v hv
    apply completedSectors.ext
    intro m
    filter_upwards [hP.2 v m, hv m] with k hk hs
    by_cases h : Q m k
    · exact hk.1 h
    · have hZero : completedSectors.wave m v k = 0 := by
        by_contra hne
        exact h (hs hne)
      exact (hk.2 h).trans hZero.symm
  · intro v m
    filter_upwards [hP.2 v m] with k hk hn
    by_contra h
    exact hn (hk.2 h)

/-- The original masked and unmasked raw rows use multipliers that
commute with the laboratory wave cut. -/
theorem broad_wave_mask_commute {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ}
    {W : Windows} {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {Q : ∀ m, Shell m → Prop}
    {P : Op completedHilbert} (hP : BroadWaveMask Q P) (t : Bool) (j i : ℕ) :
    Commute P (if t then Y.mask j i else 1) := by
  cases t
  · exact Commute.one_right P
  · exact broad_wave_commute_multiplier hP _ (Y.profiles j i)

end QG.Scalar.Dynamics.Radiation
