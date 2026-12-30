import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

/-! The physical quartic Wick integrand on the fixed rest measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem spectatorActiveShell_shellAt (a n : ℕ) (p : Shell (2+(a+n))) (m : ℝ) (Q : Four) :
    spectatorActiveShell a n (shellAt p m Q) = shellAt (spectatorActiveShell a n p) m Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spectatorActiveShell a n (shellAt (Fin.init p) m Q) =
      shellAt (spectatorActiveShell a n (Fin.init p)) m Q
    exact ih (Fin.init p)

/-- Extend the common-space Wick integrand to ambient four-totals for testing
continuity. On positive future-timelike totals it has the physical
normalization and spin transports. -/
def fixedTotalRestQuarticAt (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (i j : Spins 2) (z : SpectatorShells 0 0 n) (P : Four) : ℂ :=
  ∑ k : Spins n,
    conj (fixedTotalRestWaveAt v (0+n) z.2 (appendSpins 0 n j k) P) *
      trialPrescribedBlock A c β 2 2
        (shellAt (spectatorActiveShell 0 n z.1) (invariantMass P) P)
        (shellAt (spectatorActiveShell 0 n z.2) (invariantMass P) P) i j *
      fixedTotalRestWaveAt u (0+n) z.1 (appendSpins 0 n i k) P

theorem fixedTotalRestQuarticAt_eq (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (i j : Spins 2) (z : SpectatorShells 0 0 n) {P : Four} (hP : P ∈ futureCone) :
    fixedTotalRestQuarticAt A c β n u v i j z P =
      fixedTotalRestEntry (trialPrescribedBlock A c β) P hP 0 0 n u v i j z := by
  simp only [fixedTotalRestQuarticAt, fixedTotalRestEntry, fixedTotalRestWaveAt_eq _ _ _ _ hP,
    fixedTotalShellEquiv_apply, spectatorActiveShell_shellAt]

/-- For any fixed incoming and outgoing occupation vectors, each physical
quartic Wick integrand is pointwise continuous almost everywhere in the
unit-rest conserving measure, for arbitrary shared spectator count. -/
theorem ae_continuousAt_fixedTotalRestQuarticAt (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Set.Ioi 0)) (n : ℕ)
    (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n (1,0), ∀ P ∈ futureCone, ∀ i j : Spins 2,
      ContinuousAt (fixedTotalRestQuarticAt A c β n u v i j z) P := by
  filter_upwards [ae_continuousAt_trialPair_spectator A c β hβ n,
    (fixedTotalSpectatorMeasure_fst_quasi 0 0 n (1,0)).ae
      (ae_continuousAt_fixedTotalRestWaveAt u (0+n)),
    (fixedTotalSpectatorMeasure_snd_quasi 0 0 n (1,0)).ae
      (ae_continuousAt_fixedTotalRestWaveAt v (0+n))] with z hk hu hv
  intro P hP i j
  unfold fixedTotalRestQuarticAt
  exact tendsto_finsetSum _ fun l _ => ((Complex.continuous_conj.continuousAt.comp
    (hv (appendSpins 0 n j l) P hP)).mul (hk P hP i j)).mul (hu (appendSpins 0 n i l) P hP)


end QG.Scalar.Scattering
