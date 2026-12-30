import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCorrectionLogJet

/-! The profile derivative on the original quartic spectator measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private spectatorActiveShell_energy_le from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeCut
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-- The profile-dependent part of the exact transported quartic coefficient. -/
def fixedTotalQuarticCorrectionCoeff (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n)))
    (P : Four) (z : SpectatorShells 0 0 n) : ℂ :=
  fixedTotalQuarticCoeff A c β n i j k l r P z -
    fixedTotalQuarticCoeff A c (fun _ => 0) n i j k l r P z

theorem fixedTotalQuarticCorrectionCoeff_rest (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n)))
    {m : ℝ} (hm : 0 < m) (z : SpectatorShells 0 0 n) :
    fixedTotalQuarticCorrectionCoeff A c β n i j k l r (m,0) z =
      (conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins 0 n j k)) *
        fixedTotalSpinCoeff (1,0) z.1 l (appendSpins 0 n i k)) *
      trialPairCorrection A c β (m • spectatorActiveShell 0 n z.1)
        (m • spectatorActiveShell 0 n z.2) i j := by
  have hzero (p q : Shell 2) :
      trialPairCorrection A c (fun _ => 0) p q i j = 0 := by
    unfold trialPairCorrection
    split <;> simp
  simp only [fixedTotalQuarticCorrectionCoeff, fixedTotalQuarticCoeff,
    shellAt_rest_dilation _ hm, fixedTotalSpinCoeff_rest _ _ _ hm,
    show ∀ γ, trialPrescribedBlock A c γ 2 2 = pairKernel A c false +
      trialPairCorrection A c γ from fun _ => rfl,
    Pi.add_apply, hzero, add_zero]
  ring

/-- All active pairs on the unit-rest spectator measure have a positive
invariant mass fraction at most one. Thus the exact order-k correction
uses the differentiated profile only below the full collision scale. -/
theorem ae_iteratedDeriv_fixedTotalQuarticCorrectionCoeff_logCollision
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ) (i j : Spins 2)
    (k : Spins n) (l r : Spins (2+(0+n))) (order : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ order (fun y => β (Real.exp y)) (Iio X)) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n (1,0), ∀ x < X,
      let P : Four := (Real.exp (logMassOfLogCollision c x), 0)
      iteratedDeriv order (fun y => fixedTotalQuarticCorrectionCoeff A c β n i j k l r
        (Real.exp (logMassOfLogCollision c y),0) z) x =
      fixedTotalQuarticCorrectionCoeff A c (trialCorrectionLogProfile β order) n i j k l r P z := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_total 0 0 n (1,0)] with z hp he hz
  intro x hx P
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 0 n z.2
  have hpE : (total p).1 ≤ 1 :=
    (spectatorActiveShell_energy_le 0 n z.1).trans_eq (congrArg Prod.fst hz.1)
  have hm : 0 < invariantMass (total p) := invariantMass_pos_of_future _ hp
  have hm₁ : invariantMass (total p) ≤ 1 := (invariantMass_le_lab_energy hp).trans hpE
  have hlog : Real.log (invariantMass (total p)^2) ≤ 0 :=
    Real.log_nonpos (sq_nonneg _) (by simpa using pow_le_pow_left₀ hm.le hm₁ 2)
  have hpoint := hβ.contDiffAt (isOpen_Iio.mem_nhds (show x + Real.log
    (invariantMass (total p)^2) < X from (add_le_of_nonpos_right hlog).trans_lt hx))
  dsimp only [P]
  simp only [fixedTotalQuarticCorrectionCoeff_rest _ _ _ _ _ _ _ _ _ (Real.exp_pos _) _]
  rw [iteratedDeriv_const_mul_field]
  exact congrArg (_ * ·) (iteratedDeriv_trialPairCorrection_logMass A c β p q hp he i j order x hpoint)

end QG.Scalar.Scattering
