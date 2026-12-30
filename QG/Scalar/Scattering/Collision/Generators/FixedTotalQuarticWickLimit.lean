import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoeffLimit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

/-! Connect the summand estimates to the physical quartic Wick block. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability

local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private def quarticWickTerm (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (u v : RestSum) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n)))
    (P : Four) (z : SpectatorShells 0 0 n) : ℂ :=
  conj (fixedTotalOccupationSumWave v (0+n) z.2 r) *
    fixedTotalQuarticCoeff A c β n i j k l r P z *
    fixedTotalOccupationSumWave u (0+n) z.1 l

private theorem quarticJacobian_cancel {P : Four} (hP : P ∈ futureCone) (n : ℕ) :
    ((invariantMass P ^ (2*n) : ℝ) : ℂ) * (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) *
      (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) = 1 := by
  simp only [Complex.ofReal_pow, Complex.ofReal_inv, Nat.mul_comm 2 n, pow_mul]
  have hm := Complex.ofReal_ne_zero.mpr (invariantMass_pos_of_future P hP).ne'
  field_simp [hm]

private theorem fixedTotalRestEntry_quartic_expansion (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (n : ℕ) (u v : RestSum) (i j : Spins 2) (z : SpectatorShells 0 0 n) {P : Four} (hP : P ∈ futureCone) :
    ((invariantMass P ^ (2*n) : ℝ) : ℂ) * fixedTotalRestEntry
      (trialQuarticBlock A c β) P hP 0 0 n u v i j z =
      ∑ k : Spins n, ∑ r : Spins (2+(0+n)), ∑ l : Spins (2+(0+n)),
        quarticWickTerm A c β n u v i j k l r P z := by
  let m := invariantMass P
  let jaco := ((m ^ (2*n) : ℝ) : ℂ)
  let ρ := (((m ^ n)⁻¹ : ℝ) : ℂ)
  have hcancel : jaco * ρ * ρ = 1 := quarticJacobian_cancel hP n
  change jaco * fixedTotalRestEntry _ _ _ _ _ _ _ _ _ _ _ = _
  simp only [fixedTotalRestEntry, fixedTotalRestWave, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro k _
  let K := trialPrescribedBlock A c β 2 2
      (shellAt (spectatorActiveShell 0 n z.1) m P) (shellAt (spectatorActiveShell 0 n z.2) m P) i j
  let fu (l : Spins (2+(0+n))) := fixedTotalSpinCoeff P z.1 l (appendSpins 0 n i k) *
    fixedTotalOccupationSumWave u (0+n) z.1 l
  let fv (r : Spins (2+(0+n))) := conj (fixedTotalSpinCoeff P z.2 r (appendSpins 0 n j k)) *
    conj (fixedTotalOccupationSumWave v (0+n) z.2 r)
  rw [fixedTotalShellEquiv_apply, fixedTotalShellEquiv_apply,
    spectatorActiveShell_shellAt, spectatorActiveShell_shellAt]
  simp only [transport, map_sum, map_mul]
  change jaco * (ρ * (∑ r, fv r) * K * (ρ * (∑ l, fu l))) = _
  calc
    _ = (jaco*ρ*ρ) * ((∑ r, fv r) * K * (∑ l, fu l)) := by ring
    _ = _ := by
      rw [hcancel, one_mul]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro l _
      unfold fv fu K m quarticWickTerm fixedTotalQuarticCoeff
      ring

/-- The transported quartic Wick block is the finite sum of the controlled
spin matrix elements on the common spectator measure. -/
theorem fixedTotalLifted_quartic_eq_restTerms (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (n : ℕ) (u v : RestSum) {P : Four} (hP : P ∈ futureCone) :
    fixedTotalLifted (trialQuarticBlock A c β) P 0 0 n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
    ((Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
      (n.factorial * Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ)) : ℝ) : ℂ) *
      ∑ i : Spins 2, ∑ j : Spins 2, ∑ k : Spins n,
        ∑ r : Spins (2+(0+n)), ∑ l : Spins (2+(0+n)),
          ∫ z, quarticWickTerm A c β n u v i j k l r P z ∂μ n := by
  rw [fixedTotalLifted_eq_restEntry (trialQuarticBlock A c β) P hP 0 0 n u v
    (measurable_trialPairBlock A c β hβ)]
  let jaco := ((invariantMass P ^ (2*n) : ℝ) : ℂ)
  let d : ℂ := ((Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
      (n.factorial * Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ))) : ℝ)
  simp only [Nat.zero_add, Nat.add_zero]
  change jaco * d * (∑ i, ∑ j, ∫ z,
    fixedTotalRestEntry (trialQuarticBlock A c β) P hP 0 0 n u v i j z ∂μ n) =
      d * ∑ i, ∑ j, ∑ k, ∑ r, ∑ l, ∫ z, quarticWickTerm A c β n u v i j k l r P z ∂μ n
  have hf (i j : Spins 2) (k : Spins n) (r l : Spins (2+(0+n))) :
      Integrable (quarticWickTerm A c β n u v i j k l r P) (μ n) :=
    integrable_fixedTotalQuarticCoeff A c β hβ hB n i j k l r
      (u (0+n)) (v (0+n)) hP
  calc
    _ = d * ∑ i, ∑ j, ∫ z, jaco * fixedTotalRestEntry (trialQuarticBlock A c β) P hP 0 0 n u v i j z ∂μ n := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : (∫ z, jaco * fixedTotalRestEntry (trialQuarticBlock A c β) P hP 0 0 n u v i j z ∂μ n) =
          ∫ z, ∑ k, ∑ r, ∑ l, quarticWickTerm A c β n u v i j k l r P z ∂μ n :=
        integral_congr_ae (Eventually.of_forall fun z =>
          fixedTotalRestEntry_quartic_expansion A c β n u v i j z hP)
      rw [he]
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun l _ => hf i j k r l)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun l _ => hf i j k r l)]
      exact Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun l _ => hf i j k r l

end QG.Scalar.Scattering
