import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestBalancedMoment
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCoreIntegrability
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! Rest coefficients for finite higher-ordinary amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private invariantMass_total_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry

local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

def fixedTotalOrdinaryCoeff (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ)
    (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n)))
    (P : Four) (z : SpectatorShells a b n) : ℂ :=
  ((invariantMass P ^ (a+b) : ℝ) : ℂ) *
    conj (fixedTotalSpinCoeff P z.2 r (appendSpins b n j k)) *
    higherOrdinaryBlock A c S (2+a) (2+b)
      (shellAt (spectatorActiveShell a n z.1) (invariantMass P) P)
      (shellAt (spectatorActiveShell b n z.2) (invariantMass P) P) i j *
    fixedTotalSpinCoeff P z.1 l (appendSpins a n i k)

theorem measurable_fixedTotalOrdinaryCoeff (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) {P : Four} (hP : P ∈ futureCone) :
    Measurable (fixedTotalOrdinaryCoeff A c S a b n i j k l r P) := by
  have h₁ := (measurable_fixedTotalSpinCoeff hP l (appendSpins a n i k)).comp
    (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
  have h₂ := (measurable_fixedTotalSpinCoeff hP r (appendSpins b n j k)).comp
    (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
  have hp := ((measurable_shellAt_fixed (invariantMass P) P).comp
    (measurable_spectatorActiveShell a n)).comp
    (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
  have hq := ((measurable_shellAt_fixed (invariantMass P) P).comp
    (measurable_spectatorActiveShell b n)).comp
    (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
  have hm : Measurable (fun z : Shell (2+a) × Shell (2+b) =>
      higherOrdinaryBlock A c S (2+a) (2+b) z.1 z.2 i j) := by
    by_cases hd : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S
    · simpa only [higherOrdinaryBlock, ite_eq_left hd] using measurable_ordinaryBlock A c i j
    · simp [higherOrdinaryBlock, hd]
  exact ((measurable_const.mul (Complex.continuous_conj.measurable.comp h₂)).mul
    (hm.comp (hp.prodMk hq))).mul h₁

theorem ae_continuousAt_fixedTotalOrdinaryCoeff (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) :
    ∀ᵐ z ∂μ[a,b,n], ∀ P ∈ futureCone,
      ContinuousAt (fun Q => fixedTotalOrdinaryCoeff A c S a b n i j k l r Q z) P := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future a b n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total a b n (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (a+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (b+n) (1,0))] with z hza hze hz₁ hz₂
  intro P hP
  by_cases hd : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S
  · have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    simp only [fixedTotalOrdinaryCoeff, higherOrdinaryBlock, ite_eq_left hd]
    exact (((Complex.continuous_ofReal.continuousAt.comp (hm.continuousAt.pow _)).mul
      (Complex.continuous_conj.continuousAt.comp (continuousAt_fixedTotalSpinCoeff hP hz₂ r _))).mul
      (continuousAt_ordinaryBlock_shellAt A c (by omega) (by omega) hza hze hP i j)).mul
      (continuousAt_fixedTotalSpinCoeff hP hz₁ l _)
  · simp [fixedTotalOrdinaryCoeff, higherOrdinaryBlock, hd, continuousAt_const]

private theorem spectatorActiveEnergy_le (a n : ℕ) (p : Shell (2+(a+n))) :
    (total (spectatorActiveShell a n p)).1 ≤ (total p).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (ih (Fin.init p)).trans ?_
    rw [show p = Fin.snoc (Fin.init p) (p (Fin.last _)) from (Fin.snoc_init_self p).symm]
    simp only [Fin.init_snoc, total_shell_snoc, Prod.fst_add, nullVec, le_add_iff_nonneg_right,
      norm_nonneg]

private theorem activeEnergyProduct_lab_le {r : ℕ} (p : Shell r) {D : ℝ}
    (hD : (total p).1 ≤ D) : activeEnergyProduct p ≤ D ^ r := by
  calc
    _ ≤ ∏ _ : Fin r, D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun l _ => (shell_leg_norm_le_total p l).trans hD)
    _ = _ := by simp

/-- The local lab-energy ceiling gives an integrable mass-balanced
envelope independent of the transporting total. -/
theorem ae_fixedTotalOrdinaryCoeff_bound (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) {B D : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ p q, total p = total q → (total p).1 ≤ D →
      ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B) :
    ∀ᵐ z ∂μ[a,b,n], ∀ P ∈ futureCone, P.1 ≤ D →
      ‖fixedTotalOrdinaryCoeff A c S a b n i j k l r P z‖ ≤
        fixedTotalOrdinaryEnvelope a b (B * Real.sqrt (D^(2+a)) * Real.sqrt (D^(2+b)))
          (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future a b n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total a b n (1,0),
    ae_fixedTotalSpectatorMeasure_total a b n (1,0),
    (fixedTotalSpectatorMeasure_fst_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (a+n) (1,0)),
    (fixedTotalSpectatorMeasure_snd_quasi a b n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (b+n) (1,0))] with z hza hze hz hz₁ hz₂
  intro P hP hPD
  by_cases hd : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S
  · let p := spectatorActiveShell a n z.1
    let q := spectatorActiveShell b n z.2
    let m := invariantMass P
    let u := shellAt p m P
    let v := shellAt q m P
    let E := ‖energyNormalizedOrdinary A c u v i j‖
    have hE : 0 ≤ E := norm_nonneg _
    have hm : 0 < m := invariantMass_pos_of_future P hP
    have ht : total u = total v := by
      dsimp only [u, v, m]
      rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
        ordinary_total_momentumMap, ordinary_total_momentumMap, total_smul _ hm.le,
        total_smul _ hm.le, show total p = total q from hze]
    have hu : (total u).1 ≤ D := by
      have he := spectatorActiveEnergy_le a n (shellAt z.1 m P)
      rw [spectatorActiveShell_shellAt, total_shellAt z.1 hz.1 P hP] at he
      exact he.trans hPD
    have hv : (total v).1 ≤ D := ht ▸ hu
    have hw := hpoint u v ht hu
    have ha : 0 < invariantMass (total p) ^ (a+b) :=
      pow_pos (invariantMass_pos_of_future _ hza) _
    have hW : m^(a+b) * E ≤ B / invariantMass (total p)^(a+b) := by
      rw [invariantMass_total_shellAt p hP, mul_pow] at hw
      apply (le_div_iff₀ ha).mpr
      convert hw using 1
      ring
    simp only [fixedTotalOrdinaryCoeff, higherOrdinaryBlock, ite_eq_left hd, norm_mul,
      Complex.norm_conj]
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hm.le _),
      ordinaryBlock_eq_energyNormalized_mul A c (by omega) (by omega), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    change m^(a+b) * ‖fixedTotalSpinCoeff P z.2 r (appendSpins b n j k)‖ *
      (E * (Real.sqrt (activeEnergyProduct u) * Real.sqrt (activeEnergyProduct v))) *
      ‖fixedTotalSpinCoeff P z.1 l (appendSpins a n i k)‖ ≤ _
    calc
      _ ≤ m^(a+b) * 1 *
          (E * (Real.sqrt (D^(2+a)) * Real.sqrt (D^(2+b)))) * 1 := by
        gcongr
        · exact norm_fixedTotalSpinCoeff_le_one hP hz₂ _ _
        · exact activeEnergyProduct_lab_le u hu
        · exact activeEnergyProduct_lab_le v hv
        · exact norm_fixedTotalSpinCoeff_le_one hP hz₁ _ _
      _ = (m^(a+b) * E) * (Real.sqrt (D^(2+a)) * Real.sqrt (D^(2+b))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hW (by positivity)).trans_eq (by
        unfold fixedTotalOrdinaryEnvelope
        ring)
  · simp only [fixedTotalOrdinaryCoeff, higherOrdinaryBlock, ite_eq_right hd, Pi.zero_apply,
      mul_zero, zero_mul, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (pow_nonneg (Real.sqrt_nonneg _) _)

end QG.Scalar.Scattering
