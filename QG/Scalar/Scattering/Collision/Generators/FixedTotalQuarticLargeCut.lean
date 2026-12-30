import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationRemoval

/-! A fixed cut excluding zero active mass yields bounded kernels on the
common conserving measure, without imposing an active boost bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveEmbedding spectatorActiveShell_eq_comp
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationRemoval
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

private theorem spectatorActiveShell_energy_le (a n : ℕ) (z : Shell (2+(a+n))) :
    (total (spectatorActiveShell a n z)).1 ≤ (total z).1 := by
  rw [spectatorActiveShell_eq_comp]
  simp only [total, Prod.fst_sum, nullVec, Function.comp_apply]
  rw [← Finset.sum_map Finset.univ (spectatorActiveEmbedding a n) (fun l => ‖z l‖)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

private theorem quartic_total_shellAt (p : Shell 2) {P : Four} (hP : P ∈ futureCone) :
    total (shellAt p (invariantMass P) P) = (pairBoost P hP).L (invariantMass P • total p) := by
  rw [shellAt_eq_momentumMap p hP, ordinary_total_momentumMap,
    total_smul _ (invariantMass_pos_of_future P hP).le]

/-- Keep one fixed positive cut in the invariant unit-rest active scale.
On locally bounded positive full masses the remaining quartic kernel is
bounded on the common spectator measure, simultaneously in all spins. -/
theorem ae_trialQuartic_largeCut_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B δ L U : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (hδ : 0 < δ) (hL : 0 < L)
    (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n (1,0),
      ∀ P ∈ futureCone, invariantMass P ^ 2 ∈ Icc L U → ∀ i j : Spins 2,
        let p := spectatorActiveShell 0 n z.1
        let q := spectatorActiveShell 0 n z.2
        ‖(if δ < quarticActiveScale c p then trialPrescribedBlock A c β 2 2
          (shellAt p (invariantMass P) P) (shellAt q (invariantMass P) P) i j else 0)‖ ≤ D := by
  obtain ⟨D, hD, hcap⟩ := trialQuartic_pointwise_compact_scale A c β
    (b := U * (c.G / c.hbar)) hB (mul_pos hL hδ)
  refine ⟨D, hD, ?_⟩
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_total 0 0 n (1,0)] with z hp he hz
  intro P hP hmass i j p q
  have ht : quarticActiveScale c p ≤ c.G / c.hbar := by
    have hpE := (spectatorActiveShell_energy_le 0 n z.1).trans_eq (congrArg Prod.fst hz.1)
    have hpm : invariantMass (total p) ≤ (1 : ℝ) := (invariantMass_le_lab_energy hp).trans hpE
    have hm₀ : 0 ≤ invariantMass (total p) := Real.sqrt_nonneg _
    have hsq : invariantMass (total p)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hm₀ hpm 2
    unfold quarticActiveScale
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsq c.gravity.le).trans_eq (mul_one _)) c.quantum.le
  by_cases hd : δ < quarticActiveScale c p
  · rw [ite_eq_left hd]
    let x := shellAt p (invariantMass P) P
    let y := shellAt q (invariantMass P) P
    let Q := total x
    have hxy : total x = total y := by
      dsimp only [x, y]
      rw [quartic_total_shellAt p hP, quartic_total_shellAt q hP, he]
    have hQ : Q ∈ futureCone := ordinary_total_future_of_mass_pos x (by
      dsimp only [Q, x]
      rw [quartic_shellAt_total_scale p hP]
      exact mul_pos (invariantMass_pos_of_future P hP) (invariantMass_pos_of_future (total p) hp))
    have hQscale : c.G * invariantMass Q ^ 2 / c.hbar ∈ Icc (L*δ) (U * (c.G/c.hbar)) := by
      change quarticActiveScale c x ∈ Icc _ _
      dsimp only [x]
      rw [quarticActiveScale_shellAt c p hP]
      exact ⟨mul_le_mul hmass.1 hd.le hδ.le (pow_nonneg (invariantMass_pos_of_future P hP).le _),
        mul_le_mul hmass.2 ht (hδ.trans hd).le (hL.trans_le (hmass.1.trans hmass.2)).le⟩
    obtain ⟨a, ha⟩ := pair_has_restAngle x hQ
    obtain ⟨b, hb⟩ := pair_has_restAngle y (hxy ▸ hQ)
    have hb' : y = boostedRestPair Q b := by simpa only [← hxy] using hb
    change ‖trialPrescribedBlock A c β 2 2 x y i j‖ ≤ D
    rw [ha, hb']
    exact hcap Q hQ hQscale a b i j
  · simpa only [ite_eq_right hd, norm_zero] using hD

end QG.Scalar.Scattering
