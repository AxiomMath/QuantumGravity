import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredExit
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescribedLimit
import QG.Scalar.Scattering.Collision.Mixed.ScalarParity

/-! Pair the exact prescribed core interaction against a single outgoing occupation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel BoundedFibreKernel

open private fixedTotalLifted_eq_zero_of_incoming fixedTotalLifted_eq_zero_of_outgoing
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
open private occupationSumWave_ae_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
open private appendSpins_zero from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
open private marked_false_mixed_zero from QG.Scalar.Scattering.Collision.Mixed.ScalarParity
open private trialQuarticBlock_zero from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private trialPrescribedCoreElement_eq_sum
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescribedLimit

set_option maxHeartbeats 1200000

private theorem mixedMeasuredSynthesis_core_single (M : BlockLaw) (P : futureCone)
    (u v : fixedTotalFiniteOccupations P P.property) (k : ℕ)
    (hu : ∀ n > 0, u.val n = 0) (hv : ∀ n ≠ k, v.val n = 0) :
    fixedTotalOccupationCoreElement M u v =
      fixedTotalLifted M P 0 k 0 (fixedTotalOccupationSumWave u.val)
        (fixedTotalOccupationSumWave v.val) := by
  rw [fixedTotalOccupationCoreElement_eq M u v
    (fun n hn => hu n ((Nat.zero_le k).trans_lt hn))
    (fun n hn => hv n hn.ne')]
  unfold fixedTotalLiftElement
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  swap
  · intro n _ hn
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    exact fixedTotalLifted_eq_zero_of_incoming M a b n P _ _
      (occupationSumWave_ae_zero u.val _ (hu _ (by omega)))
  rw [Nat.sub_zero, Finset.sum_eq_single_of_mem 0 (by simp)]
  swap
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    exact fixedTotalLifted_eq_zero_of_incoming M a b 0 P _ _
      (occupationSumWave_ae_zero u.val _ (hu _ (by omega)))
  refine Finset.sum_eq_single_of_mem k (by simp) ?_
  intro b _ hb
  exact fixedTotalLifted_eq_zero_of_outgoing M 0 b 0 P _ _
    (occupationSumWave_ae_zero v.val _ (hv _ (by simpa only [Nat.add_zero] using hb)))

private theorem mixedMeasuredSynthesis_lifted_zero (M : BlockLaw) (P : futureCone) (k : ℕ)
    (u v : FixedTotalOccupationSum P P.property) (h : M 2 (2+k) = 0) :
    fixedTotalLifted M P 0 k 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) = 0 := by
  simp only [fixedTotalLifted, fixedTotalEntry, h, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, integral_zero]

private theorem mixedMeasuredSynthesis_original_zero (A : CollisionData) (c : Constants)
    (P : futureCone) (u v : FixedTotalOccupationSum P P.property) (k : ℕ)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0) :
    fixedTotalLifted (originalMarkBlock A c) P 0 k 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) = 0 := by
  by_cases hk : k = 1
  · subst k
    have he (i : Spins 2) (j : Spins 3) :
        (∫ z, fixedTotalEntry (originalMarkBlock A c) 0 1 0
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j z
          ∂fixedTotalSpectatorMeasure 0 1 0 P) = 0 := by
      rw [← integral_zero (G := ℂ) (μ := fixedTotalSpectatorMeasure 0 1 0 P)]
      apply integral_congr_ae
      filter_upwards [(fixedTotalSpectatorMeasure_fst_quasi 0 1 0 P).ae hMixed] with z hz
      by_cases hi : mixedPair i
      · have hm : originalMarkBlock A c (2+0) (2+1)
            (spectatorActiveShell 0 0 z.1) (spectatorActiveShell 1 0 z.2) i j = 0 := by
          change originalMarkBlock A c 2 3 _ _ _ _ = 0
          rw [originalMarkBlock_two_three]
          exact marked_false_mixed_zero A c _ _ i j hi
        simp only [fixedTotalEntry, hm, mul_zero, zero_mul, Finset.sum_const_zero]
      · simp only [fixedTotalEntry, appendSpins_zero, fixedTotalOccupationSumWave, hz i hi,
          mul_zero, Finset.sum_const_zero]
    simp only [fixedTotalLifted, he, Finset.sum_const_zero, mul_zero]
  · exact mixedMeasuredSynthesis_lifted_zero _ P k u v
      (fixedTotalOriginalMark_support A c 0 k (fun h => hk (congrArg Prod.snd h))
        (by simp))

private theorem mixedMeasuredSynthesis_core_exits (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) (hβB : ∀ t > 0, |β t| ≤ 1)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (P : futureCone)
    (hInt : ∀ N, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P P.property N)
    (u v : fixedTotalFiniteOccupations P P.property) (k : ℕ) (hk : 0 < k)
    (hu : ∀ n > 0, u.val n = 0) (hv : ∀ n ≠ k, v.val n = 0)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u.val 0) p i = 0) :
    fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v =
      fixedTotalLifted (addedMarkBlock A c) P 0 k 0 (fixedTotalOccupationSumWave u.val)
        (fixedTotalOccupationSumWave v.val) +
      fixedTotalLifted (higherOrdinaryBlock A c univ) P 0 k 0 (fixedTotalOccupationSumWave u.val)
        (fixedTotalOccupationSumWave v.val) := by
  rw [trialPrescribedCoreElement_eq_sum A c β hβ hβB hRatio hRs P.property hInt]
  simp only [mixedMeasuredSynthesis_core_single _ P u v k hu hv,
    mixedMeasuredSynthesis_lifted_zero (trialQuarticBlock A c β) P k u.val v.val
      (trialQuarticBlock_zero A c β 0 k (fun h => hk.ne' h.2)),
    mixedMeasuredSynthesis_original_zero A c P u.val v.val k hMixed, zero_add]

end QG.Scalar.Scattering
