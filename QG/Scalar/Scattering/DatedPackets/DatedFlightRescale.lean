import QG.Scalar.Scattering.DatedPackets.DatedFlightWeights
import QG.Scalar.Scattering.Products.OrderedRemovalLinear

/-! Local rescaling of the marked openings in the vacuum-divided recursion. -/

noncomputable section

open Finset

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private crossingSplit tensorMap_ext from QG.Scalar.Scattering.Products.OrderedCrossing
open private orderedInsert_smul from QG.Scalar.Scattering.Products.OrderedRemovalLinear

variable {H : Hilbert} (S : Sectors H) (T V : Op H) (N : ℕ)

private theorem datedFlight_crossing_rescale (a : ℂ) (r : H.E)
    (hopen : orderedOpening S T r = a • orderedOpening S V r)
    (hjoin : ∀ y, (orderedOpening S T).adjoint (orderedPure r y) =
      a • (orderedOpening S V).adjoint (orderedPure r y)) (v : H.E) :
    orderedCrossing S T N (orderedPure r v) =
      a • orderedCrossing S V N (orderedPure r v) := by
  let I := ContinuousLinearMap.id ℂ H.E
  let J (U : Op H) := orderedTensorMap (orderedOpening S U).adjoint I ∘L
    orderedAssociate ∘L orderedInsert r
  have hJ : J T = a • J V := by
    apply tensorMap_ext
    intro x y
    simp only [J, ContinuousLinearMap.comp_apply, smul_apply,
      orderedInsert_apply, orderedAssociate_pure, orderedTensorMap_pure, hjoin]
    rw [← orderedInsert_apply, orderedInsert_smul, smul_apply,
      orderedInsert_apply]
  have hJapply (z : OrderedTensor H.E H.E) :
      orderedTensorMap (orderedOpening S T).adjoint I (orderedAssociate (orderedPure r z)) =
        a • orderedTensorMap (orderedOpening S V).adjoint I (orderedAssociate (orderedPure r z)) := by
    simpa only [J, ContinuousLinearMap.comp_apply, smul_apply,
      orderedInsert_apply] using DFunLike.congr_fun hJ z
  simp only [orderedCrossing, sub_apply, ContinuousLinearMap.comp_apply, orderedTensorMap_pure,
    ContinuousLinearMap.id_apply, hopen]
  rw [← orderedInsert_apply, orderedInsert_smul, smul_apply,
    map_smul, map_smul, orderedInsert_apply, hJapply, smul_sub]

/-- Scaling the opening and first-leg join on each marked input scales the
degree-`k` coefficient by the corresponding `k`th power. -/
theorem datedFlightWeight_rescale {n : ℕ} (u r : Fin n → H.E) (a : ℝ)
    (hopen : ∀ i, orderedOpening S T (r i) = (a : ℂ) • orderedOpening S V (r i))
    (hjoin : ∀ i y, (orderedOpening S T).adjoint (orderedPure (r i) y) =
      (a : ℂ) • (orderedOpening S V).adjoint (orderedPure (r i) y))
    (A : Finset (Fin n)) (k : ℕ) :
    datedFlightWeight S T N u r A k = (a : ℂ)^k • datedFlightWeight S V N u r A k := by
  have hcross (i : Fin n) (v : H.E) :
      orderedCrossing S T N (orderedPure (r i) v) =
        (a : ℂ) • orderedCrossing S V N (orderedPure (r i) v) :=
    datedFlight_crossing_rescale S T V N (a : ℂ) (r i) (hopen i) (hjoin i) v
  induction A using Finset.strongInductionOn generalizing k with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      by_cases hk : k = 0
      · simp only [datedFlightWeight_empty, hk, ite_true, pow_zero, one_smul]
      · simp only [datedFlightWeight_empty, ite_eq_right hk, smul_zero]
    rw [datedFlightWeight_step S T N u r hA, datedFlightWeight_step S V N u r hA]
    cases k with
    | zero =>
      simp only [datedFlightStep, pow_zero, one_smul, ite_true, map_zero, add_zero,
        sum_const_zero]
      apply congrArg (orderedRecover S N)
      exact sum_congr rfl fun i hi => by rw [ih _ (erase_ssubset hi) 0, pow_zero, one_smul]
    | succ k =>
      simp only [datedFlightStep, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      rw [← map_smul, Finset.smul_sum]
      apply congrArg (orderedRecover S N)
      apply sum_congr rfl
      intro i hi
      have hsingle :
          orderedInsert (u i) (datedFlightWeight S T N u r (A.erase i) (k+1)) =
            (a : ℂ)^(k+1) • orderedInsert (u i) (datedFlightWeight S V N u r (A.erase i) (k+1)) := by
        rw [ih _ (erase_ssubset hi) (k+1), map_smul]
      have hmarked :
          (Complex.I • orderedCrossing S T N)
              (orderedInsert (r i) (datedFlightWeight S T N u r (A.erase i) k)) =
            (a : ℂ)^(k+1) • (Complex.I • orderedCrossing S V N)
              (orderedInsert (r i) (datedFlightWeight S V N u r (A.erase i) k)) := by
        rw [ih _ (erase_ssubset hi) k, map_smul, map_smul]
        simp only [smul_apply, orderedInsert_apply, hcross, smul_smul, pow_succ]
        congr 1
        ring
      have hpair (j : Fin n) :
          orderedInsert ((-(orderedOpening S T).adjoint) (orderedPure (r j) (r i)))
              (datedFlightWeight S T N u r ((A.erase i).erase j) k) =
            (a : ℂ)^(k+1) •
              orderedInsert ((-(orderedOpening S V).adjoint) (orderedPure (r j) (r i)))
                (datedFlightWeight S V N u r ((A.erase i).erase j) k) := by
        rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi)) k,
          map_smul]
        simp only [neg_apply, hjoin, ← smul_neg, orderedInsert_smul,
          smul_apply, smul_smul, pow_succ]
      simp only [hsingle, hmarked, hpair, smul_add, Finset.smul_sum]

end QG.Scalar.Scattering
