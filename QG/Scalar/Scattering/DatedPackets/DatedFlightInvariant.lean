import QG.Scalar.Scattering.DatedPackets.DatedFlightWeights

/-! Invariance of each weight under a compatible one-leg projection. -/

noncomputable section

open Finset

namespace QG.Scalar.Scattering

open ScalarModel Boson
open scoped InnerProductSpace

open private crossingSplit tensorMap_ext crossingAppend crossingAppend_apply
  from QG.Scalar.Scattering.Products.OrderedCrossing

/-- Taking the adjoint of a tensor map takes the adjoint on each factor. -/
theorem orderedTensorMap_adjoint {E F G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : E →L[ℂ] G) (R : F →L[ℂ] K) :
    (orderedTensorMap L R).adjoint = orderedTensorMap L.adjoint R.adjoint := by
  ext z
  apply orderedPure_ext
  intro u v
  have h : (orderedTensorMap L.adjoint R.adjoint).adjoint (orderedPure u v) =
      orderedPure (L u) (R v) := by
    apply orderedPure_ext
    intro x y
    simp only [ContinuousLinearMap.adjoint_inner_right, orderedTensorMap_pure, orderedPure_inner,
      ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.adjoint_inner_right, orderedTensorMap_pure,
    ← ContinuousLinearMap.adjoint_inner_left, h]

variable {H : Hilbert}

private theorem datedFlight_adjoint_intertwine (P : Op H) (hp : P.adjoint = P)
    (K : H.E →L[ℂ] OrderedTensor H.E H.E)
    (hK : ∀ v, K (P v) = orderedTensorMap P P (K v)) (z : OrderedTensor H.E H.E) :
    P (K.adjoint z) = K.adjoint (orderedTensorMap P P z) := by
  have he : K ∘L P = orderedTensorMap P P ∘L K := ContinuousLinearMap.ext hK
  have ha := congrArg (fun L : H.E →L[ℂ] OrderedTensor H.E H.E => L.adjoint) he
  change (K ∘L P).adjoint = (orderedTensorMap P P ∘L K).adjoint at ha
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hp,
    orderedTensorMap_adjoint, hp] at ha
  exact DFunLike.congr_fun ha z

private theorem datedFlight_recover_intertwine (S : Sectors H) (P : Op H) (N : ℕ)
    (hp : P.adjoint = P)
    (hs : ∀ k v, orderedSplit S 1 k (P v) = orderedTensorMap P P (orderedSplit S 1 k v))
    (z : OrderedTensor H.E H.E) :
    P (orderedRecover S N z) = orderedRecover S N (orderedTensorMap P P z) := by
  simp only [orderedRecover, _root_.sum_apply, map_sum, smul_apply, map_smul]
  exact sum_congr rfl fun k _ => by
    rw [datedFlight_adjoint_intertwine P hp (orderedSplit S 1 k) (hs k)]

private theorem datedFlight_crossing_fixed (S : Sectors H) (T P : Op H) (N : ℕ)
    (hp : P.adjoint = P) (hid : ∀ v, P (P v) = P v)
    (hs : ∀ k v, orderedSplit S 1 k (P v) = orderedTensorMap P P (orderedSplit S 1 k v))
    (r : H.E) (ho : orderedTensorMap P P (orderedOpening S T r) = orderedOpening S T r)
    (hj : ∀ y, P ((orderedOpening S T).adjoint (orderedPure r y)) =
      (orderedOpening S T).adjoint (orderedPure r y))
    (v : H.E) (hv : P v = v) :
    orderedTensorMap P P (orderedCrossing S T N (orderedPure r v)) =
      orderedCrossing S T N (orderedPure r v) := by
  let I := ContinuousLinearMap.id ℂ H.E
  let Q := orderedTensorMap P P
  let K := crossingSplit S N
  let Λ := orderedOpening S T
  have hK (x : H.E) : K (P x) = Q (K x) := by
    simp only [K, Q, crossingSplit, _root_.sum_apply, map_sum, hs]
  have hKadj (z : OrderedTensor H.E H.E) : P (K.adjoint z) = K.adjoint (Q z) :=
    datedFlight_adjoint_intertwine P hp K hK z
  have hKv : Q (K v) = K v := by rw [← hK, hv]
  let J := orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L crossingAppend v
  let M := orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedInsert r
  have hJ : Q ∘L J = J ∘L Q := by
    apply tensorMap_ext
    intro x y
    simp only [J, Q, I, ContinuousLinearMap.comp_apply, crossingAppend_apply,
      orderedUnassociate_pure, orderedTensorMap_pure, ContinuousLinearMap.id_apply, hKadj, hv]
  have hM : Q ∘L M ∘L Q = M ∘L Q := by
    apply tensorMap_ext
    intro x y
    simp only [M, Q, I, Λ, ContinuousLinearMap.comp_apply, orderedInsert_apply,
      orderedAssociate_pure, orderedTensorMap_pure, ContinuousLinearMap.id_apply, hj, hid]
  have hCreate : Q (J (Λ r)) = J (Λ r) := by
    have ho' : Q (Λ r) = Λ r := ho
    simpa only [ContinuousLinearMap.comp_apply, ho'] using DFunLike.congr_fun hJ (Λ r)
  have hJoin : Q (M (K v)) = M (K v) := by
    simpa only [ContinuousLinearMap.comp_apply, hKv] using DFunLike.congr_fun hM (K v)
  have hCross : orderedCrossing S T N (orderedPure r v) = J (Λ r) - M (K v) := by
    simp only [orderedCrossing, J, M, I, K, Λ, sub_apply, ContinuousLinearMap.comp_apply,
      orderedTensorMap_pure, ContinuousLinearMap.id_apply, crossingAppend_apply, orderedInsert_apply]
  rw [hCross, map_sub, hCreate, hJoin]

/-- A projection respecting the splits, free inputs, and marked opening
and join fixes every weight of the ordered recursion. -/
theorem datedFlightWeight_fixed {n : ℕ} (S : Sectors H) (T P : Op H) (N : ℕ)
    (u r : Fin n → H.E) (hp : P.adjoint = P) (hid : ∀ v, P (P v) = P v)
    (h0 : P S.vac = S.vac)
    (hs : ∀ k v, orderedSplit S 1 k (P v) = orderedTensorMap P P (orderedSplit S 1 k v))
    (hu : ∀ i, P (u i) = u i)
    (ho : ∀ i, orderedTensorMap P P (orderedOpening S T (r i)) = orderedOpening S T (r i))
    (hj : ∀ i y, P ((orderedOpening S T).adjoint (orderedPure (r i) y)) =
      (orderedOpening S T).adjoint (orderedPure (r i) y))
    (A : Finset (Fin n)) (k : ℕ) :
    P (datedFlightWeight S T N u r A k) = datedFlightWeight S T N u r A k := by
  induction A using Finset.strongInductionOn generalizing k with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      rw [datedFlightWeight_empty]
      split
      · exact h0
      · exact map_zero P
    have hD (U : Finset (Fin n)) (hU : U ⊂ A) :
        P (if k = 0 then 0 else datedFlightWeight S T N u r U (k-1)) =
          if k = 0 then 0 else datedFlightWeight S T N u r U (k-1) := by
      split
      · exact map_zero P
      · exact ih U hU (k-1)
    rw [datedFlightWeight_step S T N u r hA, datedFlightStep,
      datedFlight_recover_intertwine S P N hp hs]
    apply congrArg (orderedRecover S N)
    simp only [map_sum, map_add, smul_apply, map_smul]
    refine sum_congr rfl fun i hi => ?_
    have hfree := ih _ (erase_ssubset hi) k
    have hcross := datedFlight_crossing_fixed S T P N hp hid hs (r i) (ho i) (hj i) _
      (hD _ (erase_ssubset hi))
    simp only [orderedInsert_apply, orderedTensorMap_pure, hu, hfree, hcross]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [neg_apply, map_neg, hj,
      hD _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi))]

end QG.Scalar.Scattering
