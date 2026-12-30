import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick

/-! The canonical added marked block on the common finite-occupation core. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem addedMarkBlock_eq_slots (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    addedMarkBlock A c 2 3 p q i j = ∑ a, addedMarkSlot A c p q a i j := by
  rw [addedMarkBlock_two_three, addedMarkKernel, marked_true_sub_false_eq_sum_addedMarkSlot]

theorem eventually_fixedTotalAddedMarkCore_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (u : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in f, ∀ v : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future,
      ‖fixedTotalOccupationCoreElement (addedMarkBlock A c)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
        fixedTotalOccupationCoreElement (addedMarkBlock A c)
          (fixedTotalQuarticPhysicalCoreVector Q hQ u)
          (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  exact eventually_fixedTotalMarkedCore_formError (addedMarkBlock A c) (fixedTotalAddedMark_support A c)
    (symmetric_addedMarkBlock A c) (fun a i j pq => addedMarkSlot A c pq.1 pq.2 a i j)
    (addedMarkBlock_eq_slots A c) (measurable_addedMarkSlot A c)
    (fixedTotalAddedMarkSlot_softBound A c hA) hP hQ hPQ
    (fun n a i j k l r => (ae_continuousAt_fixedTotalAddedMarkCoeff A c a n i j k l r).mono
      fun _ hz => hz Q hQ) u hη

end QG.Scalar.Scattering
