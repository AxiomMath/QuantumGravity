import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLift

/-! Reconstruct the untouched memory by discarding the syndrome and
putting the vacuum number column in the selected input factor. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N : ℕ} {k : Scale N} {Q : Mask} {C : Encoder} {R H B : Hilbert}
  {D : SurvivorRead C k Q} {input : Split (SurvivorNumber k Q) R H}

private def receiverVacuum (input : Split (SurvivorNumber k Q) R H) : Iso R H :=
  stationBasisColumn input (stationCountBasis _ 0) ((stationCountBasis _).orthonormal.1 0)

def SurvivorLift.receiverMemory (V : SurvivorLift D input) : Channel V.retained H :=
  postChannel V.spectators.right (inclusionChannel (receiverVacuum input))

theorem SurvivorLift.receiverMemory_recovers (V : SurvivorLift D input)
    (X : Op H) (hX : ∀ Y, Commute X (input.left.pull Y)) :
    isometry V.read (V.logical.right.pull (V.receiverMemory.pull X)) = X := by
  rw [SurvivorLift.receiverMemory, postChannel_pull, station_inclusion_pull, V.keeps]
  exact left_of_commute (swapLegs input) (stationCountBasis _ 0)
    ((stationCountBasis _).orthonormal.1 0) X hX

theorem receiverSplit_right_mul (J : Split R B H) (X Y : Op B) :
    J.right.pull (X * Y) = J.right.pull X * J.right.pull Y := by
  apply onTotal (pairTotal J)
  rintro ⟨u,v⟩
  simp only [mul_apply_eq_comp, J.second]

theorem receiverSplit_right_commute (J : Split R B H) {X Y : Op B} (h : Commute X Y) :
    Commute (J.right.pull X) (J.right.pull Y) := by
  change J.right.pull X * J.right.pull Y = J.right.pull Y * J.right.pull X
  rw [← receiverSplit_right_mul, ← receiverSplit_right_mul, h.eq]

theorem receiverUndo_preserves (J : Split R B H) (U : Unitary B B) (X : Op H)
    (hX : Commute X (J.right.pull (unitaryOp U))) :
    oneKraus (J.right.pull (unitaryOp U)) X = X := by
  have hU : (unitaryOp U).adjoint * unitaryOp U = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact adjointIso U.toLinearIsometry u
  let T := J.right.pull (unitaryOp U)
  have hT : T.adjoint * T = 1 := by
    change (J.right.pull (unitaryOp U)).adjoint * J.right.pull (unitaryOp U) = 1
    rw [← pullAdjoint, ← receiverSplit_right_mul, hU, Channel.total]
  change T.adjoint * (X * T) = X
  rw [hX.eq, ← mul_assoc, hT, one_mul]

private theorem receiverCommutant_adjoint {M : Algebra H}
    (hM : ∀ X ∈ M, X.adjoint ∈ M) {U : Op H} (hU : U ∈ commutant M) :
    U.adjoint ∈ commutant M := by
  intro Y hY
  change Commute (star U) Y
  simpa only [star_star] using (hU Y.adjoint (hM Y hY)).star_left

private theorem receiverGenerated_adjoint {M : Algebra H} {U : Op H}
    (hU : U ∈ generated M) : U.adjoint ∈ generated M := by
  apply receiverCommutant_adjoint _ hU
  intro V hV
  apply receiverCommutant_adjoint _ hV
  rintro Y (hY | ⟨Y,hY,rfl⟩)
  · exact Or.inr ⟨Y,hY,rfl⟩
  · exact Or.inl (by rwa [ContinuousLinearMap.adjoint_adjoint])

theorem receiverGenerated_conjugate {M : Algebra H} {U X : Op H}
    (hU : U ∈ generated M) (hX : X ∈ generated M) : oneKraus U X ∈ generated M := by
  intro Y hY
  change Commute (U.adjoint * (X * U)) Y
  exact ((receiverGenerated_adjoint hU) Y hY).mul_left ((hX Y hY).mul_left (hU Y hY))

end QG.Scalar.Measurements.Stations
