import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleOccupation
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation

/-! The actual spatial rotations and reversal in the ordered spectator chart. -/

noncomputable section

open Function

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding Canonical.LogMass

open private reserveRotateFour reserve_total_rotate reserve_mass_rotate reserve_boost_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private appendMomentum from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

/-- Change only the orientation and leave the length and ordering data fixed. -/
def orderedTripleCoordinateOrientation (b : Bool) (g : VacancySO3)
    (z : OrderedTripleCoordinates b) : OrderedTripleCoordinates b :=
  ((g, z.1.2), z.2)

private theorem orderedTripleChart_rotate (b : Bool) (R : VacancyRotation)
    (z : OrderedTripleCoordinates b) :
    (orderedTripleChart b (orderedTripleCoordinateOrientation b
      (vacancySpatialRotationMatrix R * z.1.1) z)).val =
        R.val ∘ (orderedTripleChart b z).val := by
  change (labelSortedTriple b ((sortedTriplePieceChart b).symm
    (vacancySpatialRotationMatrix R * z.1.1, z.1.2), z.2)) =
      R.val ∘ labelSortedTriple b ((sortedTriplePieceChart b).symm z.1, z.2)
  rw [labelSortedTriple, labelSortedTriple, sortedTriplePieceChart_symm_rotate]
  rfl

private theorem orderedTripleChart_reverse (b : Bool) (z : OrderedTripleCoordinates b) :
    (orderedTripleChart b (orderedTripleCoordinateOrientation b
      (z.1.1 * vacancyFrameHalfTurn) z)).val = -(orderedTripleChart b z).val := by
  change (labelSortedTriple b ((sortedTriplePieceChart b).symm
    (z.1.1 * vacancyFrameHalfTurn, z.1.2), z.2)) =
      -labelSortedTriple b ((sortedTriplePieceChart b).symm z.1, z.2)
  rw [labelSortedTriple, labelSortedTriple, sortedTriplePieceChart_symm_reverse]
  rfl

private theorem shellAt_rotate {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (q : Shell n) (m : ℝ) (Q : Four) :
    shellAt (R ∘ q) m (reserveRotateFour R Q) = R ∘ shellAt q m Q := by
  funext i
  have hnull : nullVec (R (q i)) = reserveRotateFour R (nullVec (q i)) := by
    simp [nullVec, reserveRotateFour]
  have hs : m • reserveRotateFour R (nullVec (q i)) =
      reserveRotateFour R (m • nullVec (q i)) := by
    simp [reserveRotateFour]
  simp only [shellAt, Function.comp_apply, hnull, hs, reserve_boost_rotate]
  rfl

private theorem reserveRotateFour_residual (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (n : ℕ) (P : Four) (k : Shell n) :
    reserveRotateFour R P - total (R ∘ k) = reserveRotateFour R (P - total k) := by
  rw [reserve_total_rotate]
  simp [reserveRotateFour, map_sub]

private theorem occupationSlotEquiv_comp {a n : ℕ} (R : Space3 → Space3)
    (k : Shell n) (q : Shell (2+a)) :
    occupationSlotEquiv a n Space3 (R ∘ k, R ∘ q) =
      R ∘ occupationSlotEquiv a n Space3 (k, q) := by
  rw [occupationSlotEquiv_apply, occupationSlotEquiv_apply]
  funext i
  let j := Fin.cast (Nat.add_assoc 2 a n).symm i
  change Fin.append (R ∘ q) (R ∘ k) j = R (Fin.append q k j)
  cases j using Fin.addCases <;> simp

theorem orderedTripleOccupationMap_rotate (b : Bool) (n : ℕ) (P : Four)
    (R : VacancyRotation) (z : Shell n × OrderedTripleCoordinates b) :
    orderedTripleOccupationMap b n (reserveRotateFour R.val P)
      (R.val ∘ z.1, orderedTripleCoordinateOrientation b
        (vacancySpatialRotationMatrix R * z.2.1.1) z.2) =
      R.val ∘ orderedTripleOccupationMap b n P z := by
  unfold orderedTripleOccupationMap
  change occupationSlotEquiv 1 n Space3
    (R.val ∘ z.1, orderedTripleAt b (reserveRotateFour R.val P - total (R.val ∘ z.1))
      (orderedTripleCoordinateOrientation b (vacancySpatialRotationMatrix R * z.2.1.1) z.2)) =
    R.val ∘ occupationSlotEquiv 1 n Space3 (z.1, orderedTripleAt b (P - total z.1) z.2)
  rw [reserveRotateFour_residual]
  have h : orderedTripleAt b (reserveRotateFour R.val (P - total z.1))
      (orderedTripleCoordinateOrientation b (vacancySpatialRotationMatrix R * z.2.1.1) z.2) =
      R.val ∘ orderedTripleAt b (P - total z.1) z.2 := by
    unfold orderedTripleAt
    rw [orderedTripleChart_rotate, reserve_mass_rotate, shellAt_rotate]
  rw [h, occupationSlotEquiv_comp]

theorem orderedTripleOccupationMap_reverse (b : Bool) (n : ℕ) (P : Four)
    (z : Shell n × OrderedTripleCoordinates b) :
    orderedTripleOccupationMap b n (P.1, -P.2)
      (-z.1, orderedTripleCoordinateOrientation b (z.2.1.1 * vacancyFrameHalfTurn) z.2) =
      -orderedTripleOccupationMap b n P z := by
  let R := LinearIsometryEquiv.neg ℝ (E := Space3)
  change orderedTripleOccupationMap b n (reserveRotateFour R P)
    (R ∘ z.1, orderedTripleCoordinateOrientation b (z.2.1.1 * vacancyFrameHalfTurn) z.2) =
    R ∘ orderedTripleOccupationMap b n P z
  unfold orderedTripleOccupationMap
  change occupationSlotEquiv 1 n Space3
    (R ∘ z.1, orderedTripleAt b (reserveRotateFour R P - total (R ∘ z.1))
      (orderedTripleCoordinateOrientation b (z.2.1.1 * vacancyFrameHalfTurn) z.2)) =
    R ∘ occupationSlotEquiv 1 n Space3 (z.1, orderedTripleAt b (P - total z.1) z.2)
  rw [reserveRotateFour_residual]
  have h : orderedTripleAt b (reserveRotateFour R (P - total z.1))
      (orderedTripleCoordinateOrientation b (z.2.1.1 * vacancyFrameHalfTurn) z.2) =
      R ∘ orderedTripleAt b (P - total z.1) z.2 := by
    unfold orderedTripleAt
    rw [orderedTripleChart_reverse, reserve_mass_rotate]
    exact shellAt_rotate R _ _ _
  rw [h, occupationSlotEquiv_comp]

end QG.Scalar.Scattering.AnnularFrame
