import QG.Scalar.Integration.LocalTests.RegisteredNearby
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProduct

/-! The nearby mask on the first block of a labelled position tuple. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private delayToShellEquiv from QG.Scalar.Scattering.Delay.DelaySectorFourier

set_option autoImplicit false

/-- Append the two labelled position tuples in active-first order. -/
def positionAppend (p q : ℕ) : Position p × Position q ≃ᵐ Position (p + q) :=
  ((delayToShellEquiv p).prodCongr (delayToShellEquiv q)).trans
    ((trialAnnularAppend p q).trans (delayToShellEquiv (p + q)).symm)

theorem positionAppend_preserving (p q : ℕ) :
    MeasurePreserving (positionAppend p q) ((volume : Measure (Position p)).prod volume) volume := by
  have hAppend : MeasurePreserving (trialAnnularAppend p q) volume volume := by
    convert fin_append_volume_preserving (V := Space3) p q using 1
    funext y
    exact trialAnnularAppend_apply p q y
  exact ((toShell_preserving p).prod (toShell_preserving q)).trans
    (hAppend.trans ((toShell_preserving (p + q)).symm (delayToShellEquiv (p + q))))

theorem positionAppend_shell {p q : ℕ} (z : Position p) (w : Position q) :
    toShell (positionAppend p q (z, w)) = Fin.append (toShell z) (toShell w) := by
  change delayToShellEquiv (p + q)
    ((delayToShellEquiv (p + q)).symm (trialAnnularAppend p q (toShell z, toShell w))) = _
  rw [MeasurableEquiv.apply_symm_apply, trialAnnularAppend_apply]

private def pairCast (p q : ℕ) : Fin p × Fin p ↪ Fin (p + q) × Fin (p + q) :=
  (Fin.castAddEmb q).prodMap (Fin.castAddEmb q)

private theorem mem_nearbyPairs {n : ℕ} {A : Finset (Fin n)} {u : Fin n × Fin n} :
    u ∈ nearbyPairs A ↔ u.1 < u.2 ∧ u.1 ∈ A ∧ u.2 ∈ A := by
  simp [nearbyPairs]

private theorem nearbyPairs_cast {p q : ℕ} (A : Finset (Fin p)) :
    nearbyPairs (A.map (Fin.castAddEmb q)) = (nearbyPairs A).map (pairCast p q) := by
  ext u
  constructor
  · intro h
    obtain ⟨hOrd, hLeft, hRight⟩ := mem_nearbyPairs.mp h
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hLeft
    obtain ⟨j, hj, hf⟩ := Finset.mem_map.mp hRight
    have hPair : pairCast p q (i, j) = u := Prod.ext he hf
    rw [← hPair] at hOrd
    exact Finset.mem_map.mpr ⟨(i, j), mem_nearbyPairs.mpr ⟨hOrd, hi, hj⟩, hPair⟩
  · intro h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hOrd, hi, hj⟩ := mem_nearbyPairs.mp hij
    exact mem_nearbyPairs.mpr
      ⟨hOrd, Finset.mem_map.mpr ⟨i, hi, rfl⟩, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩

private theorem nearbyCluster_append (c : Constants) (g : Bump) (D : ℝ) {p q : ℕ}
    (A : Finset (Fin p)) (z : Position p) (w : Position q) :
    nearbyCluster c g D (A.map (Fin.castAddEmb q)) (positionAppend p q (z, w)) =
      nearbyCluster c g D A z := by
  have hLeg (i : Fin p) :
      positionLeg (positionAppend p q (z, w)) (i.castAdd q) = positionLeg z i := by
    change toShell (positionAppend p q (z, w)) (i.castAdd q) = toShell z i
    rw [positionAppend_shell, Fin.append_left]
  simp only [nearbyCluster, nearbyPairs_cast, Finset.prod_map]
  apply Finset.prod_congr rfl
  rintro ⟨i, j⟩ _
  change delayPairWeight c g D (i.castAdd q, j.castAdd q) (positionAppend p q (z, w)) =
    delayPairWeight c g D (i, j) z
  simp only [delayPairWeight, hLeg]

/-- Appending spectators leaves the nearby weight on the annular slot
pattern equal to the nearby weight of the active tuple alone. -/
theorem nearbyWeight_append (c : Constants) (g : Bump) (D : ℝ) {p q : ℕ}
    (z : Position p) (w : Position q) :
    nearbyWeight c g D (trialAnnularPattern p q) (positionAppend p q (z, w)) =
      nearbyWeight c g D Finset.univ z := by
  simp only [nearbyWeight, trialAnnularPattern, Finset.powersetCard_map, Finset.prod_map]
  apply congrArg (fun x : ℝ => 1 - x)
  apply Finset.prod_congr rfl
  intro A _
  exact congrArg (fun x : ℝ => 1 - x) (nearbyCluster_append c g D A z w)

end QG.Scalar.Integration.RegisteredNearby
