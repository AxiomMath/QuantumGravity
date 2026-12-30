import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPaired

/-! A measured compact mixed row between actual soft–hard count
columns, including both spectator transfer multipliers. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private exists_trialPattern_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
open private collisionFubini_adjoint from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredAdjoint
open private trialBlockPerm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private permModes permModes_preserving from QG.Boson.Removal

private def collisionOrderedHardPattern {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n) :=
  ((trialAnnularPattern (n-I.card) I.card).map
    (finCongr (Nat.sub_add_cancel (Finset.card_le_univ I |>.trans_eq (Fintype.card_fin n)))).toEmbedding)ᶜ

private theorem collisionOrderedHardPattern_card {n : ℕ} (I : Finset (Fin n)) :
    (collisionOrderedHardPattern I).card = I.card := by
  have hI := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  simp only [collisionOrderedHardPattern, Finset.card_compl, Fintype.card_fin, Finset.card_map,
    card_trialAnnularPattern]
  omega

private def collisionOrderedPermutation {n : ℕ} (I : Finset (Fin n)) :
    Equiv.Perm (Fin n) :=
  (exists_trialPattern_perm (collisionOrderedHardPattern I) I (collisionOrderedHardPattern_card I)).choose

private theorem collisionOrderedPermutation_hard {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    collisionOrderedPermutation I j ∈ I ↔ j ∈ collisionOrderedHardPattern I := by
  have h := (exists_trialPattern_perm (collisionOrderedHardPattern I) I
    (collisionOrderedHardPattern_card I)).choose_spec
  change (collisionOrderedHardPattern I).map (collisionOrderedPermutation I).toEmbedding = I at h
  constructor
  · intro hj
    have hm : collisionOrderedPermutation I j ∈
        (collisionOrderedHardPattern I).map (collisionOrderedPermutation I).toEmbedding := by
      rwa [h]
    obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hm
    have hkj : k = j := (collisionOrderedPermutation I).injective he
    exact hkj ▸ hk
  · intro hj
    have hm : collisionOrderedPermutation I j ∈
        (collisionOrderedHardPattern I).map (collisionOrderedPermutation I).toEmbedding :=
      Finset.mem_map.mpr ⟨j, hj, rfl⟩
    rwa [h] at hm

private def collisionModesCast {n m : ℕ} (h : n = m) : Lp ℂ 2 (dm n) ≃ₗᵢ[ℂ] Lp ℂ 2 (dm m) := by
  subst m
  exact LinearIsometryEquiv.refl ℂ _

private theorem collisionOrderedLength {n : ℕ} (I : Finset (Fin n)) (l : ℕ) :
    n-I.card+(l+I.card) = n+l := by
  have hI := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  omega

private def collisionOrderedModes {n : ℕ} (I : Finset (Fin n)) (l : ℕ) :
    Lp ℂ 2 (dm (n-I.card+(l+I.card))) ≃ₗᵢ[ℂ] Lp ℂ 2 (dm (n+l)) :=
  let e := trialBlockPerm (collisionOrderedPermutation I) (Equiv.refl (Fin l))
  (collisionModesCast (collisionOrderedLength I l)).trans
    (trialLpReindex (permModes e) (permModes_preserving e))

namespace MixedCollisionRow

variable {j : ℕ} (A : MixedCollisionRow j)

private def hardCoefficient : ℝ :=
  Real.sqrt (((A.inputHard.card+A.l).choose A.inputHard.card : ℝ) *
    ((A.outputHard.card+A.l).choose A.outputHard.card : ℝ))

private def middle (c : Constants) :
    HardSpectatorL2 (A.n+1) A.l →L[ℂ] HardSpectatorL2 (A.m+1) A.l :=
  hardSpectatorCartesianRow c A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support

private def ambientSeparated (c : Constants) (r : ℝ) :
    Lp ℂ 2 (dm ((A.n+2)+A.l)) →L[ℂ] Lp ℂ 2 (dm ((A.m+2)+A.l)) :=
  (A.hardCoefficient : ℂ) • (hardMixedSeparatedProduct A.outputHard r).comp
    ((A.middle c).comp (hardMixedSeparatedProduct A.inputHard r))

/-- The original separated Cartesian coefficient with the hard
positions moved after the active soft positions on both lists.
The hard-spectator positions retain their order. -/
def separatedOrdered (c : Constants) (r : ℝ) :
    Lp ℂ 2 (dm ((A.n+2)-A.inputHard.card+(A.l+A.inputHard.card))) →L[ℂ]
      Lp ℂ 2 (dm ((A.m+2)-A.outputHard.card+(A.l+A.outputHard.card))) :=
  (collisionOrderedModes A.outputHard A.l).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A.ambientSeparated c r).comp (collisionOrderedModes A.inputHard A.l).toLinearIsometry.toContinuousLinearMap)

private theorem middle_norm (c : Constants) :
    ‖A.middle c‖ ≤ Real.sqrt (Fintype.card (Spins (A.m+2))) *
      (Fintype.card (Spins (A.n+2)) * Real.sqrt (spatialTrialRowPrice (A.m+1) A.n A.radius A.bound)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let R := spatialTrialActiveSpinRow c (dm A.l) A.energy_measurable A.radius_nonneg
    A.kernel_measurable A.kernel_bound A.kernel_support 0
  change ‖(hardSpectatorCarrier (A.m+2) A.l).symm (R (hardSpectatorCarrier (A.n+2) A.l u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (R.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (spatialTrialActiveSpinRow_norm_le c (dm A.l)
    A.energy_measurable A.radius_nonneg A.kernel_measurable A.kernel_bound A.kernel_support 0)
    (norm_nonneg _)

private theorem ambientSeparated_norm (c : Constants) (r : ℝ) :
    ‖A.ambientSeparated c r‖ ≤ A.price := by
  let K := (1 + ∫ q, ‖hardSpectatorAngularEta q‖)^A.l
  let P := hardMixedSeparatedProduct (l := A.l) A.inputHard r
  let Q := hardMixedSeparatedProduct (l := A.l) A.outputHard r
  have hQ : ‖Q‖ ≤ K := hardMixedSeparatedProduct_norm A.outputHard r
  have hP : ‖P‖ ≤ K := hardMixedSeparatedProduct_norm A.inputHard r
  have hK : 0 ≤ K := (norm_nonneg _).trans hP
  have h := (Q.opNorm_comp_le ((A.middle c).comp P)).trans (mul_le_mul_of_nonneg_left
    ((A.middle c).opNorm_comp_le P) (norm_nonneg _))
  have hC : 0 ≤ A.hardCoefficient := Real.sqrt_nonneg _
  change ‖(A.hardCoefficient : ℂ) • Q.comp ((A.middle c).comp P)‖ ≤ A.price
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  unfold price
  rw [pow_add]
  change A.hardCoefficient * ‖Q.comp ((A.middle c).comp P)‖ ≤
    A.hardCoefficient * ((K*K) * _)
  apply mul_le_mul_of_nonneg_left _ hC
  refine h.trans ?_
  calc
    _ ≤ K * (‖A.middle c‖ * K) := by gcongr
    _ = (K*K) * ‖A.middle c‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (A.middle_norm c) (mul_nonneg hK hK)

theorem separatedOrdered_norm (c : Constants) (r : ℝ) : ‖A.separatedOrdered c r‖ ≤ A.price := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold price; positivity)
  intro v
  change ‖(collisionOrderedModes A.outputHard A.l).symm
    (A.ambientSeparated c r (collisionOrderedModes A.inputHard A.l v))‖ ≤ A.price * ‖v‖
  rw [LinearIsometryEquiv.norm_map, ← (collisionOrderedModes A.inputHard A.l).norm_map v]
  exact (A.ambientSeparated c r).le_of_opNorm_le (A.ambientSeparated_norm c r) _

/-- The full Fock row with the two independently shifted physical
occupations, with the original separated Cartesian coefficient on
every sector. -/
def separatedCountRow {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    {V : Set Space3} (hV : MeasurableSet V) {h r B : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B) : Op H :=
  movingOrderedWait_collisionOfMeasuredRow F hV hSoft ((A.m+2)-A.outputHard.card)
    ((A.n+2)-A.inputHard.card) A.outputHard.card A.inputHard.card A.l
    (A.separatedOrdered c r) hr hB

theorem separatedCountRow_norm {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    {V : Set Space3} (hV : MeasurableSet V) {h r B : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B) :
    ‖A.separatedCountRow F hV hSoft hr hB‖ ≤ trialAnnularRowPrice B
      ((A.m+2)-A.outputHard.card) ((A.n+2)-A.inputHard.card) A.price := by
  refine (movingOrderedWait_collisionOfMeasuredRow_norm F hV hSoft _ _ _ _ _
    (A.separatedOrdered c r) hr hB).trans ?_
  exact mul_le_mul_of_nonneg_left (A.separatedOrdered_norm c r) (Real.sqrt_nonneg _)

private theorem middle_reverse (c : Constants) : (A.middle c).adjoint = A.reverse.middle c :=
  hardSpectatorCartesianRow_adjoint c A.energy_measurable A.radius_nonneg A.kernel_measurable
    A.kernel_bound A.kernel_support A.reverse.kernel_measurable A.reverse.kernel_bound
    A.reverse.kernel_support

private theorem hardCoefficient_reverse : A.reverse.hardCoefficient = A.hardCoefficient := by
  simp only [hardCoefficient, reverse, mul_comm]

set_option maxHeartbeats 850000 in
private theorem ambientSeparated_reverse (c : Constants) (r : ℝ) :
    (A.ambientSeparated c r).adjoint = A.reverse.ambientSeparated c r := by
  let P := hardMixedSeparatedProduct (l := A.l) A.inputHard r
  let Q := hardMixedSeparatedProduct (l := A.l) A.outputHard r
  have ho : Q.adjoint = Q := (hardMixedSeparatedProduct_selfAdjoint (l := A.l) A.outputHard r).adjoint_eq
  have hi : P.adjoint = P := (hardMixedSeparatedProduct_selfAdjoint (l := A.l) A.inputHard r).adjoint_eq
  change ((A.hardCoefficient : ℂ) • Q.comp ((A.middle c).comp P)).adjoint =
    (A.reverse.hardCoefficient : ℂ) • P.comp ((A.reverse.middle c).comp Q)
  simp only [map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp,
    hi, ho, A.middle_reverse c, A.hardCoefficient_reverse]
  rfl

theorem separatedOrdered_reverse (c : Constants) (r : ℝ) :
    (A.separatedOrdered c r).adjoint = A.reverse.separatedOrdered c r := by
  let J := collisionOrderedModes A.inputHard A.l
  let K := collisionOrderedModes A.outputHard A.l
  change (K.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A.ambientSeparated c r).comp J.toLinearIsometry.toContinuousLinearMap)).adjoint =
      J.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((A.reverse.ambientSeparated c r).comp K.toLinearIsometry.toContinuousLinearMap)
  rw [collisionFubini_adjoint J K, A.ambientSeparated_reverse c r]
  rfl

theorem separatedCountRow_reverse {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    {V : Set Space3} (hV : MeasurableSet V) {h r B : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B) :
    (A.separatedCountRow F hV hSoft hr hB).adjoint =
      A.reverse.separatedCountRow F hV hSoft hr hB := by
  unfold separatedCountRow
  rw [movingOrderedWait_collisionOfMeasuredRow_adjoint, A.separatedOrdered_reverse c r]
  rfl

end MixedCollisionRow

variable {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
  {V : Set Space3} (hV : MeasurableSet V) {h r B : ℝ}
  (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B)
  {ι : Type*} {j : ℕ} (s : Finset ι) (A : ι → MixedCollisionRow j)

/-- Each orientation retains the measured kernel, both separated
position multipliers and the physical divided-ladder coefficient. -/
def movingOrderedWait_separatedCollisionSum : Op H :=
  ∑ e ∈ s, (A e).separatedCountRow F hV hSoft hr hB

/-- Pair the literal finite row list with its conjugate orientations. -/
def movingOrderedWait_separatedCollisionPaired : Op H :=
  movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s A +
    movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s (fun e => (A e).reverse)

theorem movingOrderedWait_separatedCollisionSum_adjoint :
    (movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s A).adjoint =
      movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s (fun e => (A e).reverse) := by
  change star (movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s A) = _
  simp only [movingOrderedWait_separatedCollisionSum, star_sum]
  exact Finset.sum_congr rfl fun e _ => (A e).separatedCountRow_reverse F hV hSoft hr hB

theorem movingOrderedWait_separatedCollisionPaired_selfAdjoint :
    IsSelfAdjoint (movingOrderedWait_separatedCollisionPaired F hV hSoft hr hB s A) := by
  have he := movingOrderedWait_separatedCollisionSum_adjoint F hV hSoft hr hB s A
  change star (movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s A) = _ at he
  change star (movingOrderedWait_separatedCollisionPaired F hV hSoft hr hB s A) = _
  simp only [movingOrderedWait_separatedCollisionPaired, ← he, star_add, star_star, add_comm]

theorem movingOrderedWait_separatedCollisionSum_norm :
    ‖movingOrderedWait_separatedCollisionSum F hV hSoft hr hB s A‖ ≤
      ∑ e ∈ s, trialAnnularRowPrice B ((A e).m+2-(A e).outputHard.card)
        ((A e).n+2-(A e).inputHard.card) (A e).price :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (A e).separatedCountRow_norm F hV hSoft hr hB)

end QG.Scalar.Fields
