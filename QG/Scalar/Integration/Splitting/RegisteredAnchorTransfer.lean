import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicTransfer
import QG.Scalar.Integration.Splitting.RegisteredOuterBands

/-! Signed laboratory energy transfer for the three occupied anchor colours. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_fixed_inverse outer_projection_commutes_inverse
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicTransfer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The physical energy interval for the anchor of index `3*i+k`. -/
def anchorInterval (c : Constants) (k i : ℕ) : Set ℝ :=
  Ioo (9/20 * (c.mass * r (3*i+k))) (11/5 * (c.mass * r (3*i+k)))

theorem anchorInterval_measurable (c : Constants) (k i : ℕ) :
    MeasurableSet (anchorInterval c k i) :=
  measurableSet_Ioo

theorem anchorInterval_disjoint (c : Constants) (k : ℕ) :
    Pairwise (fun i j => Disjoint (anchorInterval c k i) (anchorInterval c k j)) := by
  have ordered {i j : ℕ} (hij : i < j) :
      Disjoint (anchorInterval c k i) (anchorInterval c k j) := by
    refine Set.disjoint_left.mpr (fun e hi hj => ?_)
    have hPow : (2 : ℝ) ^ (3*i+k+3) ≤ (2 : ℝ) ^ (3*j+k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hStep : r (3*i+k) * 8 ≤ r (3*j+k) := by
      simpa only [r, pow_add (2 : ℝ) (3*i+k) 3, show (2 : ℝ)^3 = 8 by norm_num] using hPow
    have hMass := mul_le_mul_of_nonneg_left hStep (mass_pos c).le
    have hPos : 0 < c.mass * r (3*i+k) := mul_pos (mass_pos c) (by unfold r; positivity)
    have hUpper : e < 11/5 * (c.mass * r (3*i+k)) := hi.2
    have hLower : 9/20 * (c.mass * r (3*j+k)) < e := hj.1
    nlinarith only [hMass, hPos, hUpper, hLower]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

private theorem anchorInterval_ratio (c : Constants) (k i : ℕ) {d : ℝ}
    (hHit : (anchorInterval c k i ∩ Iic d).Nonempty) :
    anchorInterval c k i ⊆ Iic (5*d) := by
  obtain ⟨e, he, hed⟩ := hHit
  intro u hu
  have hLower : 9/20 * (c.mass * r (3*i+k)) < e := he.1
  have hUpper : u < 11/5 * (c.mass * r (3*i+k)) := hu.2
  have hPos : 0 < c.mass * r (3*i+k) := mul_pos (mass_pos c) (by unfold r; positivity)
  change e ≤ d at hed
  change u ≤ 5*d
  linarith only [hLower, hUpper, hPos, hed]

private theorem anchor_colour_transfer {c : Constants} {k : ℕ}
    (U : Unitary completedHilbert completedHilbert)
    (hOff : ∀ v, U ((base c).F.energy.P (⋃ i, anchorInterval c k i)ᶜ v) =
      (base c).F.energy.P (⋃ i, anchorInterval c k i)ᶜ v)
    (hComm : ∀ i v, (base c).F.energy.P (anchorInterval c k i) (U v) =
      U ((base c).F.energy.P (anchorInterval c k i) v))
    {d : ℝ} (hd : 0 < d) {v : completedHilbert.E} (hv : boundedEnergy (base c) d v) :
    boundedEnergy (base c) (5*d) (U v) ∧ boundedEnergy (base c) (5*d) (U.symm v) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let J := anchorInterval c k
  let D := ⋃ i, J i
  let I : ℕ → Set ℝ
    | 0 => Dᶜ
    | i+1 => J i
  have hJ := anchorInterval_measurable c k
  have hJd := anchorInterval_disjoint c k
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  have hI (i : ℕ) : MeasurableSet (I i) := by
    cases i with
    | zero => exact hD.compl
    | succ i => exact hJ i
  have hId : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ he hj => he (subset_iUnion J j hj))
    · exact Set.disjoint_left.mpr (fun _ hi he => he (subset_iUnion J i hi))
    · exact hJd (fun hij => h (congrArg Nat.succ hij))
  have hCover : (⋃ i, I i) = univ := by
    refine Set.eq_univ_iff_forall.mpr (fun e => ?_)
    by_cases he : e ∈ D
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨i+1, hi⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩
  have hComplement (w : completedHilbert.E) : E.P Dᶜ (U w) = U (E.P Dᶜ w) := by
    have hUnion : E.P D (U w) = U (E.P D w) :=
      (E.add J hJ hJd (U w)).unique (((E.add J hJ hJd w).mapL
        U.toContinuousLinearEquiv.toContinuousLinearMap).congr_fun (fun j => hComm j w))
    apply add_left_cancel (a := U (E.P D w))
    calc
      _ = E.P D (U w) + E.P Dᶜ (U w) :=
        congrArg (fun y => y + E.P Dᶜ (U w)) hUnion.symm
      _ = U w := outer_projection_compl E hD (U w)
      _ = _ := by rw [← map_add, outer_projection_compl E hD]
  have hAll (i : ℕ) (w : completedHilbert.E) : E.P (I i) (U w) = U (E.P (I i) w) := by
    cases i with
    | zero => exact hComplement w
    | succ i => exact hComm i w
  have transfer (V : Unitary completedHilbert completedHilbert)
      (hInit : ∀ w, V (E.P (I 0) w) = E.P (I 0) w)
      (hDiag : ∀ i w, E.P (I i) (V w) = V (E.P (I i) w)) :
      boundedEnergy (base c) (5*d) (V v) := by
    apply rareReturn_outer_diagonal_transfer E I hI hId hCover (by norm_num) _ V hInit hDiag hd hv
    rintro (_ | i) hi e he
    · exact (hi rfl).elim
    · exact anchorInterval_ratio c k i he
  exact ⟨transfer U hOff hAll,
    transfer U.symm (fun w => outer_fixed_inverse U (hOff w))
      (fun i => outer_projection_commutes_inverse E (I i) U (hAll i))⟩

/-- The three anchor colours increase a positive laboratory energy ceiling
by a factor of at most `5^3`, both for the installed product and its inverse. -/
theorem anchor_transfer {c : Constants} (X : ℕ → Unitary completedHilbert completedHilbert)
    (hOff : ∀ k < 3, ∀ v, X k ((base c).F.energy.P (⋃ i, anchorInterval c k i)ᶜ v) =
      (base c).F.energy.P (⋃ i, anchorInterval c k i)ᶜ v)
    (hComm : ∀ k < 3, ∀ i v, (base c).F.energy.P (anchorInterval c k i) (X k v) =
      X k ((base c).F.energy.P (anchorInterval c k i) v)) :
    let U := ((X 0).trans (X 1)).trans (X 2)
    ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (125*d) (U v) ∧ boundedEnergy (base c) (125*d) (U.symm v) := by
  intro U d hd v hv
  have transfer (k : ℕ) (hk : k < 3) {e : ℝ} (he : 0 < e)
      {w : completedHilbert.E} (hw : boundedEnergy (base c) e w) :=
    anchor_colour_transfer (X k) (hOff k hk) (hComm k hk) he hw
  have hd₁ : 0 < 5*d := by positivity
  have hd₂ : 0 < 5*(5*d) := by positivity
  have hPrice : 5*(5*(5*d)) = 125*d := by ring
  constructor
  · have h₀ := (transfer 0 (by decide) hd hv).1
    have h₁ := (transfer 1 (by decide) hd₁ h₀).1
    have h₂ := (transfer 2 (by decide) hd₂ h₁).1
    change boundedEnergy (base c) (125*d) (X 2 (X 1 (X 0 v)))
    simpa only [hPrice] using h₂
  · have h₂ := (transfer 2 (by decide) hd hv).2
    have h₁ := (transfer 1 (by decide) hd₁ h₂).2
    have h₀ := (transfer 0 (by decide) hd₂ h₁).2
    change boundedEnergy (base c) (125*d) ((X 0).symm ((X 1).symm ((X 2).symm v)))
    simpa only [hPrice] using h₀

end QG.Scalar.Integration.RegisteredSplitting
