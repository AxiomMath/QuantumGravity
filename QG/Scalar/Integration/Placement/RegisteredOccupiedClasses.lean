import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! Carrier sandwiches for direct sums of occupied actions and their products. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Canonical.CellRegion (shellSetProjection_charge)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_spectral_projection_mul from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The occupied projection reduces every physical energy event. -/
theorem occupiedProjection_commutes_energy (c : Constants) (W : Windows) (Ec : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let P : Op (base c).H := occupiedProjection c W Ec
    Commute P ((base c).F.energy.P A) := by
  intro P
  rw [(base c).F.totalEnergy A hA]
  exact shellSetProjection_charge (base c) _ _ _ (measurable_fst hA)

private theorem energy_partition_defect_hasSum {H : Hilbert} (E : Spectrum H)
    (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j))
    (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j)) (U : Unitary H H)
    (hOff : ∀ v, U (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) (v : H.E) :
    let D := unitaryOp U - 1
    HasSum (fun j => D (E.P (J j) v)) (D v) := by
  intro D
  let S := ⋃ j, J j
  have hZero : D (E.P Sᶜ v) = 0 := by
    change U (E.P Sᶜ v) - E.P Sᶜ v = 0
    rw [hOff, sub_self]
  have hTotal := congrArg D (outer_projection_compl E (MeasurableSet.iUnion hJ) v)
  rw [map_add, hZero, add_zero] at hTotal
  exact hTotal ▸ (E.add J hJ hDisjoint v).mapL D

/-- A unitary given by occupied row actions has its displacement
sandwiched by the common occupied projection. -/
theorem occupiedProjection_sandwich_partition (c : Constants) (W : Windows) (Ec : ℝ)
    (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j))
    (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (U : Unitary completedHilbert completedHilbert) (X : ℕ → Unitary completedHilbert completedHilbert)
    (hOff : ∀ v, U ((base c).F.energy.P (⋃ j, J j)ᶜ v) = (base c).F.energy.P (⋃ j, J j)ᶜ v)
    (hOn : ∀ j v, U ((base c).F.energy.P (J j) v) = X j ((base c).F.energy.P (J j) v))
    (hLocal : let P := occupiedProjection c W Ec
      ∀ j v, X j v - v = P (X j (P v) - P v)) :
    let P := occupiedProjection c W Ec
    ∀ v, U v - v = P (U (P v) - P v) := by
  intro P v
  let E : Spectrum completedHilbert := (base c).F.energy
  let D : Op completedHilbert := unitaryOp U - 1
  have hTerm (j : ℕ) : D (E.P (J j) v) = P (D (E.P (J j) (P v))) := by
    have hComm : P (E.P (J j) v) = E.P (J j) (P v) :=
      DFunLike.congr_fun (occupiedProjection_commutes_energy c W Ec (hJ j)).eq v
    change U (E.P (J j) v) - E.P (J j) v = P (U (E.P (J j) (P v)) - E.P (J j) (P v))
    have hRead (w : completedHilbert.E) : U (E.P (J j) w) = X j (E.P (J j) w) := hOn j w
    rw [hRead v, hRead (P v), ← hComm]
    exact hLocal j _
  have hSum := energy_partition_defect_hasSum E J hJ hDisjoint U hOff v
  have hMapped := (energy_partition_defect_hasSum E J hJ hDisjoint U hOff (P v)).mapL P
  exact hSum.unique (hMapped.congr_fun hTerm)

/-- The occupied sandwich law is closed under composing two factors
on the same occupied carrier. -/
theorem occupiedProjection_sandwich_trans {c : Constants} {W : Windows} {Ec : ℝ}
    {U V : Unitary completedHilbert completedHilbert}
    (hU : let P := occupiedProjection c W Ec
      ∀ v, U v - v = P (U (P v) - P v))
    (hV : let P := occupiedProjection c W Ec
      ∀ v, V v - v = P (V (P v) - P v)) :
    let P := occupiedProjection c W Ec
    ∀ v, (U.trans V) v - v = P ((U.trans V) (P v) - P v) := by
  intro P v
  have hIdem (w : completedHilbert.E) : P (P w) = P w :=
    DFunLike.congr_fun (occupiedProjection_project c W Ec).2 w
  have hComm : P (U v) = U (P v) := by
    apply sub_left_injective (b := P v)
    calc
      P (U v) - P v = P (U v - v) := (map_sub P _ _).symm
      _ = P (P (U (P v) - P v)) := congrArg P (hU v)
      _ = P (U (P v) - P v) := hIdem _
      _ = U (P v) - P v := by
        have hRead : U (P v) - P v = P (U (P (P v)) - P (P v)) := hU (P v)
        rw [hIdem] at hRead
        exact hRead.symm
  change V (U v) - v = P (V (U (P v)) - P v)
  calc
    _ = (V (U v) - U v) + (U v - v) := (sub_add_sub_cancel _ _ _).symm
    _ = P (V (P (U v)) - P (U v)) + P (U (P v) - P v) := by rw [hV (U v), hU v]
    _ = _ := by rw [hComm, ← map_add, sub_add_sub_cancel]

/-- An installed unitary reduces each energy interval when the
corresponding local unitary reduces that interval. -/
theorem unitary_reduces_energy_partition {H : Hilbert} (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (U : Unitary H H) (X : ℕ → Unitary H H)
    (hOff : ∀ v, U (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v)
    (hOn : ∀ j v, U (E.P (J j) v) = X j (E.P (J j) v))
    (hReduce : ∀ j v, E.P (J j) (X j v) = X j (E.P (J j) v)) :
    ∀ j v, E.P (J j) (U v) = U (E.P (J j) v) := by
  let D : Op H := unitaryOp U - 1
  let Q (j : ℕ) := E.P (J j)
  have hMul (i j : ℕ) (v : H.E) : Q i (Q j v) = if i = j then Q j v else 0 := by
    have h := DFunLike.congr_fun (outer_spectral_projection_mul E J hJ hDisjoint i j) v
    change (E.P (J i) * E.P (J j)) v = _
    by_cases he : i = j
    · simpa only [ite_eq_left he, Q] using h
    · simpa only [ite_eq_right he, zero_apply] using h
  intro i v
  have hTerm (j : ℕ) : Q i (D (Q j v)) = if j = i then D (Q i v) else 0 := by
    have hIn : Q j (D (Q j v)) = D (Q j v) := by
      change Q j (U (Q j v) - Q j v) = U (Q j v) - Q j v
      have hRead : U (Q j v) = X j (Q j v) := hOn j v
      have hRow : Q j (X j (Q j v)) = X j (Q j (Q j v)) := hReduce j _
      rw [hRead, map_sub, hRow, hMul j j, ite_eq_left rfl]
    by_cases he : j = i
    · subst j
      simpa only [ite_true] using hIn
    · rw [ite_eq_right he, ← hIn, hMul, ite_eq_right (Ne.symm he)]
  have hMapped := (energy_partition_defect_hasSum E J hJ hDisjoint U hOff v).mapL (Q i)
  have hDiff : Q i (D v) = D (Q i v) :=
    hMapped.unique ((hasSum_ite_eq i (D (Q i v))).congr_fun hTerm)
  change Q i (U v - v) = U (Q i v) - Q i v at hDiff
  rw [map_sub] at hDiff
  exact sub_left_inj.mp hDiff

end QG.Scalar.Integration.RegisteredSplitting
