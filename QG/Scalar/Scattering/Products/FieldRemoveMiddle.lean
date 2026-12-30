import QG.Scalar.Scattering.Products.FieldRemove
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

/-! Identification of the unprofiled middle ladder on the finite count domain. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition Oscillator

open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private config_total from QG.Boson.Removal.Extension
open private fieldRemove_coherent fieldRemove_count_sum from QG.Scalar.Scattering.Products.FieldRemove
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupation_outside_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

variable {H : Hilbert} (S : Sectors H)

private theorem fieldRemove_block_zero {r m : ℕ} (hm : r < 1+m)
    {f : Amp} (hf : Amplitude f) {v : H.E} (hv : v ∈ orderedLow S r) :
    relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf 0) v = 0 := by
  rw [← relativeEntry_countAnnihilation_input S m (relativeEntry_countProbe_memLp hf 0) v]
  change relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf 0)
    (orderedCount S (1+m) v) = 0
  rw [hv (1+m) hm, map_zero]

private theorem fieldRemove_project (R m : ℕ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    orderedCount S m (fieldRemove S R hf v) =
      if m ≤ R then relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf 0) v
        else 0 := by
  let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf 0)
  have h : (orderedCount S m).comp (fieldRemove S R hf) = if m ≤ R then A else 0 := by
    apply onTotal (config_total S)
    intro g
    rw [ContinuousLinearMap.comp_apply, fieldRemove_coherent S R hf (config_valid g),
      map_smul, fieldRemove_count_sum]
    by_cases hm : m ≤ R
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact (relativeEntry_wickAnnihilation_coherent S m hf (config_valid g)).symm
    · rw [ite_eq_right hm, ite_eq_right hm, smul_zero, zero_apply]
  simpa only [ContinuousLinearMap.comp_apply, apply_ite (fun T : Op H => T v), zero_apply, A] using
    DFunLike.congr_fun h v

/-- Physical removal lowers the occupation bound by one, for every cutoff. -/
theorem fieldRemove_low_pred (R : ℕ) {f : Amp} (hf : Amplitude f)
    {r : ℕ} {v : H.E} (hv : v ∈ orderedLow S r) :
    fieldRemove S R hf v ∈ orderedLow S (r-1) := by
  intro m hm
  rw [fieldRemove_project S R m hf]
  split_ifs
  · exact fieldRemove_block_zero S (by omega : r < 1+m) hf hv
  · rfl

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- On total counts through the cap, the unprofiled middle creator is the
adjoint of physical removal. -/
theorem fieldRemove_middle (R : ℕ) (j : Fin d) {v : H.E} (hv : v ∈ orderedLow S R) :
    relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) R j (fun _ => 1) v =
      (fieldRemove S R (he j)).adjoint v := by
  let T := relativeEntry_wickOccupationColumns S e he ho
  let C := relativeEntry_countMiddle T R j (fun _ => 1)
  calc
    C v = ∑ m ∈ Finset.range (R+1), C (orderedCount S m v) := by
      rw [← map_sum, orderedLow_sum S hv]
    _ = (fieldRemove S R (he j)).adjoint v := by
      rw [fieldRemove, map_sum, sum_apply]
      apply Finset.sum_congr rfl
      intro m hm
      exact DFunLike.congr_fun (relativeEntry_wickOccupation_uncutCreator S e he ho m R
        (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) j) v

private theorem fieldRemoveMiddle_column_pair_zero (R : ℕ) {v : H.E} (hv : v ∈ orderedLow S R)
    (a : Occupation d) (ha : R < level a) (w : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    ⟪(relativeEntry_wickOccupationColumns S e he ho).V a w, v⟫_ℂ = 0 := by
  conv_lhs => rw [← orderedLow_sum S hv]
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint,
    show orderedCount S m ((relativeEntry_wickOccupationColumns S e he ho).V a w) = 0 from
      wickOccupation_outside_sector S e he ho m a (hm'.trans_lt ha) w, inner_zero_left]

private theorem fieldRemoveMiddle_adjoint_cap {R K : ℕ} (hRK : R ≤ K) (j : Fin d)
    {v : H.E} (hv : v ∈ orderedLow S R) :
    (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) R j
      (fun _ => 1)).adjoint v =
        (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) K j
          (fun _ => 1)).adjoint v := by
  let T := relativeEntry_wickOccupationColumns S e he ho
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  simp only [relativeEntry_countMiddle, sum_apply, sum_inner]
  apply Finset.sum_subset
  · intro a ha
    exact (mem_countMiddleOccupations K a).mpr
      (((mem_countMiddleOccupations R a).mp ha).trans hRK)
  · intro a _ ha
    have h : R < level (a + step j) := by
      have ha' := Nat.lt_of_not_ge (mt (mem_countMiddleOccupations R a).mpr ha)
      rw [level_add_step]
      exact ha'.trans (Nat.lt_succ_self _)
    rw [smul_apply, inner_smul_left, ContinuousLinearMap.comp_apply]
    have hp : ⟪countMiddleEmbedding T (a + step j) ((countMiddleEmbedding T a).adjoint z), v⟫_ℂ = 0 :=
      fieldRemoveMiddle_column_pair_zero S e he ho R hv (a + step j) h _
    rw [hp, mul_zero]

/-- The adjoint of the unprofiled middle creator agrees with physical
removal on every vector whose total count lies within the cap. -/
theorem fieldRemove_middle_adjoint (R : ℕ) (j : Fin d) {v : H.E} (hv : v ∈ orderedLow S R) :
    (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) R j
      (fun _ => 1)).adjoint v = fieldRemove S R (he j) v := by
  let T := relativeEntry_wickOccupationColumns S e he ho
  let C (K : ℕ) := relativeEntry_countMiddle T K j (fun _ => 1)
  change (C R).adjoint v = fieldRemove S R (he j) v
  have hProj (m : ℕ) : orderedCount S m ((C R).adjoint v) =
      orderedCount S m (fieldRemove S R (he j) v) := by
    let K := max R m
    have hK : m ≤ K := le_max_right _ _
    have heq := congrArg ContinuousLinearMap.adjoint
      (relativeEntry_wickOccupation_uncutCreator S e he ho m K hK j)
    change ((C K).comp (orderedCount S m)).adjoint =
      (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) 0)).adjoint.adjoint at heq
    rw [ContinuousLinearMap.adjoint_comp, orderedCount_adjoint, ContinuousLinearMap.adjoint_adjoint] at heq
    have hEq := DFunLike.congr_fun heq v
    change orderedCount S m ((C K).adjoint v) =
      relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (he j) 0) v at hEq
    rw [fieldRemoveMiddle_adjoint_cap S e he ho (le_max_left R m) j hv, hEq,
      fieldRemove_project S R m (he j)]
    split_ifs with hm
    · rfl
    · exact fieldRemove_block_zero S (by omega : R < 1+m) (he j) hv
  exact (wickVertexDyadic_numberSector_sum S _).unique
    ((wickVertexDyadic_numberSector_sum S _).congr_fun hProj)

end QG.Scalar.Scattering
