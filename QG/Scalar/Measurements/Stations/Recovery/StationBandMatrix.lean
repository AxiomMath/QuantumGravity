import QG.Scalar.Measurements.Stations.Recovery.StationBandPauli
import QG.Scalar.Measurements.Stations.Recovery.StationCorrected

/-! A coherent residual-valued error on a common small band set is correctable. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Canonical.StationRows
open QG.Scalar.Records (swapLegs)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅} {R Z : Hilbert}

private def extendBandPauli (A : Finset (Fin k.s)) (e : k.Places → ↥A → Fin 4) :
    k.Places → Fin k.s → Fin 4 :=
  fun p j => if hj : j ∈ A then e p ⟨j, hj⟩ else 0

private theorem extendBandPauli_bounded (A : Finset (Fin k.s)) (hA : A.card ≤ k.s / 80)
    (e : k.Places → ↥A → Fin 4) : boundedErrors (extendBandPauli A e) := by
  unfold boundedErrors
  apply le_trans (Finset.card_le_card ?_) hA
  intro j hj
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hj).2
  by_contra h
  exact hp (dite_eq_right h)

private def sameOutside (A : Finset (Fin k.s)) (a b : k.Places → String k.s) : Prop :=
  ∀ p j, j ∉ A → a p j = b p j

private def restrictBand (A : Finset (Fin k.s)) (a : k.Places → String k.s) :
    k.Places → ↥A → Bit :=
  fun p j => a p j.val

private theorem extendBandPauli_entry (A : Finset (Fin k.s)) (e : k.Places → ↥A → Fin 4)
    (a b : k.Places → String k.s) :
    (∏ p, ∏ j, pauli (extendBandPauli A e p j) (a p j) (b p j)) =
      if sameOutside A a b then bandPauliEntry e (restrictBand A a) (restrictBand A b) else 0 := by
  by_cases h : sameOutside A a b
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro p _
    calc
      _ = ∏ j ∈ A, pauli (extendBandPauli A e p j) (a p j) (b p j) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro j _ hj
        simp [extendBandPauli, hj, pauli, h p j hj]
      _ = ∏ j : ↥A, pauli (extendBandPauli A e p j.val) (a p j.val) (b p j.val) :=
        (Finset.prod_coe_sort A _).symm
      _ = _ := Finset.prod_congr rfl fun j _ => by
        simp [extendBandPauli, j.property, restrictBand]
  · have hOutside := h
    unfold sameOutside at hOutside
    obtain ⟨p, hp⟩ := not_forall.mp hOutside
    obtain ⟨j, hj⟩ := not_forall.mp hp
    obtain ⟨hjA, hjneq⟩ := not_imp.mp hj
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ p)]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [extendBandPauli, hjA, pauli, hjneq]

private def bandOuterEntry (E : Code k C₅) (i : k.Data) (b : k.Places → String k.s) : ℂ :=
  ∏ p, ⟪ket (b p), E.outer (ket (i p))⟫_ℂ

private theorem band_pauli_pair (E : Code k C₅) (A : Finset (Fin k.s))
    (e : k.Places → ↥A → Fin 4) (S : Split (Logical k) R Z) (v : R.E) (i : k.Data) :
    S.pair (corrupted E (extendBandPauli A e) i) v =
      ∑ a : k.Places → String k.s, ∑ b : k.Places → String k.s,
        bandOuterEntry E i b • S.pair (ket a)
          (if sameOutside A a b then bandPauliEntry e (restrictBand A a) (restrictBand A b) • v
            else 0) := by
  let Q := pairWith S v
  change Q (corrupted E (extendBandPauli A e) i) = _
  rw [corrupted, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let m (p : k.Places) (b : String k.s) :=
    (∏ j, pauli (extendBandPauli A e p j) (a p j) (b j)) * E.outer (ket (i p)) b
  have hcoeff :
      (∏ p, ⟪ket (a p), operator (extendBandPauli A e p) (E.outer (ket (i p)))⟫_ℂ) =
        ∑ b : k.Places → String k.s, ∏ p, m p (b p) := by
    rw [← Fintype.prod_sum m]
    apply Finset.prod_congr rfl
    intro p _
    rw [register_ket_inner, operator, register_matrix_apply]
  rw [map_smul, hcoeff, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  have hm : (∏ p, m p (b p)) =
      (if sameOutside A a b then bandPauliEntry e (restrictBand A a) (restrictBand A b) else 0) *
        bandOuterEntry E i b := by
    simp only [m, bandOuterEntry, Finset.prod_mul_distrib]
    rw [extendBandPauli_entry]
    congr 1
    exact Finset.prod_congr rfl fun p _ => (register_ket_inner (b p) (E.outer (ket (i p)))).symm
  rw [hm]
  let K := pairWith (swapLegs S) (ket a)
  change (_ * bandOuterEntry E i b) • K v = bandOuterEntry E i b • K _
  by_cases h : sameOutside A a b
  · simp only [h, ite_true, map_smul, smul_smul]
    rw [mul_comm]
  · simp [h]

set_option maxHeartbeats 1000000 in
/-- An arbitrary matrix on the addressed bands, with one common residual
vector per matrix entry and identity on the other bands, lies in the
bounded-error column span when the addressed set is small. -/
theorem station_band_matrix_mem (E : Code k C₅) (A : Finset (Fin k.s)) (hA : A.card ≤ k.s / 80)
    (S : Split (Logical k) R Z)
    (y : (k.Places → ↥A → Bit) → (k.Places → ↥A → Bit) → R.E)
    (L : Between k.Message Z)
    (hL : ∀ i : k.Data, L (ket i) =
      ∑ a : k.Places → String k.s, ∑ b : k.Places → String k.s,
        (∏ p, ⟪ket (b p), E.outer (ket (i p))⟫_ℂ) • S.pair (ket a)
          (if ∀ p j, j ∉ A → a p j = b p j then
            y (fun p j => a p j.val) (fun p j => b p j.val) else 0)) :
    L ∈ Submodule.span ℂ (stationBoundedErrorColumns E S) := by
  obtain ⟨z, hz⟩ := band_pauli_expansion y
  let B := (EuclideanSpace.basisFun k.Data ℂ).toBasis
  let G (e : k.Places → ↥A → Fin 4) : Between k.Message Z :=
    (B.constr ℂ (fun i => S.pair (corrupted E (extendBandPauli A e) i) (z e))).toContinuousLinearMap
  have hG (e : k.Places → ↥A → Fin 4) (i : k.Data) :
      G e (ket i) = S.pair (corrupted E (extendBandPauli A e) i) (z e) :=
    B.constr_basis ℂ _ i
  have hKet (i : k.Data) : L (ket i) = (∑ e, G e) (ket i) := by
    rw [hL, sum_apply]
    calc
      _ = ∑ a, ∑ b, bandOuterEntry E i b • S.pair (ket a)
          (if sameOutside A a b then y (restrictBand A a) (restrictBand A b) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : ∀ p j, j ∉ A → a p j = b p j
        · rw [ite_eq_left h, ite_eq_left (show sameOutside A a b from h)]
          rfl
        · rw [ite_eq_right h, ite_eq_right (show ¬ sameOutside A a b from h)]
          rfl
      _ = ∑ a, ∑ b, ∑ e, bandOuterEntry E i b • S.pair (ket a)
          (if sameOutside A a b then bandPauliEntry e (restrictBand A a) (restrictBand A b) • z e
            else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        let K := pairWith (swapLegs S) (ket a)
        change bandOuterEntry E i b • K
          (if sameOutside A a b then y (restrictBand A a) (restrictBand A b) else 0) =
          ∑ e, bandOuterEntry E i b • K
            (if sameOutside A a b then bandPauliEntry e (restrictBand A a) (restrictBand A b) • z e
              else 0)
        by_cases h : sameOutside A a b
        · simp only [h, ite_true]
          rw [hz, map_sum, Finset.smul_sum]
        · simp [h]
      _ = ∑ e, G e (ket i) := by
        simp only [hG, band_pauli_pair]
        symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hEq : L = ∑ e, G e := by
    apply ContinuousLinearMap.ext
    intro x
    conv_lhs => rw [← register_sum_kets x]
    conv_rhs => rw [← register_sum_kets x]
    simp only [map_sum, map_smul, hKet]
  rw [hEq]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.subset_span
  exact ⟨extendBandPauli A e, z e, extendBandPauli_bounded A hA e, hG e⟩

end QG.Scalar.Measurements.Stations
