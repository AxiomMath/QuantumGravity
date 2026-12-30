import QG.Scalar.Measurements.Stations.Recovery.StationBandMatrix
import QG.Scalar.Measurements.Stations.Recovery.StationSyndrome
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor
import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! Small sets of bands have scalar compression under the outer encoder. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.StationRows
open QG.Scalar.Records (op_ext_ket)
open private extendBandPauli extendBandPauli_bounded sameOutside restrictBand extendBandPauli_entry
  from QG.Scalar.Measurements.Stations.Recovery.StationBandMatrix
open private placeColumn corrupted_apply from QG.Scalar.Measurements.Stations.Recovery.StationSyndrome

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder}

private def bandErasurePauli (e : ErrorWord k) : Op (Logical k) :=
  ∑ a : k.Places → String k.s, ∑ b : k.Places → String k.s,
    (∏ p, ∏ j, pauli (e p j) (a p j) (b p j)) • mu a b

private theorem bandErasurePauli_entry (e : ErrorWord k) (a b : k.Places → String k.s) :
    ⟪ket a, bandErasurePauli e (ket b)⟫_ℂ = ∏ p, ∏ j, pauli (e p j) (a p j) (b p j) := by
  rw [register_ket_inner, bandErasurePauli, register_matrix_apply, Finset.sum_eq_single b]
  · rw [register_ket_apply, ite_eq_left rfl, mul_one]
  · intro b' _ h
    rw [register_ket_apply, ite_eq_right h, mul_zero]
  · simp

private theorem bandErasurePauli_column (E : Code k C₅) (e : ErrorWord k) (i : k.Data) :
    bandErasurePauli e (tensorRegisterIso E.outer (ket i)) = corrupted E e i := by
  apply PiLp.ext
  intro a
  change bandErasurePauli e (tensorRegisterIso E.outer (ket i)) a = corrupted E e i a
  rw [bandErasurePauli, register_matrix_apply, corrupted_apply]
  let m (p : k.Places) (b : String k.s) :=
    (∏ j, pauli (e p j) (a p j) (b j)) * E.outer (ket (i p)) b
  calc
    _ = ∑ b : k.Places → String k.s, ∏ p, m p (b p) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [tensorRegisterIso_ket_entry]
      simp only [m, Finset.prod_mul_distrib]
    _ = ∏ p, ∑ b, m p b := (Fintype.prod_sum m).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun p _ => ?_
      change _ = operator (e p) (E.outer (ket (i p))) (a p)
      rw [operator, register_matrix_apply]

private theorem bandErasure_unaltered (E : Code k C₅) (i : k.Data) :
    corrupted E 0 i = tensorRegisterIso E.outer (ket i) := by
  apply PiLp.ext
  intro a
  change corrupted E 0 i a = tensorRegisterIso E.outer (ket i) a
  rw [corrupted_apply, tensorRegisterIso_ket_entry]
  have hIdentity : operator (0 : Fin k.s → Fin 4) = 1 := pauli_operator_zero
  simp only [placeColumn, Pi.zero_apply, hIdentity, one_apply_eq_self]

private theorem bandErasurePauli_pull (E : Code k C₅) (e : ErrorWord k) (he : boundedErrors e) :
    sandwich (tensorRegisterIso E.outer).toContinuousLinearMap (bandErasurePauli e) =
      (if (0 : ErrorWord k) = e then (1 : ℂ) else 0) • (1 : Op k.Message) := by
  have hZero : boundedErrors (0 : ErrorWord k) := by simp [boundedErrors]
  apply op_ext_ket (ι := k.Data)
  intro i j
  rw [sandwichEntry]
  change ⟪tensorRegisterIso E.outer (ket i), bandErasurePauli e (tensorRegisterIso E.outer (ket j))⟫_ℂ =
    ⟪ket i, ((if (0 : ErrorWord k) = e then (1 : ℂ) else 0) • (1 : Op k.Message)) (ket j)⟫_ℂ
  rw [bandErasurePauli_column, ← bandErasure_unaltered E i, corrupted_inner E 0 e hZero he]
  rw [smul_apply, one_apply_eq_self, inner_smul_right, register_ket_inner, register_ket_apply]
  by_cases h : (0 : ErrorWord k) = e <;> by_cases hij : i = j <;> simp [h, hij]

/-- An operator supported on at most `k.s / 80` bands carries no message dependence. -/
theorem stationBandErasure {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    (A : Finset (Fin k.s)) (hA : A.card ≤ k.s / 80)
    (X : Op (Logical k))
    (f : (↥A → StationBandBits k) → (↥A → StationBandBits k) → ℂ)
    (hX : ∀ a b : k.Places → Shares.String k.s,
      ⟪ket a, X (ket b)⟫_ℂ =
        if ∀ j, j ∉ A → stationBandBits k a j = stationBandBits k b j then
          f (fun j => stationBandBits k a j.val) (fun j => stationBandBits k b j.val) else 0) :
    ∃ z : ℂ, isometry (tensorRegisterIso E.outer) X = z • (1 : Op k.Message) := by
  let F (a b : k.Places → ↥A → Bit) := f (fun j p _ => a p j) (fun j p _ => b p j)
  obtain ⟨z, hz⟩ := band_pauli_expansion F
  have hOutside (a b : k.Places → String k.s) :
      sameOutside A a b ↔ ∀ j, j ∉ A → stationBandBits k a j = stationBandBits k b j := by
    constructor
    · intro h j hj
      funext p l
      exact h p j hj
    · intro h p j hj
      exact congrFun (congrFun (h j hj) p) 0
  have hExpand : X = ∑ e, z e • bandErasurePauli (extendBandPauli A e) := by
    apply op_ext_ket (ι := k.Places → Shares.String k.s)
    intro a b
    have hEntry (e : k.Places → ↥A → Fin 4) :
        ⟪ket a, (z e • bandErasurePauli (extendBandPauli A e)) (ket b)⟫_ℂ =
          z e * (if sameOutside A a b then
            bandPauliEntry e (restrictBand A a) (restrictBand A b) else 0) := by
      rw [smul_apply, inner_smul_right, bandErasurePauli_entry, extendBandPauli_entry]
    rw [hX, sum_apply, inner_sum]
    simp_rw [hEntry]
    by_cases h : sameOutside A a b
    · rw [ite_eq_left ((hOutside a b).mp h)]
      simp only [ite_eq_left h]
      calc
        _ = F (restrictBand A a) (restrictBand A b) := rfl
        _ = ∑ e, bandPauliEntry e (restrictBand A a) (restrictBand A b) • z e := hz _ _
        _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rw [ite_eq_right (fun h' => h ((hOutside a b).mpr h'))]
      simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
  refine ⟨∑ e, z e * (if (0 : ErrorWord k) = extendBandPauli A e then 1 else 0), ?_⟩
  change sandwich (tensorRegisterIso E.outer).toContinuousLinearMap X = _
  rw [hExpand, map_sum]
  have hPull (e : k.Places → ↥A → Fin 4) :=
    bandErasurePauli_pull E (extendBandPauli A e) (extendBandPauli_bounded A hA e)
  simp only [map_smul, hPull, smul_smul, Finset.sum_smul]

/-- Product operators with scalar-identity factors outside the selected bands
have scalar compression on the message. -/
theorem stationBandErasure_prod {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    (A : Finset (Fin k.s)) (hA : A.card ≤ k.s / 80) (X : Op (Logical k))
    (g : Fin k.s → StationBandBits k → StationBandBits k → ℂ)
    (hX : ∀ a b : k.Places → Shares.String k.s, ⟪ket a, X (ket b)⟫_ℂ =
      ∏ j, g j (stationBandBits k a j) (stationBandBits k b j))
    (hg : ∀ j, j ∉ A → ∃ z : ℂ, ∀ a b, g j a b = if a = b then z else 0) :
    ∃ z : ℂ, isometry (tensorRegisterIso E.outer) X = z • (1 : Op k.Message) := by
  let : Fintype ↥A := Subtype.fintype _
  choose z hz using fun j : {j : Fin k.s // j ∉ A} => hg j.val j.property
  refine stationBandErasure E A hA X (fun a b =>
    (∏ j : ↥A, g j.val (a j) (b j)) * ∏ j : {j : Fin k.s // j ∉ A}, z j) ?_
  intro a b
  rw [hX]
  by_cases h : ∀ j, j ∉ A → stationBandBits k a j = stationBandBits k b j
  · rw [ite_eq_left h]
    let m := fun j => g j (stationBandBits k a j) (stationBandBits k b j)
    have hOutside : (∏ j : {j : Fin k.s // j ∉ A}, m j.val) = ∏ j, z j :=
      Finset.prod_congr rfl fun j _ => (hz j _ _).trans (ite_eq_left (h j.val j.property))
    exact (Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ A) m).symm.trans
      (congrArg ((∏ j : ↥A, m j.val) * ·) hOutside)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨hjA, hjne⟩ := not_imp.mp hj
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hz ⟨j,hjA⟩ _ _).trans (ite_eq_right hjne))

end QG.Scalar.Measurements.Stations
