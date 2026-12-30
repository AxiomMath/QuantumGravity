import QG.Scalar.Measurements.Stations.Recovery.StationBandMatrix
import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Corrections for tensor columns whose residual errors meet a common small set of bands. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Scalar.Records QG.Canonical.StationRows

set_option autoImplicit false

private theorem registerSplitPairEntry {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (a b : α) (t : β) (w : (Register β).E) :
    ⟪ket (a,t), (registerSplit (Equiv.refl (α × β))).pair (ket b) w⟫_ℂ =
      (if a = b then 1 else 0) * ⟪ket t, w⟫_ℂ := by
  let e := Equiv.refl (α × β)
  change ⟪ket (a,t), (registerSplit e).pair (ket b) w⟫_ℂ = _
  rw [← registerSplit_ket e (a,t), (registerSplit e).inner, ket_inner]
  by_cases h : a = b <;> simp only [e, Equiv.refl_apply, h, ite_true, ite_false]

/-- A tensor column with at most `k.s / 80` altered bands lies in the
bounded-error column span after the outer encoder. -/
theorem stationBandSmall {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    (A : Finset (Fin k.s)) (hA : A.card ≤ k.s / 80) (n : Fin k.s → ℕ)
    (V : ∀ j, Between (Register (StationBandBits k)) (Register (StationBandBits k × Fin (n j))))
    (z : ∀ j, (Dits (n j)).E)
    (hout : ∀ j, j ∉ A → V j = pairWith
      (registerSplit (Equiv.refl (StationBandBits k × Fin (n j)))) (z j))
    (T : Between (Logical k)
      (Register ((k.Places → Shares.String k.s) × (∀ j, Fin (n j)))))
    (h : ∀ a b t, ⟪ket (b,t), T (ket a)⟫_ℂ = ∏ j, ⟪ket (stationBandBits k b j,t j),
      V j (ket (stationBandBits k a j))⟫_ℂ) :
    let S := registerSplit (Equiv.refl ((k.Places → Shares.String k.s) × (∀ j, Fin (n j))))
    T.comp (tensorRegisterIso E.outer).toContinuousLinearMap ∈
      Submodule.span ℂ (stationBoundedErrorColumns E S) := by
  let I := k.Places → Shares.String k.s
  let R := ∀ j, Fin (n j)
  let S := registerSplit (Equiv.refl (I × R))
  let : Fintype ↥A := Subtype.fintype _
  let f (j : Fin k.s) (a b : StationBandBits k) (l : Fin (n j)) : ℂ :=
    ⟪ket (a,l), V j (ket b)⟫_ℂ
  let y (a b : k.Places → ↥A → Bit) : (Register R).E :=
    WithLp.toLp 2 fun t =>
      (∏ j : ↥A, f j.val (fun p _ => a p j) (fun p _ => b p j) (t j.val)) *
      ∏ j : {j : Fin k.s // j ∉ A}, ⟪ket (t j.val), z j.val⟫_ℂ
  have hOff (j : Fin k.s) (hj : j ∉ A) (a b : I) (t : R) :
      f j (stationBandBits k a j) (stationBandBits k b j) (t j) =
        (if stationBandBits k a j = stationBandBits k b j then 1 else 0) *
          ⟪ket (t j), z j⟫_ℂ := by
    dsimp only [f]
    rw [hout j hj]
    exact registerSplitPairEntry (stationBandBits k a j) (stationBandBits k b j) (t j) (z j)
  have hColumn (b : I) : T (ket b) =
      ∑ a : I, S.pair (ket a) (if ∀ p j, j ∉ A → a p j = b p j then
        y (fun p j => a p j.val) (fun p j => b p j.val) else 0) := by
    apply eqByTotal (ket_total (I × R))
    rintro ⟨a,t⟩
    rw [h, inner_sum, Finset.sum_eq_single a]
    · change (∏ j, f j (stationBandBits k a j) (stationBandBits k b j) (t j)) =
        ⟪ket (a,t), S.pair (ket a) _⟫_ℂ
      rw [registerSplitPairEntry, ite_eq_left rfl, one_mul]
      by_cases hab : ∀ p j, j ∉ A → a p j = b p j
      · rw [ite_eq_left hab, register_ket_inner]
        change (∏ j, f j (stationBandBits k a j) (stationBandBits k b j) (t j)) =
          (∏ j : ↥A, f j.val (stationBandBits k a j.val) (stationBandBits k b j.val) (t j.val)) *
            ∏ j : {j : Fin k.s // j ∉ A}, ⟪ket (t j.val), z j.val⟫_ℂ
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ A)
          (fun j => f j (stationBandBits k a j) (stationBandBits k b j) (t j))]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hEq : stationBandBits k a j.val = stationBandBits k b j.val := by
          funext p l
          exact hab p j.val j.property
        rw [hOff _ j.property, ite_eq_left hEq, one_mul]
      · rw [ite_eq_right hab, inner_zero_right]
        obtain ⟨p, hp⟩ := not_forall.mp hab
        obtain ⟨j, hj⟩ := not_forall.mp hp
        obtain ⟨hjA, hne⟩ := not_imp.mp hj
        have hBandNe : stationBandBits k a j ≠ stationBandBits k b j :=
          fun hEq => hne (congrFun (congrFun hEq p) 0)
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hOff _ hjA, ite_eq_right hBandNe, zero_mul]
    · intro b' _ hb'
      rw [registerSplitPairEntry, ite_eq_right (Ne.symm hb'), zero_mul]
    · simp
  change _ ∈ Submodule.span ℂ (stationBoundedErrorColumns E S)
  apply station_band_matrix_mem E A hA S y
  intro i
  change T (tensorRegisterIso E.outer (ket i)) = _
  conv_lhs => rw [← register_sum_kets (tensorRegisterIso E.outer (ket i))]
  simp only [map_sum, map_smul, hColumn, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tensorRegisterIso_ket_entry]
  congr 1
  exact Finset.prod_congr rfl fun p _ => (register_ket_inner _ _).symm

end QG.Scalar.Measurements.Stations
