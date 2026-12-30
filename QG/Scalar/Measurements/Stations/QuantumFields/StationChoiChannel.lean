import QG.Scalar.Measurements.Stations.QuantumFields.StationCommuting
import QG.Witness.Processing

/-! A normalized finite family of operator entries gives a channel to a register. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

/-- Realize the finite operator family as an isometric column and retain
the output register. The source space and both finite index types are arbitrary. -/
theorem stationChoiChannel {H : Hilbert} {r ι : Type} [Fintype r] [Fintype ι]
    (X : ι → r → Op H) (hX : (∑ l, ∑ p, (X l p).adjoint * X l p) = 1) :
    ∃ B : Channel H (Register r), ∀ p q,
      B.pull (mu p q) = ∑ l, (X l p).adjoint * X l q := by
  obtain ⟨R, ⟨J⟩⟩ := hasSplit (Register ι) H
  obtain ⟨Z, ⟨S⟩⟩ := hasSplit (Register r) R
  let Y (p : r) : Between H R :=
    ∑ l : ι, (pairWith (swapLegs J) (ket l)).comp (X l p)
  let W : Between H Z :=
    ∑ p : r, (pairWith (swapLegs S) (ket p)).comp (Y p)
  have hY (p : r) (u : H.E) : Y p u = ∑ l : ι, J.pair (ket l) (X l p u) := by
    simp only [Y, sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hW (u : H.E) : W u = ∑ p : r, S.pair (ket p) (Y p u) := by
    simp only [W, sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hInnerY (p q : r) (u v : H.E) :
      ⟪Y p u, Y q v⟫_ℂ = ∑ l : ι, ⟪X l p u, X l q v⟫_ℂ := by
    simp only [hY, sum_inner, inner_sum, J.inner]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single l]
    · rw [ket_inner l l, ite_eq_left rfl, one_mul]
    · intro i _ hi
      rw [ket_inner i l, ite_eq_right hi, zero_mul]
    · simp
  have hEntry (p q : r) (u v : H.E) :
      ⟪W u, S.left.pull (mu p q) (W v)⟫_ℂ = ⟪u, (∑ l, (X l p).adjoint * X l q) v⟫_ℂ := by
    simp only [hW, map_sum, sum_inner, inner_sum, S.first, S.inner]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : r, ∑ j : r, if i = p then if j = q then ⟪Y i u, Y j v⟫_ℂ else 0 else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [ketEntry, ite_and]
        simp only [ite_mul, one_mul, zero_mul]
      _ = ⟪Y p u, Y q v⟫_ℂ := by
        rw [Finset.sum_eq_single p]
        · simp only [ite_true]
          rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hj
            rw [ite_eq_right hj]
          · simp
        · intro i _ hi
          simp only [ite_eq_right hi, Finset.sum_const_zero]
        · simp
      _ = _ := by
        rw [hInnerY]
        simp only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have hTotal : (∑ p : r, mu p p) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [sum_apply, mu, outer, InnerProductSpace.rankOne_apply, ket,
      one_apply_eq_self] using (EuclideanSpace.basisFun r ℂ).sum_repr' v
  have hIso (v : H.E) : ‖W v‖ = ‖v‖ := by
    have hInner : ⟪W v, W v⟫_ℂ = ⟪v, v⟫_ℂ := calc
      _ = ⟪W v, S.left.pull (∑ p : r, mu p p) (W v)⟫_ℂ := by
        rw [hTotal, S.left.total, one_apply_eq_self]
      _ = ⟪v, (∑ p : r, ∑ l : ι, (X l p).adjoint * X l p) v⟫_ℂ := by
        simp only [map_sum, sum_apply, inner_sum, hEntry]
      _ = _ := by rw [Finset.sum_comm, hX, one_apply_eq_self]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hInner
  let V : Iso H Z := ⟨W.toLinearMap, hIso⟩
  refine ⟨process S.left V, fun p q => operatorDiag fun v => ?_⟩
  change ⟪v, sandwich V.toContinuousLinearMap (S.left.pull (mu p q)) v⟫_ℂ = _
  rw [sandwichEntry]
  exact hEntry p q v v

end QG.Scalar.Measurements.Stations
