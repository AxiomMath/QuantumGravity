import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

/-! Copy a syndrome projection to a finite bit while preserving the
message marginal. The original syndrome is traced out after the copy. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records

open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {α : Type} [Fintype α] {K H : Hilbert}

def stationFlagSplit (α : Type) [Fintype α] :
    Split (Register α) Qubit (Register (α × Bit)) :=
  registerSplit (Equiv.refl (α × Bit))

private theorem stationProjection_inner (P : Op K) (hP : IsStarProjection P) (u v : K.E) :
    ⟪P u, P v⟫_ℂ = ⟪u,P v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  change ⟪u, (P * P) v⟫_ℂ = _
  rw [hP.isIdempotentElem.eq]

theorem stationJointFlag_exists (J : Split (Register α) K H) (P : Op K)
    (hP : IsStarProjection P) :
    ∃ D : Channel H (Register (α × Bit)),
      (∀ X, D.pull ((stationFlagSplit α).left.pull X) = J.left.pull X) ∧
      (∀ i X, D.pull ((stationFlagSplit α).left.pull X * (stationFlagSplit α).right.pull (diag i)) =
        J.left.pull X * J.right.pull (if i = 0 then 1 - P else P)) := by
  let F := stationFlagSplit α
  obtain ⟨W, ⟨S⟩⟩ := hasSplit (Register (α × Bit)) K
  let t (a : (Register α).E) (u : K.E) :=
    S.pair (F.pair a (ket (0 : Bit))) ((1 - P) u) + S.pair (F.pair a (ket (1 : Bit))) (P u)
  have h01 : ⟪ket (0 : Bit), ket (1 : Bit)⟫_ℂ = 0 := by
    rw [ket_inner, ite_eq_right (by decide : (0 : Bit) ≠ 1)]
  have h10 : ⟪ket (1 : Bit), ket (0 : Bit)⟫_ℂ = 0 := by
    rw [ket_inner, ite_eq_right (by decide : (1 : Bit) ≠ 0)]
  have h00 : ⟪ket (0 : Bit), ket (0 : Bit)⟫_ℂ = 1 := by rw [ket_inner, ite_eq_left rfl]
  have h11 : ⟪ket (1 : Bit), ket (1 : Bit)⟫_ℂ = 1 := by rw [ket_inner, ite_eq_left rfl]
  obtain ⟨U, hU⟩ := isometryOfGram_exists (fun p : (Register α).E × K.E => t p.1 p.2)
    (pairTotal J) (Matrix.ext fun p q => by
      simp only [Matrix.gram_apply, J.inner, t, inner_add_left, inner_add_right,
        S.inner, F.inner, h01, h10, h00, h11, mul_zero, zero_mul, mul_one,
        zero_add, add_zero, stationProjection_inner P hP, stationProjection_inner _ hP.one_sub]
      rw [← mul_add, ← inner_add_right]
      have hq : (1-P : Op K) q.2 + P q.2 = q.2 := by
        change ((1 - P + P : Op K) q.2) = q.2
        rw [sub_add_cancel, one_apply_eq_self]
      rw [hq])
  have hpair (a : (Register α).E) (v : K.E) : U (J.pair a v) = t a v := hU (a,v)
  let D := postChannel (inclusionChannel U) S.left
  have htest (T : Op (Register (α × Bit))) (X : Op H)
      (h : ∀ a v, S.left.pull T (U (J.pair a v)) = U (X (J.pair a v))) :
      D.pull T = X := by
    change (postChannel (inclusionChannel U) S.left).pull T = X
    rw [postChannel_pull, station_inclusion_pull]
    apply onTotal (pairTotal J)
    rintro ⟨a,v⟩
    change U.toContinuousLinearMap.adjoint (S.left.pull T (U (J.pair a v))) = X (J.pair a v)
    rw [h]
    exact adjointIso U _
  refine ⟨D, fun X => ?_, fun i X => ?_⟩
  · change D.pull (F.left.pull X) = J.left.pull X
    apply htest
    intro a v
    rw [J.first, hpair, hpair]
    simp only [t, map_add, S.first, F.first]
  · have hpp (v : K.E) : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
    have hcc (v : K.E) : (1-P : Op K) ((1-P : Op K) v) = (1-P : Op K) v :=
      DFunLike.congr_fun hP.one_sub.isIdempotentElem.eq v
    have hcp (v : K.E) : (1-P : Op K) (P v) = 0 := by rw [sub_apply, one_apply_eq_self, hpp, sub_self]
    have hpc (v : K.E) : P ((1-P : Op K) v) = 0 := by
      rw [sub_apply, one_apply_eq_self, map_sub, hpp, sub_self]
    have hzero (a : (Register α).E) (j : Bit) : S.pair (F.pair a (ket j)) 0 = 0 :=
      map_zero (pairWith (swapLegs S) (F.pair a (ket j)))
    have hbit (a : (Register α).E) : F.pair a 0 = 0 := map_zero (pairWith (swapLegs F) a)
    have hleft (v : K.E) : S.pair 0 v = 0 := map_zero (pairWith S v)
    change D.pull (F.left.pull X * F.right.pull (diag i)) =
      J.left.pull X * J.right.pull (if i = 0 then 1 - P else P)
    apply htest
    intro a v
    rw [mul_apply_eq_comp, J.second, J.first, hpair, hpair]
    simp only [t, map_add, S.first, mul_apply_eq_comp, F.second, F.first]
    have hd (i j : Bit) : (diag i : Op Qubit) (ket j) = if i = j then ket i else 0 := by
      rw [diag, mu_ket]
      by_cases h : i = j <;> simp [h]
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · rw [hd 0 0, hd 0 1, ite_eq_left (rfl : (0 : Bit) = 0),
        ite_eq_right (by decide : (0 : Bit) ≠ 1), ite_eq_left (rfl : (0 : Bit) = 0),
        hcc, hpc, hbit, hleft, hzero, add_zero]
    · rw [hd 1 0, hd 1 1, ite_eq_left (rfl : (1 : Bit) = 1),
        ite_eq_right (by decide : (1 : Bit) ≠ 0), ite_eq_right (by decide : (1 : Bit) ≠ 0),
        hcp, hpp, hbit, hleft, hzero, zero_add]

end QG.Scalar.Measurements.Stations
