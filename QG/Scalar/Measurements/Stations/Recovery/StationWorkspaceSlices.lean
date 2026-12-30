import QG.Scalar.Measurements.Stations.Pulses.StationOccupationFinite
import QG.Scalar.BlackHoles.Records.Memory.Schmidt
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! A finite family of right Schmidt slices works for the entire joint
support and for every state with that support. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false

variable {X Y Z : Hilbert}

private theorem stationSplit_rightProjection (J : Split X Y Z) (S : Submodule ℂ Y.E)
    [S.HasOrthogonalProjection] : IsStarProjection (J.right.pull S.starProjection) := by
  constructor
  · change J.right.pull S.starProjection * J.right.pull S.starProjection = J.right.pull S.starProjection
    apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    simp only [mul_apply_eq_comp, J.second, S.starProjection_eq_self_iff.mpr
      (S.starProjection_apply_mem y)]
  · change (J.right.pull S.starProjection).adjoint = J.right.pull S.starProjection
    rw [← pullAdjoint J.right.toOperation, (isSelfAdjoint_starProjection S).adjoint_eq]

theorem stationWorkspaceSlices {n : ℕ} (hn : 0 < n) (V : Iso (Dits n) Z)
    (J : Split X Y Z) {ι : Type} [Fintype ι] (a : OrthonormalBasis ι ℂ X.E) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * Fintype.card ι ∧ ∃ W : Iso (Dits m) Y,
      projector V ≤ J.right.pull (projector W) ∧ J.right.pull (projector W) ≤ 1 := by
  let f (p : Fin n × ι) : Y.E := schmidtSlice J (V (ket p.1)) (a p.2)
  let S := Submodule.span ℂ (range f)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range f)
  have hf : ∃ p, f p ≠ 0 := by
    by_contra! hall
    let i : Fin n := ⟨0, hn⟩
    have h := schmidtSlice_reconstruct J a (V (ket i))
    have hv : V (ket i) = 0 := by
      rw [h]
      apply Finset.sum_eq_zero
      intro j _
      change J.pair (a j) (f (i,j)) = 0
      rw [hall]
      exact map_zero (pairWith (swapLegs J) (a j))
    have h1 : ‖ket i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one i
    rw [← V.norm_map, hv, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm, hcard, W, hW⟩ := stationSpan_isometry f S rfl hf
  refine ⟨m, hm, ?_, W, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hcard
  rw [hW]
  let Q := J.right.pull S.starProjection
  have hQ := stationSplit_rightProjection J S
  refine ⟨(projector_star V).le_of_mul_eq_right hQ ?_, hQ.le_one⟩
  have hFix : Q.comp V.toContinuousLinearMap = V.toContinuousLinearMap := by
    apply onTotal (ket_total (Fin n))
    intro i
    change Q (V (ket i)) = V (ket i)
    rw [schmidtSlice_reconstruct J a (V (ket i)), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change J.right.pull S.starProjection (J.pair (a j) (f (i,j))) = J.pair (a j) (f (i,j))
    rw [J.second, S.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self (i,j)))]
  apply ContinuousLinearMap.ext
  intro v
  change (Q.comp V.toContinuousLinearMap) (V.toContinuousLinearMap.adjoint v) =
    V (V.toContinuousLinearMap.adjoint v)
  rw [hFix]
  rfl

end QG.Scalar.Measurements.Stations
