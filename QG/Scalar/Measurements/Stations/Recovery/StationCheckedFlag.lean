import QG.Scalar.Measurements.Stations.Recovery.StationCheckedBasis

/-! The complementary branch is detected by the syndrome projection and
returns the fixed logical state in the message component. -/

noncomputable section

open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Scalar.Records QG.Recognition QG.Witness

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)

def correctionProject : Op (Logical k) := (correctable E).starProjection

private def correctionFailure : Op (Logical k) := (correctable E)ᗮ.starProjection

theorem correctionProject_projection : IsStarProjection (correctionProject E) :=
  isStarProjection_starProjection

theorem correctionProject_range :
    Set.range (correctionProject E) = (correctable E : Set (Logical k).E) :=
  congrArg (fun S : Submodule ℂ (Logical k).E => (S : Set (Logical k).E))
    (Submodule.range_starProjection (correctable E))

private theorem correctionFailure_eq : correctionFailure E = 1 - correctionProject E :=
  (correctable E).starProjection_orthogonal'

private theorem correctionFailure_good (e : CorrectableWord k) (i : k.Data) :
    correctionFailure E (correctionColumn E (Sum.inl (e,i))) = 0 := by
  rw [correctionFailure_eq, sub_apply, one_apply_eq_self]
  exact sub_eq_zero.mpr ((correctable E).starProjection_mem_subspace_eq_self
    ⟨_, correctionColumn_good_mem E e i⟩).symm

private theorem correctionFailure_bad (j : FailureIndex E) :
    correctionFailure E (correctionColumn E (Sum.inr j)) = correctionColumn E (Sum.inr j) :=
  ((correctable E)ᗮ : Submodule ℂ (Logical k).E).starProjection_mem_subspace_eq_self
    ⟨_, correctionColumn_bad_mem E j⟩

def correctionFlag : Op (Syndrome E) := ∑ j : FailureIndex E, diag (Sum.inr j : SyndromeIndex E)

private theorem correctionFlag_good (e : CorrectableWord k) :
    correctionFlag E (ket (Sum.inl e)) = 0 := by
  simp only [correctionFlag, sum_apply, diag, mu, outer, InnerProductSpace.rankOne_apply]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [ket_inner, ite_eq_right Sum.inr_ne_inl, zero_smul]

private theorem correctionFlag_bad (j : FailureIndex E) :
    correctionFlag E (ket (Sum.inr j)) = ket (Sum.inr j) := by
  simp only [correctionFlag, sum_apply, diag, mu, outer, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single j]
  · rw [ket_inner, ite_eq_left rfl, one_smul]
  · intro i _ hij
    rw [ket_inner, ite_eq_right (fun h => hij (Sum.inr.inj h)), zero_smul]
  · simp

theorem correctionFlag_projection : IsStarProjection (correctionFlag E) := by
  refine ⟨?_, ?_⟩
  · change correctionFlag E * correctionFlag E = correctionFlag E
    apply onTotal (ket_total (SyndromeIndex E))
    intro x
    rw [mul_apply_eq_comp]
    cases x with
    | inl e => rw [correctionFlag_good, map_zero]
    | inr j => rw [correctionFlag_bad, correctionFlag_bad]
  · change star (correctionFlag E) = correctionFlag E
    simp only [correctionFlag, star_sum, ContinuousLinearMap.star_eq_adjoint, diag, mu, outer,
      InnerProductSpace.adjoint_rankOne]

private theorem correctionColumn_total : Total (correctionColumn E) := by
  apply (totalSpan _).mpr
  have hEq : ⇑(correctionBasis E).toBasis = correctionColumn E :=
    funext (correctionBasis_apply E)
  rw [← hEq, (correctionBasis E).toBasis.span_eq]
  exact dense_univ

theorem correctionFlag_tested :
    isometry (correctionOuter E) ((correctionCode E).right.pull (correctionFlag E)) =
      1 - correctionProject E := by
  rw [← correctionFailure_eq]
  apply onTotal (correctionColumn_total E)
  intro a
  change (correctionOuter E).toContinuousLinearMap.adjoint
    ((correctionCode E).right.pull (correctionFlag E) (correctionOuter E (correctionColumn E a))) =
      correctionFailure E (correctionColumn E a)
  cases a with
  | inl a =>
    obtain ⟨e,i⟩ := a
    rw [correctionFailure_good]
    change (correctionOuter E).toContinuousLinearMap.adjoint
      ((correctionCode E).right.pull (correctionFlag E) (correctionOuter E (corrupted E e.val i))) = 0
    rw [correctionOuter_good, (correctionCode E).second, correctionFlag_good]
    have hZero : (correctionCode E).pair (ket i) 0 = 0 :=
      norm_eq_zero.mp (by rw [pairNorm, norm_zero, mul_zero])
    rw [hZero, map_zero]
  | inr j =>
    rw [correctionFailure_bad, correctionOuter_bad, (correctionCode E).second, correctionFlag_bad,
      ← correctionOuter_bad]
    exact adjointIso (correctionOuter E) _

private theorem correctionFailure_inner (X : Op k.Message) (u v : (Logical k).E) :
    ⟪u, (correctionFailure E * isometry (correctionOuter E) ((correctionCode E).left.pull X) *
      correctionFailure E) v⟫_ℂ =
      ⟪correctionOuter E (correctionFailure E u),
        (correctionCode E).left.pull X (correctionOuter E (correctionFailure E v))⟫_ℂ := by
  let V := (correctionOuter E).toContinuousLinearMap
  let F := correctionFailure E
  let A := (correctionCode E).left.pull X
  have hSelf : F.adjoint = F := (isSelfAdjoint_starProjection (correctable E)ᗮ).adjoint_eq
  change ⟪u, F (V.adjoint (A (V (F v))))⟫_ℂ = ⟪V (F u), A (V (F v))⟫_ℂ
  have h := F.adjoint_inner_right u (V.adjoint (A (V (F v))))
  rw [hSelf] at h
  rw [h, V.adjoint_inner_right]

theorem correctionReplacement : ∃ σ : State k.Message, ∀ X,
    (1-correctionProject E) * isometry (correctionOuter E) ((correctionCode E).left.pull X) *
      (1-correctionProject E) = σ.read X • (1-correctionProject E) := by
  let i₀ : k.Data := fun _ _ => 0
  let v₀ : k.Message.E := ket i₀
  have hv₀ : ‖v₀‖ = 1 := (EuclideanSpace.basisFun k.Data ℂ).norm_eq_one i₀
  let σ : State k.Message := Density.pure v₀ hv₀
  refine ⟨σ, fun X => ?_⟩
  rw [← correctionFailure_eq]
  apply onTotal (correctionColumn_total E)
  intro b
  apply eqByTotal (correctionColumn_total E)
  intro a
  rw [correctionFailure_inner, smul_apply, inner_smul_right]
  cases b with
  | inl b =>
    obtain ⟨e,i⟩ := b
    rw [correctionFailure_good, map_zero, map_zero, inner_zero_right, inner_zero_right, mul_zero]
  | inr b =>
    rw [correctionFailure_bad, correctionOuter_bad]
    cases a with
    | inl a =>
      obtain ⟨e,i⟩ := a
      rw [correctionFailure_good, map_zero, inner_zero_left, ← (correctionOuter E).inner_map_map]
      change 0 = σ.read X * ⟪correctionOuter E (corrupted E e.val i),
        correctionOuter E (correctionColumn E (Sum.inr b))⟫_ℂ
      rw [correctionOuter_good, correctionOuter_bad, (correctionCode E).inner,
        ket_inner (Sum.inl e) (Sum.inr b), ite_eq_right Sum.inl_ne_inr, mul_zero, mul_zero]
    | inr a =>
      rw [correctionFailure_bad, correctionOuter_bad, (correctionCode E).first,
        (correctionCode E).inner, ← (correctionOuter E).inner_map_map,
        correctionOuter_bad, correctionOuter_bad, (correctionCode E).inner]
      have hRead : σ.read X = ⟪v₀, X v₀⟫_ℂ := pureRead v₀ hv₀ X
      rw [hRead, ket_inner i₀ i₀, ite_eq_left rfl, one_mul]

end QG.Scalar.Measurements.Stations
