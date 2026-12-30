import QG.Scalar.BlackHoles.Microscopic.AngularPacking.DefectCopies

/-! Volume V, `sp:V:rotation` and `sp:V:last-two`. The real two-column rotation on the late
entrance and its installed image. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

/-- One projected clock and its orthogonal installed image. The trigonometric
operators are the real spectral multipliers on the initial projection. -/
structure ClockRotationData (H : Hilbert) where
  source : Op H
  sourceProjection : IsStarProjection source
  image : Op H
  imageSource : image.adjoint * image = source
  imageApart : source * image = 0
  cosine : Op H
  sine : Op H
  cosineSelfAdjoint : IsSelfAdjoint cosine
  sineSelfAdjoint : IsSelfAdjoint sine
  cosineSupported : cosine * source = cosine
  sineSupported : sine * source = sine
  commutation : Commute cosine sine
  circle : cosine * cosine + sine * sine = source

namespace ClockRotationData

variable (D : ClockRotationData H)

theorem source_cosine : D.source * D.cosine = D.cosine := by
  simpa only [star_mul, D.sourceProjection.isSelfAdjoint.star_eq, D.cosineSelfAdjoint.star_eq]
    using congrArg star D.cosineSupported

theorem source_sine : D.source * D.sine = D.sine := by
  simpa only [star_mul, D.sourceProjection.isSelfAdjoint.star_eq, D.sineSelfAdjoint.star_eq]
    using congrArg star D.sineSupported

theorem image_supported : D.image * D.source = D.image := by
  have hn (v : H.E) : ‖D.image v‖ = ‖D.source v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← D.image.adjoint_inner_right, ← D.source.adjoint_inner_right,
      D.sourceProjection.isSelfAdjoint.adjoint_eq]
    exact congrArg (fun T : Op H => (⟪v, T v⟫_ℂ).re)
      (D.imageSource.trans D.sourceProjection.isIdempotentElem.eq.symm)
  exact (QG.Scalar.Binding.BindingCompletion.head_laws D.source D.image D.sourceProjection hn).1

theorem imageAdjoint_source : D.image.adjoint * D.source = 0 := by
  simpa only [star_mul, star_zero, D.sourceProjection.isSelfAdjoint.star_eq, star_eq_adjoint]
    using congrArg star D.imageApart

/-- The full projection onto the two columns. -/
def activeProjection : Op H := D.source + D.image * D.image.adjoint

theorem activeProjection_project : IsStarProjection D.activeProjection := by
  have hQ : D.source * D.source = D.source := D.sourceProjection.isIdempotentElem
  have hI : D.image * D.image.adjoint * (D.image * D.image.adjoint) =
      D.image * D.image.adjoint := by
    rw [mul_assoc, ← mul_assoc D.image.adjoint, D.imageSource, ← mul_assoc, D.image_supported]
  refine ⟨?_, ?_⟩
  · change D.activeProjection * D.activeProjection = D.activeProjection
    rw [activeProjection, add_mul, mul_add, mul_add, hQ, hI,
      ← mul_assoc D.source, D.imageApart, zero_mul, mul_assoc D.image D.image.adjoint D.source,
      D.imageAdjoint_source, mul_zero, add_zero, zero_add]
  · change star (D.source + D.image * star D.image) = D.source + D.image * star D.image
    rw [star_add, star_mul, star_star, D.sourceProjection.isSelfAdjoint.star_eq]

/-- Forward rotation on the columns and the identity on their complement. -/
def operator : Op H :=
  1 - D.activeProjection + D.cosine - D.sine * D.image.adjoint +
    D.image * (D.sine + D.cosine * D.image.adjoint)

/-- Keep the clock chart and reverse the signed sine. -/
def reverse : ClockRotationData H where
  source := D.source
  sourceProjection := D.sourceProjection
  image := D.image
  imageSource := D.imageSource
  imageApart := D.imageApart
  cosine := D.cosine
  sine := -D.sine
  cosineSelfAdjoint := D.cosineSelfAdjoint
  sineSelfAdjoint := D.sineSelfAdjoint.neg
  cosineSupported := D.cosineSupported
  sineSupported := by rw [neg_mul, D.sineSupported]
  commutation := D.commutation.neg_right
  circle := by rw [neg_mul_neg, D.circle]

@[simp] theorem reverse_reverse : D.reverse.reverse = D := by
  cases D
  simp [reverse]

theorem operator_adjoint : D.operator.adjoint = D.reverse.operator := by
  change star D.operator = D.reverse.operator
  unfold operator
  simp only [star_add, star_sub, star_one, star_mul, star_star, ← star_eq_adjoint D.image,
    D.sourceProjection.isSelfAdjoint.star_eq, D.cosineSelfAdjoint.star_eq,
    D.sineSelfAdjoint.star_eq, reverse, activeProjection, mul_add, mul_assoc, mul_neg, neg_mul]
  abel

theorem coordinates (v w : H.E) :
    D.source (D.source v + D.image w) = D.source v ∧
    D.image.adjoint (D.source v + D.image w) = D.source w := by
  have hQ : D.source * D.source = D.source := D.sourceProjection.isIdempotentElem
  constructor
  · simp only [map_add, ← mul_apply_eq_comp, hQ, D.imageApart, zero_apply, add_zero]
  · simp only [map_add, ← mul_apply_eq_comp, D.imageAdjoint_source,
      D.imageSource, zero_apply, zero_add]

theorem operator_columns (v w : H.E) :
    D.operator (D.source v + D.image w) =
      D.cosine v - D.sine w + D.image (D.sine v + D.cosine w) := by
  obtain ⟨hq, hi⟩ := D.coordinates v w
  have hI : D.image (D.source w) = D.image w := DFunLike.congr_fun D.image_supported w
  have hC (t : H.E) : D.cosine (D.source t) = D.cosine t := DFunLike.congr_fun D.cosineSupported t
  have hS (t : H.E) : D.sine (D.source t) = D.sine t := DFunLike.congr_fun D.sineSupported t
  have hCD : D.cosine (D.source v + D.image w) = D.cosine v := by
    rw [← hC (D.source v + D.image w), hq, hC]
  have hSD : D.sine (D.source v + D.image w) = D.sine v := by
    rw [← hS (D.source v + D.image w), hq, hS]
  simp [operator, activeProjection, hq, hi, hI, hC, hS, hCD, hSD, sub_apply]

theorem operator_rest {v : H.E} (hq : D.source v = 0) (hi : D.image.adjoint v = 0) :
    D.operator v = v := by
  have hC : D.cosine v = 0 := by
    rw [← DFunLike.congr_fun D.cosineSupported v]
    change D.cosine (D.source v) = 0
    rw [hq, map_zero]
  have hS : D.sine v = 0 := by
    rw [← DFunLike.congr_fun D.sineSupported v]
    change D.sine (D.source v) = 0
    rw [hq, map_zero]
  simp [operator, activeProjection, hq, hi, hC, hS, sub_apply]

theorem reverse_columns (v w : H.E) :
    D.reverse.operator (D.source v + D.image w) =
      D.cosine v + D.sine w + D.image (-D.sine v + D.cosine w) := by
  simpa only [reverse, neg_apply, sub_neg_eq_add] using D.reverse.operator_columns v w

private theorem cancel_columns (v w : H.E) :
    D.reverse.operator (D.operator (D.source v + D.image w)) = D.source v + D.image w := by
  let a := D.cosine v - D.sine w
  let b := D.sine v + D.cosine w
  have ha : D.source a = a := by
    rw [map_sub, show D.source (D.cosine v) = D.cosine v from DFunLike.congr_fun D.source_cosine v,
      show D.source (D.sine w) = D.sine w from DFunLike.congr_fun D.source_sine w]
  have hCS (u : H.E) : D.cosine (D.sine u) = D.sine (D.cosine u) :=
    DFunLike.congr_fun D.commutation.eq u
  have hcircle (u : H.E) : D.cosine (D.cosine u) + D.sine (D.sine u) = D.source u :=
    DFunLike.congr_fun D.circle u
  rw [D.operator_columns]
  change D.reverse.operator (a + D.image b) = _
  rw [← ha, D.reverse_columns]
  have h₁ : D.cosine a + D.sine b = D.source v := by
    dsimp only [a, b]
    rw [map_sub, map_add, hCS, ← hcircle]
    abel
  have h₂ : -D.sine a + D.cosine b = D.source w := by
    dsimp only [a, b]
    rw [map_sub, map_add, hCS, ← hcircle]
    abel
  rw [h₁, h₂]
  exact congrArg (D.source v + ·) (DFunLike.congr_fun D.image_supported w)

private theorem cancel (v : H.E) : D.reverse.operator (D.operator v) = v := by
  let w := D.source v + D.image (D.image.adjoint v)
  let z := v - w
  have hsum : z + w = v := sub_add_cancel _ _
  have hz : D.source z = 0 ∧ D.image.adjoint z = 0 := by
    obtain ⟨hq, hi⟩ := D.coordinates v (D.image.adjoint v)
    change D.source (v - w) = 0 ∧ D.image.adjoint (v - w) = 0
    constructor
    · rw [map_sub, hq, sub_self]
    · rw [map_sub, hi, sub_eq_zero]
      exact (DFunLike.congr_fun (show D.source * D.image.adjoint = D.image.adjoint by
        simpa only [star_mul, D.sourceProjection.isSelfAdjoint.star_eq, star_eq_adjoint] using
          congrArg star D.image_supported) v).symm
  rw [← hsum, map_add, map_add, D.operator_rest hz.1 hz.2, D.reverse.operator_rest hz.1 hz.2,
    show D.reverse.operator (D.operator w) = w from D.cancel_columns _ _]

/-- Both product orders are the identity on the ambient space. -/
theorem operator_inverse :
    D.operator.adjoint * D.operator = 1 ∧ D.operator * D.operator.adjoint = 1 := by
  rw [D.operator_adjoint]
  constructor
  · ext v
    exact D.cancel v
  · ext v
    change D.operator (D.reverse.operator v) = v
    simpa only [D.reverse_reverse] using D.reverse.cancel v

/-- The unitary includes inactive labels and the full orthogonal complement. -/
def unitary : QG.ScalarModel.Unitary H H :=
  LinearIsometryEquiv.ofSurjective
    (D.operator.toLinearMap.isometryOfInner fun v w => by
      change ⟪D.operator v, D.operator w⟫_ℂ = ⟪v, w⟫_ℂ
      rw [← D.operator.adjoint_inner_right]
      change ⟪v, (D.operator.adjoint * D.operator) w⟫_ℂ = ⟪v, w⟫_ℂ
      rw [D.operator_inverse.1, one_apply_eq_self])
    fun v => ⟨D.operator.adjoint v, DFunLike.congr_fun D.operator_inverse.2 v⟩

theorem unitary_apply (v : H.E) : D.unitary v = D.operator v := rfl

theorem unitary_symm_apply (v : H.E) : D.unitary.symm v = D.reverse.operator v := by
  apply D.unitary.injective
  rw [LinearIsometryEquiv.apply_symm_apply, D.unitary_apply, ← D.operator_adjoint]
  exact (DFunLike.congr_fun D.operator_inverse.2 v).symm

/-- Cosine one and sine zero on an unused entrance label give the identity
on both of its columns. -/
theorem fixes_inactive (v : H.E) (hc : D.cosine v = D.source v) (hs : D.sine v = 0) :
    D.unitary (D.source v) = D.source v ∧ D.unitary (D.image v) = D.image v := by
  rw [D.unitary_apply, D.unitary_apply]
  constructor
  · simpa only [map_zero, add_zero, sub_zero, zero_add, hc, hs]
      using D.operator_columns v 0
  · simpa only [map_zero, add_zero, sub_zero, zero_add, sub_zero, hc, hs,
      show D.image (D.source v) = D.image v from DFunLike.congr_fun D.image_supported v]
      using D.operator_columns 0 v

/-- Both signs respect an additive symmetry intertwining the two copies and
the real angle multipliers. The symmetry can be conjugate-linear. -/
theorem intertwines (T : H.E →+ H.E)
    (hQ : ∀ v, D.source (T v) = T (D.source v))
    (hI : ∀ v, D.image (T v) = T (D.image v))
    (hI' : ∀ v, D.image.adjoint (T v) = T (D.image.adjoint v))
    (hC : ∀ v, D.cosine (T v) = T (D.cosine v))
    (hS : ∀ v, D.sine (T v) = T (D.sine v)) (v : H.E) :
    D.unitary (T v) = T (D.unitary v) ∧ D.unitary.symm (T v) = T (D.unitary.symm v) := by
  have h : ∀ v, D.unitary (T v) = T (D.unitary v) := by
    intro u
    simp only [D.unitary_apply, operator, activeProjection, add_apply, sub_apply, mul_apply_eq_comp,
      one_apply_eq_self, hQ, hI, hI', hC, hS, T.map_add, T.map_sub]
    congr 1
    rw [← T.map_add, hI]
  refine ⟨h v, D.unitary.injective ?_⟩
  rw [D.unitary.apply_symm_apply, h, D.unitary.apply_symm_apply]

end ClockRotationData

end QG.Scalar.Microscopic
