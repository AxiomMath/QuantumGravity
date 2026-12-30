import QG.Scalar.BlackHoles.Microscopic.AngularPacking.DefectCopies

/-! The positive square-root defect respects the reflected conjugate chart.
This uses the actual positive square root, with the same choice on both
sides. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

/-- Conjugation of a complex-linear bounded operator by an antiunitary
equivalence is again complex-linear. -/
private def conjugateOp (M : H.E ≃ₗᵢ⋆[ℂ] H.E) (T : Op H) : Op H :=
  ContinuousLinearEquiv.arrowCongrSL
    (σ₁₄ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ)
    M.toContinuousLinearEquiv M.toContinuousLinearEquiv T

private theorem conjugateOp_apply (M : H.E ≃ₗᵢ⋆[ℂ] H.E) (T : Op H) (v : H.E) :
    conjugateOp M T (M v) = M (T v) := by
  change M (T (M.symm (M v))) = M (T v)
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Adjoints intertwine across the same reflected chart as the supplied
operators. -/
theorem antiunitary_adjoint (M : H.E ≃ₗᵢ⋆[ℂ] H.E)
    (hM : ∀ v w : H.E, ⟪M v, M w⟫_ℂ = conj ⟪v, w⟫_ℂ)
    {T U : Op H} (h : ∀ v, U (M v) = M (T v)) (v : H.E) :
    U.adjoint (M v) = M (T.adjoint v) := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x, rfl⟩ := M.surjective z
  rw [U.adjoint_inner_right, h, hM, hM, T.adjoint_inner_right]

/-- The mate of the omitted norm is the omitted norm on the reflected
chart, by uniqueness of the positive square root. -/
theorem DefectData.root_mate (D E : DefectData H) (M : H.E ≃ₗᵢ⋆[ℂ] H.E)
    (hM : ∀ v w : H.E, ⟪M v, M w⟫_ℂ = conj ⟪v, w⟫_ℂ)
    (hQ : ∀ v, E.source (M v) = M (D.source v))
    (hA : ∀ v, E.admitted (M v) = M (D.admitted v)) (v : H.E) :
    E.root (M v) = M (D.root v) := by
  let L := conjugateOp M D.root
  have hL (w : H.E) : L (M w) = M (D.root w) := conjugateOp_apply M D.root w
  have hp : 0 ≤ L := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro u
    obtain ⟨w, rfl⟩ := M.surjective u
    rw [hL, hM]
    have hpos := (ContinuousLinearMap.isPositive_iff_complex D.root).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp D.root_nonnegative) w
    rw [← hpos.1, Complex.conj_ofReal]
    change ((Complex.ofReal (⟪D.root w, w⟫_ℂ).re).re : ℂ) =
        Complex.ofReal (⟪D.root w, w⟫_ℂ).re ∧
      0 ≤ (Complex.ofReal (⟪D.root w, w⟫_ℂ).re).re
    simp only [Complex.ofReal_re, true_and]
    exact hpos.2
  have hs : L * L = E.source - E.admitted.adjoint * E.admitted := by
    ext u
    obtain ⟨w, rfl⟩ := M.surjective u
    change L (L (M w)) = E.source (M w) - E.admitted.adjoint (E.admitted (M w))
    rw [hL, hL, hQ, hA, antiunitary_adjoint M hM hA, ← map_sub]
    exact congrArg M (DFunLike.congr_fun D.root_sq w)
  have he : E.root = L := CFC.sqrt_unique hs hp
  rw [he, hL]

/-- The completed 8r column on the reverse side is the mate of the full
forward column, including vectors rejected by all tests. -/
theorem DefectData.second_mate (D E : DefectData H) (M : H.E ≃ₗᵢ⋆[ℂ] H.E)
    (hM : ∀ v w : H.E, ⟪M v, M w⟫_ℂ = conj ⟪v, w⟫_ℂ)
    (hQ : ∀ v, E.source (M v) = M (D.source v))
    (hA : ∀ v, E.admitted (M v) = M (D.admitted v))
    (hD : ∀ v, E.reserve (M v) = M (D.reserve v)) (v : H.E) :
    E.second (M v) = M (D.second v) := by
  change E.admitted (M v) + E.reserve (E.root (M v)) = M (D.admitted v + D.reserve (D.root v))
  rw [hA, D.root_mate E M hM hQ hA, hD, map_add]

end QG.Scalar.Microscopic
