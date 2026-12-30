import QG.Spectral.FormDomain
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! A bounded coercive form on a compactly embedded domain has a compact spectral realization. -/

noncomputable section

open scoped InnerProductSpace NNReal
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert}

/-- Pull a bounded coercive form through the positive square root of its Riesz map.
The form and the operator graph are identified on the range of the original embedding. -/
theorem compactCoerciveFormSpectrum (K P : Op H) (hK : IsSelfAdjoint K)
    (hKc : IsCompactOperator K) (hKi : Function.Injective K) (hKd : DenseRange K)
    (hP : IsSelfAdjoint P) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : H.E, c * ‖x‖ ^ 2 ≤ (⟪x, P x⟫_ℂ).re) :
    ∃ S : Spectrum H, S.nonnegative ∧ IsCompactOperator (S.bounded (inverseShift id)) ∧
      S.root.domain = K.range ∧
      (∀ x y b, S.form (K x) (K y) b ↔ ⟪x, P y⟫_ℂ = b) ∧
      (∀ x y, Graph S.operator (K x) y ↔ P x = K y) := by
  have hleft (x : H.E) : ⟪P x, x⟫_ℂ = ⟪x, P x⟫_ℂ := hP.isSymmetric x x
  have hpos : 0 ≤ P := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hP, fun x => ?_⟩
    change 0 ≤ (⟪P x, x⟫_ℂ).re
    rw [hleft]
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer x)
  have hPu : IsUnit P := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map P
      (c := ⟨c, hc.le⟩) (by exact_mod_cast hc) fun x => ?_
    change ‖x‖ ^ 2 * c ≤ ‖⟪P x, x⟫_ℂ‖
    rw [mul_comm, hleft]
    exact (hcoer x).trans (Complex.re_le_norm _)
  obtain ⟨U, hU⟩ := (CFC.isUnit_sqrt_iff P hpos).mpr hPu
  let L : Op H := U
  let M : Op H := ↑U⁻¹
  have hL : L = CFC.sqrt P := hU
  have hLa : IsSelfAdjoint L := by
    rw [hL]
    exact (CFC.sqrt_nonneg P).isSelfAdjoint
  have hMa : M.adjoint = M := by
    have hstar : star U = U := Units.ext hLa.star_eq
    change star (↑U⁻¹ : Op H) = ↑U⁻¹
    rw [← Units.coe_star_inv, hstar]
  have hML (x : H.E) : M (L x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : Op H => R x) (Units.inv_mul U)
  have hLM (x : H.E) : L (M x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun R : Op H => R x) (Units.mul_inv U)
  have hLL (x : H.E) : L (L x) = P x := by
    have hsq : L * L = P := hL.symm ▸ CFC.sqrt_mul_sqrt_self P hpos
    simpa only [mul_apply_eq_comp] using congrArg (fun R : Op H => R x) hsq
  let J := K.comp M
  have hJx (x : H.E) : J (L x) = K x := by
    change K (M (L x)) = K x
    rw [hML]
  have hJr : J.range = K.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨M y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨L y, hJx y⟩
  have hJi : Function.Injective J := hKi.comp (Function.LeftInverse.injective hLM)
  have hJd : DenseRange J := by
    change Dense (J.range : Set H.E)
    rwa [hJr]
  have hJa (y : H.E) : J.adjoint y = M (K y) := by
    change (K.comp M).adjoint y = _
    rw [ContinuousLinearMap.adjoint_comp, hMa, hK.adjoint_eq, ContinuousLinearMap.comp_apply]
  obtain ⟨S, he, hnonneg, hdom, hform, hcomp⟩ :=
    compactFormSpectrum hJi hJd (show IsCompactOperator J from hKc.comp_clm M)
  refine ⟨S, hnonneg, hcomp, hdom.trans hJr, ?_, ?_⟩
  · intro x y b
    rw [← hJx x, ← hJx y, hform, ← L.adjoint_inner_right, hLa.adjoint_eq, hLL]
  · intro x y
    rw [he, formOperator_graph_eq J hJd]
    change K (M (J.adjoint y)) = K x ↔ _
    rw [hJa, hKi.eq_iff]
    constructor
    · intro h
      have hh := congrArg (fun t => L (L t)) h
      simpa only [hLM, hLL] using hh.symm
    · intro h
      rw [← h, ← hLL, hML, hML]

end QG.Spectral
