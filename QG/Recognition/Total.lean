import QG.Registration.Span
import QG.ScalarModel.Recognition

/-! Total families, their operator identities, and the displaced form core. -/

noncomputable section
open Filter Finsupp
open scoped InnerProductSpace Topology
namespace QG.Recognition
open ScalarModel

variable {X F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Total (v : X → F) := DenseRange (linearCombination ℂ v)

theorem totalSpan (v : X → F) : Total v ↔ Dense (Submodule.span ℂ (Set.range v) : Set F) := by
  rw [Total, DenseRange, ← LinearMap.coe_range, range_linearCombination]

theorem eqByTotal {v : X → F} (hv : Total v) {x y : F}
    (h : ∀ j, ⟪v j, x⟫_ℂ = ⟪v j, y⟫_ℂ) : x = y := by
  apply hv.eq_of_inner_right ℂ
  intro f
  simp only [linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, h]

theorem onTotal {v : X → F} (hv : Total v) {T U : F →L[ℂ] H}
    (h : ∀ j, T (v j) = U (v j)) : T = U := by
  apply ContinuousLinearMap.ext
  have e : ⇑T = ⇑U := hv.equalizer T.continuous U.continuous (by
    ext f
    simp only [Function.comp_apply, linearCombination_apply, Finsupp.sum, map_sum, map_smul, h])
  exact congrFun e

theorem unitaryOnTotal {v : X → F} (hv : Total v) {T U : F ≃ₗᵢ[ℂ] H}
    (h : ∀ j, T (v j) = U (v j)) : T = U := by
  have e := onTotal hv (T := T.toLinearIsometry.toContinuousLinearMap)
    (U := U.toLinearIsometry.toContinuousLinearMap) h
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun e x

theorem totalEquiv [CompleteSpace F] [CompleteSpace H] {v : X → F} {w : X → H}
    (hv : Total v) (hw : Total w) (hg : Matrix.gram ℂ v = Matrix.gram ℂ w) :
    ∃ U : F ≃ₗᵢ[ℂ] H, ∀ j, U (v j) = w j := by
  let e := LinearEquiv.refl ℂ (X →₀ ℂ)
  let U := e.extendOfIsometry (linearCombination ℂ v) (linearCombination ℂ w) hv hw
    (fun f => (Registration.combination_norm hg f).symm)
  refine ⟨U, fun j => ?_⟩
  have hu : U (linearCombination ℂ v (single j 1)) = linearCombination ℂ w (single j 1) :=
    LinearEquiv.extendOfIsometry_eq e _ _ _ _ _ _
  simpa only [linearCombination_single, one_smul] using hu

/-- The form norm controls the Hilbert norm. Self-adjointness supplies a
dense square-root domain. -/
theorem coreTotal {hbar : ℝ} {K : Hilbert} {D : Dynamics K hbar} (hc : FormCore D) :
    Total D.displaced := by
  apply (totalSpan _).mpr
  have hd : Dense (D.energy.root.domain : Set K.E) :=
    (D.energy.real Real.sqrt Real.continuous_sqrt.measurable).dense_domain
  apply Dense.of_closure
  apply hd.mono
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, he⟩ := hc.2 ⟨x, hx⟩ ε hε
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖x - (y : K.E)‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) he
  nlinarith

theorem continuumTotal {hbar : ℝ} (C : Continuum hbar) : Total C.D.S.column := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coreTotal C.core)).mono
  apply Submodule.span_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨[.disp z], rfl⟩

end QG.Recognition
