import QG.Scalar.Geometry.MassVariation.MassRayStrongLinearInverse
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The order-six implicit-function step with the actual weak Hessian
and the exact strong restriction established at each entrance. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff InnerProductSpace Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance strongResidualIFTCoefficientExponent (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) := by
  constructor
  rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_div]

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The actual weak saddle inverse solves the strong residual on a
parameter neighborhood, allowing simultaneously changing the time,
physical translation and any other parameters in the coefficient jets. -/
theorem continuation_centre_strong_residual_parametric
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action BH.units (A.y t) 0) (A.a t) C)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {n : ℕ∞ω} (hn : n ≠ 0)
    (F : X × StrongAux → StrongAux) (q : X) (p : StrongAux)
    (hF : ContDiffAt ℝ n F (q,p)) (h0 : F (q,p) = 0)
    (hD : ∀ u : StrongAux, strongAuxiliaryForget ((fderiv ℝ F (q,p) ∘L ContinuousLinearMap.inr ℝ X StrongAux) u) =
      weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u)) :
    ∃ Z : X → StrongAux, Z q = p ∧ ContDiffAt ℝ n Z q ∧
      (∀ᶠ r in 𝓝 q, F (r,Z r) = 0) ∧
      (∀ᶠ q in 𝓝 (q,p), F q = 0 ↔ Z q.1 = q.2) := by
  obtain ⟨T,hT,_,T₆,hT₆,_,_⟩ := continuation_centre_hessian_strong_linear_inverse A t hC
  have he : fderiv ℝ F (q,p) ∘L ContinuousLinearMap.inr ℝ X StrongAux = T₆.toContinuousLinearMap := by
    ext u : 1
    apply strongAuxiliaryForget_injective
    rw [hD u, ContinuousLinearEquiv.coe_coe, hT₆ u, ← hT, ContinuousLinearEquiv.coe_coe]
  have hinv : (fderiv ℝ F (q,p) ∘L ContinuousLinearMap.inr ℝ X StrongAux).IsInvertible := by
    rw [he]
    exact ⟨T₆, rfl⟩
  let G := hF.implicitFunction hn hinv
  refine ⟨G, hF.implicitFunction_apply_self hn hinv,
    hF.contDiffAt_implicitFunction hn hinv, ?_, ?_⟩
  · exact (hF.eventually_apply_implicitFunction hn hinv).mono fun _ h => h.trans h0
  · simpa only [h0] using hF.eventually_apply_eq_iff_implicitFunction hn hinv

/-- Once the canonical strong residual is C⁴ and its partial derivative
forgets to the actual weak Hessian at the stationary entrance, that exact
equation has a unique local strong C⁴ graph. -/
theorem continuation_centre_strong_residual_implicit
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action BH.units (A.y t) 0) (A.a t) C)
    (F : ℝ × StrongAux → StrongAux) (p : StrongAux)
    (hF : ContDiffAt ℝ 4 F (0,p)) (h0 : F (0,p) = 0)
    (hD : ∀ u : StrongAux, strongAuxiliaryForget ((fderiv ℝ F (0,p) ∘L ContinuousLinearMap.inr ℝ ℝ StrongAux) u) =
      weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u)) :
    ∃ Z : ℝ → StrongAux, Z 0 = p ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ r in 𝓝 0, F (r,Z r) = 0) ∧
      (∀ᶠ q in 𝓝 (0,p), F q = 0 ↔ Z q.1 = q.2) := by
  exact continuation_centre_strong_residual_parametric A t hC (by norm_num) F 0 p hF h0 hD

end QG.Scalar.Geometry.Dirichlet
