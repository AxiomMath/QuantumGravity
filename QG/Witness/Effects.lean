import QG.Recognition.Instruments
import QG.Witness.SpectralStock

/-! Theorem 2 · Binary effects of any bounded measurable function with values in [0,1],
with the positive square root on each branch. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexOrder Classical
namespace QG.Witness
open ScalarModel Recognition

structure BorelEffect (X : Type) [MeasurableSpace X] where
  f : X → ℝ
  measurable : Measurable f
  bounds : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

namespace BorelEffect

variable {H : Hilbert} {X : Type} [MeasurableSpace X]
    (a : BorelEffect X) (S : ScalarModel.Spectral H X)

def reject : BorelEffect X where
  f x := 1 - a.f x
  measurable := measurable_const.sub a.measurable
  bounds x := ⟨sub_nonneg.mpr (a.bounds x).2,sub_le_self _ (a.bounds x).1⟩

theorem bounded : IsBoundedBorel (fun x => (a.f x : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp a.measurable, 1, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (a.bounds x).1]
  exact (a.bounds x).2

theorem rootBounded : IsBoundedBorel (fun x => (Real.sqrt (a.f x) : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp a.measurable.sqrt, 1, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (a.bounds x).2

def root : Op H := S.bounded fun x => (Real.sqrt (a.f x) : ℂ)

theorem rootAdjoint : (a.root S).adjoint = a.root S := by
  rw [root, boundedAdj S a.rootBounded]
  congr 1
  funext x
  exact Complex.conj_ofReal _

theorem positive : 0 ≤ a.root S := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff'.mpr (a.rootAdjoint S)
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨h, fun x => ?_⟩
  change 0 ≤ (⟪a.root S x,x⟫_ℂ).re
  have he : ⟪a.root S x,x⟫_ℂ = ⟪x,a.root S x⟫_ℂ := h.isSymmetric x x
  rw [he, root, boundedDiag S a.rootBounded, integral_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg fun _ => Real.sqrt_nonneg _

theorem square : a.root S * a.root S = S.bounded (fun x => (a.f x : ℂ)) := by
  have he : (fun x => (Real.sqrt (a.f x) : ℂ)) * (fun x => (Real.sqrt (a.f x) : ℂ)) =
      fun x => (a.f x : ℂ) := by
    funext x
    rw [Pi.mul_apply, ← _root_.sq, ← Complex.ofReal_pow, Real.sq_sqrt (a.bounds x).1]
  apply ContinuousLinearMap.ext
  intro x
  rw [root, mul_apply_eq_comp, boundedMul S a.rootBounded a.rootBounded, he]

theorem mass (v : H.E) : ‖a.root S v‖ ^ 2 = ∫ x, a.f x ∂S.law v := by
  apply Complex.ofReal_injective
  have h := ContinuousLinearMap.isSelfAdjoint_iff'.mpr (a.rootAdjoint S)
  have he : ⟪a.root S v,a.root S v⟫_ℂ = ⟪v,a.root S (a.root S v)⟫_ℂ := h.isSymmetric _ _
  rw [← integral_complex_ofReal, ← boundedDiag S a.bounded, ← square, mul_apply_eq_comp,
    ← he, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem normalized (v : H.E) :
    ‖a.root S v‖ ^ 2 + ‖a.reject.root S v‖ ^ 2 = ‖v‖ ^ 2 := by
  let := S.finite v
  have hi : Integrable a.f (S.law v) := (bbInt _ a.bounded).re
  rw [a.mass, a.reject.mass, reject, integral_sub (integrable_const _) hi, add_sub_cancel,
    integral_const, smul_eq_mul, mul_one, lawMass]

def instrument : Instrument H H Unit Bool :=
  binaryInstrument (a.root S) (a.reject.root S) (a.normalized S)

theorem branch (b : Bool) (T : Op H) :
    ((a.instrument S).event () {b}).pull T =
      sandwich ((if b then a else a.reject).root S) T := by
  cases b <;> simp [instrument, binaryInstrument, twoBranch, selected, add_apply, sandwichZero]

theorem effect (b : Bool) :
    ((a.instrument S).event () {b}).pull 1 =
      S.bounded (fun x => ((if b then a else a.reject).f x : ℂ)) := by
  let r := if b then a else a.reject
  rw [branch, ← r.square S]
  change (r.root S).adjoint.comp ((1 : Op H).comp (r.root S)) = _
  rw [r.rootAdjoint]
  rfl

theorem probability (ρ : State H) (b : Bool) :
    ((a.instrument S).event () {b}).probability ρ =
      ∫ x, (if b then a else a.reject).f x ∂stateLaw ρ S := by
  rw [Operation.probability, a.effect, readSpectral ρ S (if b then a else a.reject).bounded,
    integral_complex_ofReal, Complex.ofReal_re]

end BorelEffect
end QG.Witness
