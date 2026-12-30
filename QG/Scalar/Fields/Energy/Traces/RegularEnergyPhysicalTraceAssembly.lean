import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceAtom
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceCutoff

/-! Finite spatial Hessian expansions contracted over the entire white basis. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

variable {Y E H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure PhysicalTraceSummand (μ : Measure Y) (E H : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  left : E →L[ℝ] Lp ℝ 2 μ
  right : E →L[ℝ] Lp ℝ 2 μ
  coefficient : E → Lp ℝ ⊤ μ
  smooth : ContDiff ℝ 2 coefficient
  firstWhite : Y → H
  secondWhite : Y → H
  firstMeasurable : AEStronglyMeasurable firstWhite μ
  secondMeasurable : AEStronglyMeasurable secondWhite μ
  firstPrice : ℝ
  secondPrice : ℝ
  firstNonneg : 0 ≤ firstPrice
  secondNonneg : 0 ≤ secondPrice
  firstBound : ∀ y, ‖firstWhite y‖ ≤ firstPrice
  secondBound : ∀ y, ‖secondWhite y‖ ≤ secondPrice

variable (A : PhysicalTraceSummand μ E H)

def PhysicalTraceSummand.profile (z : E) (y : Y) : ℝ :=
  A.left z y * A.right z y * A.coefficient z y

def PhysicalTraceSummand.integral (U : E →L[ℝ] H →L[ℝ] H) (z : E) : ℝ :=
  ∫ y, A.profile z y * ⟪A.firstWhite y, signedLocalCovariance (U z) (A.secondWhite y)⟫_ℝ ∂μ

def PhysicalTraceSummand.valuePrice (U : E →L[ℝ] H →L[ℝ] H) (z : E) : ℝ :=
  ‖A.left‖ * ‖A.right‖ * ‖z‖ ^ 2 * (A.firstPrice * A.secondPrice) * ‖A.coefficient z‖ *
    ((2 * ‖U z‖ + ‖U z‖ ^ 2) / 4)

def PhysicalTraceSummand.slopePrice (U : E →L[ℝ] H →L[ℝ] H) (z : E) : ℝ :=
  let C₀ := (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4
  let C₁ := (1 + ‖U z‖) * ‖U‖ / 2
  let A₀ := ‖A.coefficient z‖
  let A₁ := ‖fderiv ℝ A.coefficient z‖
  ‖A.left‖ * ‖A.right‖ * (A.firstPrice * A.secondPrice) *
    (2 * ‖z‖ * A₀ * C₀ + ‖z‖ ^ 2 * (A₁ * C₀ + A₀ * C₁))

def PhysicalTraceSummand.secondPriceBound (U : E →L[ℝ] H →L[ℝ] H) (z : E) : ℝ :=
  let C₀ := (2 * ‖U z‖ + ‖U z‖ ^ 2) / 4
  let C₁ := (1 + ‖U z‖) * ‖U‖ / 2
  let C₂ := ‖U‖ ^ 2 / 2
  let A₀ := ‖A.coefficient z‖
  let A₁ := ‖fderiv ℝ A.coefficient z‖
  let A₂ := ‖iteratedFDeriv ℝ 2 A.coefficient z‖
  ‖A.left‖ * ‖A.right‖ * (A.firstPrice * A.secondPrice) *
    (2 * A₀ * C₀ + 4 * ‖z‖ * (A₁ * C₀ + A₀ * C₁) +
      ‖z‖ ^ 2 * (A₂ * C₀ + 2 * A₁ * C₁ + A₀ * C₂))

private theorem physicalTrace_atom {p q : Y → H}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    (b : HilbertBasis ℕ ℝ H) (U : H →L[ℝ] H) (i : ℕ) {a : Y → ℝ} (ha : Integrable a μ)
    {M N : ℝ} (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N) :
    Integrable (fun y => a y * registeredTraceWhite_column b U (p y) (q y) i) μ := by
  let K := (1 + 2 * ‖U‖ ^ 2) * (M ^ 2 + N ^ 2) / 8
  have hp' (v : H) : AEStronglyMeasurable (fun y => ⟪p y, v⟫_ℝ) μ := hp.inner (aestronglyMeasurable_const (b := v))
  have hq' (v : H) : AEStronglyMeasurable (fun y => ⟪q y, v⟫_ℝ) μ := hq.inner (aestronglyMeasurable_const (b := v))
  have hm : AEStronglyMeasurable
      (fun y => a y * registeredTraceWhite_column b U (p y) (q y) i) μ :=
    ha.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul
      ((((hp' (U (b i))).mul (hq' (b i))).add ((hp' (b i)).mul (hq' (U (b i))))).add
        ((hp' (U (b i))).mul (hq' (U (b i))))))
  apply (ha.norm.mul_const K).mono' hm
  refine .of_forall fun y => ?_
  rw [norm_mul]
  gcongr
  have h := registeredTraceWhite_norm_sum_le b U (p y) (q y) {i}
  rw [Finset.sum_singleton] at h
  exact h.trans (by
    dsimp only [K]
    gcongr
    · exact hpM y
    · exact hqN y)

/-- Simultaneous smoothness, exact white-basis identification and quantitative
bounds for a finite spatial expansion. The hypothesis identifies the Hessian
at a point only, so the result also applies on a restricted physical germ. -/
theorem physicalTrace_finite_assembly {I : Type*} [Fintype I]
    (A : I → PhysicalTraceSummand μ E H) (U : E →L[ℝ] H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) (z : E) (hessian : Y → H → H → ℝ)
    (hH : ∀ u v : H, ∀ᵐ y ∂μ, hessian y u v =
      ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ) :
    let C (w : E) := ∑ a, (A a).integral U w
    let W (i : ℕ) (y : Y) := (4 : ℝ)⁻¹ *
      (hessian y (U z (b i)) (b i) + hessian y (b i) (U z (b i)) +
        hessian y (U z (b i)) (U z (b i)))
    ContDiff ℝ 2 C ∧ HasSum (fun i => ∫ y, W i y ∂μ) (C z) ∧
      ‖C z‖ ≤ ∑ a, (A a).valuePrice U z ∧
      ‖fderiv ℝ C z‖ ≤ ∑ a, (A a).slopePrice U z ∧
      ‖iteratedFDeriv ℝ 2 C z‖ ≤ ∑ a, (A a).secondPriceBound U z := by
  intro C W
  have hA (a : I) := physicalTrace_rankOne (A a).left (A a).right (A a).coefficient (A a).smooth U
    (A a).firstMeasurable (A a).secondMeasurable (A a).firstNonneg (A a).secondNonneg
    (A a).firstBound (A a).secondBound b z
  have hC (a : I) : ContDiff ℝ 2 ((A a).integral U) := (hA a).1
  refine ⟨ContDiff.sum fun a _ => hC a, ?_, ?_, ?_, ?_⟩
  · let x (a : I) (i : ℕ) (y : Y) :=
      (A a).profile z y * registeredTraceWhite_column b (U z) ((A a).firstWhite y) ((A a).secondWhite y) i
    have hSum (a : I) : HasSum (fun i => ∫ y, x a i y ∂μ) ((A a).integral U z) := (hA a).2.1
    have hInt (a : I) (i : ℕ) : Integrable (x a i) μ := physicalTrace_atom
      (A a).firstMeasurable (A a).secondMeasurable b (U z) i
      (registeredTrace_pair_integrable μ ((A a).left z) ((A a).right z) ((A a).coefficient z))
      (A a).firstBound (A a).secondBound
    have hW (i : ℕ) : W i =ᵐ[μ] fun y => ∑ a, x a i y := by
      filter_upwards [hH (U z (b i)) (b i), hH (b i) (U z (b i)), hH (U z (b i)) (U z (b i))]
        with y h₁ h₂ h₃
      simp only [W, x, h₁, h₂, h₃, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold registeredTraceWhite_column
      ring
    have hIntegral (i : ℕ) : ∫ y, W i y ∂μ = ∑ a, ∫ y, x a i y ∂μ := by
      rw [integral_congr_ae (hW i)]
      exact integral_finsetSum _ (fun a _ => hInt a i)
    simp_rw [hIntegral]
    exact hasSum_sum fun a _ => hSum a
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (hA a).2.2.1)
  · rw [← norm_iteratedFDeriv_one]
    change ‖iteratedFDeriv ℝ 1 (fun w => ∑ a, (A a).integral U w) z‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hC a).contDiffAt.of_le (by decide))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [norm_iteratedFDeriv_one]
      exact (hA a).2.2.2.1)
  · change ‖iteratedFDeriv ℝ 2 (fun w => ∑ a, (A a).integral U w) z‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hC a).contDiffAt)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (hA a).2.2.2.2)

end QG.Scalar.Fields
