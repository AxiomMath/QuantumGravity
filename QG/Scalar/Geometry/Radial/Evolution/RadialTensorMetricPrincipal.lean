import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalFree
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricDirection

/-! Physical TT commutators of the tensor configuration-gradient
principal products on compact radial dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private tensor_principal_product_of_coefficient from QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalFree

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A tensor gradient row contains one wave product and three shift
products. The index `none` denotes the wave term. -/
def radialTensorMetricPrincipal (A : Canonical.BH.Continuation g J) (t : ℝ)
    (y : Amp) (l : List Axis) (a : Axis) (b : Option Axis) : Metric3 :=
  fun x => Matrix.of fun i j =>
    match b with
    | none => radialPrincipalWeight A t x (tt i j) none *
        partialD (radialFreeTensorWord y l none (i,j)) a x
    | some k => (A.a t).2.2 k x * partialD (radialFreeTensorWord y l (some a) (i,j)) k x

/-- Both kinds of actual tensor gradient products belong to physical
Lebesgue L² on smooth free input. Projecting them changes each tensor
entry by at most a common compact-date constant times the input
norm at the same fixed order. The bound is uniform over all words through that order. -/
theorem radial_tensor_metric_principal_commutators_at_order
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ {y : Amp}, SmoothEnergy y →
      ∀ (l : List Axis), l.length ≤ m → ∀ (a : Axis) (b : Option Axis),
      let F := radialTensorMetricPrincipal A t y l a b
      ∃ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
        ∀ r : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 F hF) -
          spatialTensorL2 F hF) r‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * xNorm m y)) := by
  obtain ⟨D₁, hD₁, hShift⟩ := radial_auxiliary_screen_commutator_on_compact A hK 0
  obtain ⟨D₂, hD₂, hWave⟩ := radial_wave_coefficient_commutator_on_compact A hK (1 / 2)
  let D := max D₁ D₂
  refine ⟨D, hD₁.trans (le_max_left _ _), fun t ht y hy l hl a b => ?_⟩
  cases b with
  | none =>
    obtain ⟨d, hd, hd₁, he, hP⟩ := hWave t ht
    have ha : (fun x => radialPrincipalWeight A t x (tt a a) none) =
        fun x => 1 + inverseReal d x := by
      funext x
      have h := congrFun he x
      rw [(radial_wave_coefficient_physical_readout A t x).1] at h
      change (1 + (A.a t).2.1 x) * conf (A.D t) ‖x‖ ^ 2 = _
      linarith only [h]
    apply tensor_principal_product_of_coefficient hy l hl none a _ 1
      (hD₂.trans (le_max_right _ _)) hd hd₁ ha
    intro u p q hu hMem
    obtain ⟨hMem', hBound⟩ := hP u p q a false hu hMem
    exact ⟨hMem', hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)⟩
  | some k =>
    obtain ⟨d, hd, hd₁, he, hP⟩ := hShift t ht (true,some k)
    have ha : (A.a t).2.2 k = fun x => 0 + inverseReal d x := by
      simpa only [auxiliarySlot, zero_add] using he
    apply tensor_principal_product_of_coefficient hy l hl (some a) k _ 0
      (hD₁.trans (le_max_left _ _)) hd hd₁ ha
    intro u p q hu hMem
    have hP' := hP u p q k false hu
    simp only [radialScreenWeight, pow_zero, Complex.ofReal_one, one_mul] at hP'
    obtain ⟨hMem', hBound⟩ := hP' hMem
    exact ⟨hMem', hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)⟩

theorem radial_tensor_metric_principal_commutators_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ {y : Amp}, SmoothEnergy y →
      ∀ (l : List Axis), l.length ≤ 6 → ∀ (a : Axis) (b : Option Axis),
      let F := radialTensorMetricPrincipal A t y l a b
      ∃ hF : ∀ i j, MemLp (fun x => F x i j) 2 volume,
        ∀ r : RadialTensorIndex, ‖(spatialTT.starProjection (spatialTensorL2 F hF) -
          spatialTensorL2 F hF) r‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * (2 * xNorm 6 y)) :=
  radial_tensor_metric_principal_commutators_at_order A hK 6

end QG.Scalar.Geometry.Dirichlet
