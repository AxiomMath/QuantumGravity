import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolarization

/-! Third-order grazing tensor modulation with a compact Schwartz remainder. -/

noncomputable section

open QG.ScalarModel
open scoped BigOperators ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev Aperture := 𝓢(Space3, ℂ)
private abbrev Expansion := ℂ × Aperture
private abbrev Parameters := ℂ × Space3 × Space3 × Aperture

private def coordinateCLM (i : Axis) : Space3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)

private def angularCLM (i j : Axis) : Space3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (Null.crossMatrix x i j : ℂ)
      map_add' := fun x z => by
        fin_cases i <;> fin_cases j <;>
          simp [Null.crossMatrix, PiLp.add_apply] <;> abel
      map_smul' := fun a x => by
        fin_cases i <;> fin_cases j <;>
          simp [Null.crossMatrix, PiLp.smul_apply, smul_eq_mul, Complex.real_smul] }

private theorem angularCLM_apply (i j : Axis) (x : Space3) :
    angularCLM i j x = (Null.crossMatrix x i j : ℂ) := rfl

private def positionOp (A : Space3 →L[ℝ] ℂ) : Aperture →L[ℂ] Aperture :=
  SchwartzMap.smulLeftCLM ℂ A

private theorem positionOp_apply (A : Space3 →L[ℝ] ℂ) (g : Aperture) (x : Space3) :
    positionOp A g x = A x * g x :=
  SchwartzMap.smulLeftCLM_apply_apply A.hasTemperateGrowth g x

private def derivativeOp (i : Axis) : Aperture →L[ℂ] Aperture :=
  LineDeriv.lineDerivOpCLM ℂ Aperture (axis i)

private theorem derivativeOp_apply (i : Axis) (g : Aperture) (x : Space3) :
    derivativeOp i g x = grazingD i g x := rfl

/-- Evaluation of the pair consisting of the leading coefficient and the
Schwartz coefficient of the first power of the small parameter. -/
private def expansionValue (s : ℂ) (f : Aperture) : Expansion →ₗ[ℂ] Aperture where
  toFun a := a.1 • f + s • a.2
  map_add' a b := by change (a.1 + b.1) • f + s • (a.2 + b.2) = _; module
  map_smul' c a := by change (c * a.1) • f + s • (c • a.2) = c • (a.1 • f + s • a.2); module

private theorem expansionValue_apply (s : ℂ) (f : Aperture) (a : Expansion) :
    expansionValue s f a = a.1 • f + s • a.2 := rfl

private theorem continuous_expansionValue :
    Continuous (fun z : Parameters × Expansion => expansionValue z.1.1 z.1.2.2.2 z.2) := by
  simp only [expansionValue_apply]
  fun_prop

/-- Apply the affine operator `a + s B` to an expansion. -/
private def affine (B : Aperture →L[ℂ] Aperture) (s a : ℂ) (f : Aperture) (u : Expansion) :
    Expansion :=
  (a * u.1, a • u.2 + B (expansionValue s f u))

private theorem affine_value (B : Aperture →L[ℂ] Aperture) (s a : ℂ)
    (f : Aperture) (u : Expansion) :
    expansionValue s f (affine B s a f u) =
      a • expansionValue s f u + s • B (expansionValue s f u) := by
  simp only [affine, expansionValue_apply]
  abel_nf
  module

private theorem continuous_affine {X : Type*} [TopologicalSpace X]
    (B : Aperture →L[ℂ] Aperture) {s a : X → ℂ} {f : X → Aperture} {u : X → Expansion}
    (hs : Continuous s) (ha : Continuous a) (hf : Continuous f) (hu : Continuous u) :
    Continuous (fun x => affine B (s x) (a x) (f x) (u x)) := by
  simp only [affine, expansionValue_apply]
  fun_prop

private def mulPosition (z : Parameters) (A : Space3 →L[ℝ] ℂ) (u : Expansion) : Expansion :=
  affine (positionOp A) z.1 (A z.2.1) z.2.2.2 u

private def derivative (z : Parameters) (i : Axis) (u : Expansion) : Expansion :=
  affine (derivativeOp i) z.1 (Complex.I * coordinateCLM i z.2.2.1) z.2.2.2 u

private def lower (z : Parameters) (u : Expansion) : Expansion :=
  (0, (2 * z.1) • expansionValue z.1 z.2.2.2 u)

/-- Restore the phase and reserve two inverse powers of the scale for each
remaining differentiation. -/
private def physical (l : ℝ) (y p : Space3) (f : Aperture) (k : ℕ) (x : Space3) :
    Expansion →ₗ[ℂ] ℂ where
  toFun a := pilotGrazingModulate l y p
    ((((l : ℂ)⁻¹ ^ 2) ^ k) • expansionValue (l : ℂ)⁻¹ f a) x
  map_add' a b := by
    simp [pilotGrazingModulate, mul_add]
  map_smul' c a := by
    simp [pilotGrazingModulate]
    ring

private theorem physical_apply (l : ℝ) (y p : Space3) (f : Aperture)
    (k : ℕ) (x : Space3) (u : Expansion) :
    physical l y p f k x u =
      grazingCarrierPhase (l^2 • p) (x-y) *
        (((l : ℂ)⁻¹ ^ 2) ^ k * expansionValue (l : ℂ)⁻¹ f u (l • (x-y))) := rfl

private theorem physical_position {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (k : ℕ) (A : Space3 →L[ℝ] ℂ) (u : Expansion) (x : Space3) :
    physical l y p f k x (mulPosition ((l : ℂ)⁻¹, y, p, f) A u) =
      A x * physical l y p f k x u := by
  have hCL : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hAx : A x = A y + (l : ℂ)⁻¹ * A (l • (x-y)) := by
    rw [map_smul, Complex.real_smul, map_sub, ← mul_assoc, inv_mul_cancel₀ hCL, one_mul]
    ring
  simp only [mulPosition, physical_apply, affine_value, add_apply,
    smul_apply, smul_eq_mul, positionOp_apply]
  rw [hAx]
  ring

private theorem physical_partial {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (k : ℕ) (i : Axis) (u : Expansion) (x : Space3) :
    physical l y p f k x (derivative ((l : ℂ)⁻¹, y, p, f) i u) =
      grazingD i (fun X => physical l y p f (k + 1) X u) x := by
  have hCL : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  change _ = grazingD i (pilotGrazingModulate l y p
    (((l : ℂ)⁻¹ ^ 2) ^ (k + 1) • expansionValue (l : ℂ)⁻¹ f u)) x
  rw [pilotGrazingModulate_partial]
  simp only [derivative, physical_apply, affine_value, add_apply,
    smul_apply, smul_eq_mul, ← derivativeOp_apply, map_smul, pow_succ]
  field_simp
  simp only [show coordinateCLM i p = (p i : ℂ) from rfl]
  ring

private theorem physical_lower (l : ℝ) (y p : Space3)
    (f : Aperture) (k : ℕ) (u : Expansion) (x : Space3) :
    physical l y p f k x (lower ((l : ℂ)⁻¹, y, p, f) u) =
      2 * physical l y p f (k + 1) x u := by
  simp only [lower, physical_apply, expansionValue_apply, zero_smul, zero_add,
    smul_apply, smul_eq_mul, pow_succ]
  ring

private def euler (z : Parameters) (u : Expansion) : Expansion :=
  ∑ i : Axis, mulPosition z (coordinateCLM i) (derivative z i u)

private def angular (z : Parameters) (i : Axis) (u : Expansion) : Expansion :=
  ∑ j : Axis, mulPosition z (angularCLM i j) (derivative z j u)

private def laplace (z : Parameters) (u : Expansion) : Expansion :=
  ∑ i : Axis, derivative z i (derivative z i u)

private def tensor (i j : Axis) (z : Parameters) : Expansion :=
  let u : Expansion := (1, 0)
  let v := lower z u + euler z u
  let w := laplace z u
  derivative z i (angular z j v) + derivative z j (angular z i v) -
    (mulPosition z (coordinateCLM i) (angular z j w) +
      mulPosition z (coordinateCLM j) (angular z i w))

private theorem coordinateCLM_apply (i : Axis) (x : Space3) :
    coordinateCLM i x = (x i : ℂ) := rfl

private theorem physical_euler {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (k : ℕ) (u : Expansion) (x : Space3) :
    physical l y p f k x (euler ((l : ℂ)⁻¹, y, p, f) u) =
      grazingEuler (fun X => physical l y p f (k + 1) X u) x := by
  simp only [euler, map_sum, physical_position hl, physical_partial hl,
    coordinateCLM_apply, grazingEuler, grazingCoordinate]

private theorem physical_angular {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (k : ℕ) (i : Axis) (u : Expansion) (x : Space3) :
    physical l y p f k x (angular ((l : ℂ)⁻¹, y, p, f) i u) =
      grazingAngular i (fun X => physical l y p f (k + 1) X u) x := by
  simp only [angular, map_sum, physical_position hl, physical_partial hl,
    angularCLM_apply, grazingAngular]

private theorem physical_laplace {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (k : ℕ) (u : Expansion) (x : Space3) :
    physical l y p f k x (laplace ((l : ℂ)⁻¹, y, p, f) u) =
      grazingLaplace (fun X => physical l y p f (k + 2) X u) x := by
  simp only [laplace, map_sum, physical_partial hl, grazingLaplace]

private theorem physical_tensor {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (i j : Axis) (x : Space3) :
    pilotGrazingModulate l y p (expansionValue (l : ℂ)⁻¹ f (tensor i j ((l : ℂ)⁻¹, y, p, f))) x =
      grazingPolynomialTensor i j (pilotGrazingModulate l y p (((l : ℂ)⁻¹ ^ 6) • f)) x := by
  have hInput (X : Space3) : physical l y p f 3 X (1, 0) =
      pilotGrazingModulate l y p (((l : ℂ)⁻¹ ^ 6) • f) X := by
    have hp : ((l : ℂ)⁻¹ ^ 2) ^ 3 = (l : ℂ)⁻¹ ^ 6 := by rw [← pow_mul]
    simp only [physical_apply, pilotGrazingModulate, hp, expansionValue_apply,
      one_smul, smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hOut (u : Expansion) :
      physical l y p f 0 x u = pilotGrazingModulate l y p (expansionValue (l : ℂ)⁻¹ f u) x := by
    simp [physical_apply, pilotGrazingModulate]
  rw [← hOut]
  dsimp only [tensor]
  simp only [map_sub, map_add, physical_partial hl, physical_position hl,
    physical_angular hl, physical_laplace hl, physical_euler hl, physical_lower,
    coordinateCLM_apply, hInput, grazingPolynomialTensor, grazingCoordinate]
  rfl

private theorem continuous_mulPosition {X : Type*} [TopologicalSpace X]
    (A : Space3 →L[ℝ] ℂ) {z : X → Parameters} {u : X → Expansion}
    (hz : Continuous z) (hu : Continuous u) : Continuous (fun x => mulPosition (z x) A (u x)) :=
  continuous_affine (positionOp A) hz.fst (A.continuous.comp hz.snd.fst) hz.snd.snd.snd hu

private theorem continuous_derivative {X : Type*} [TopologicalSpace X]
    (i : Axis) {z : X → Parameters} {u : X → Expansion}
    (hz : Continuous z) (hu : Continuous u) : Continuous (fun x => derivative (z x) i (u x)) :=
  continuous_affine (derivativeOp i) hz.fst
    (continuous_const.mul ((coordinateCLM i).continuous.comp hz.snd.snd.fst)) hz.snd.snd.snd hu

private theorem continuous_tensor (i j : Axis) : Continuous (tensor i j) := by
  have hv : Continuous (fun z : Parameters => lower z (1, 0) + euler z (1, 0)) := by
    apply Continuous.add
    · unfold lower
      simp only [expansionValue_apply]
      fun_prop
    · unfold euler
      exact continuous_finsetSum _ fun k _ =>
        continuous_mulPosition _ continuous_id (continuous_derivative k continuous_id continuous_const)
  have hw : Continuous (fun z : Parameters => laplace z (1, 0)) := by
    exact continuous_finsetSum _ fun k _ => continuous_derivative k continuous_id
      (continuous_derivative k continuous_id continuous_const)
  have ha (k : Axis) {u : Parameters → Expansion} (hu : Continuous u) :
      Continuous (fun z => angular z k (u z)) := by
    exact continuous_finsetSum _ fun q _ =>
      continuous_mulPosition _ continuous_id (continuous_derivative q continuous_id hu)
  exact ((continuous_derivative i continuous_id (ha j hv)).add
    (continuous_derivative j continuous_id (ha i hv))).sub
    ((continuous_mulPosition _ continuous_id (ha j hw)).add
      (continuous_mulPosition _ continuous_id (ha i hw)))

private theorem sum_fst (u : Axis → Expansion) :
    (∑ i : Axis, u i).1 = ∑ i : Axis, (u i).1 :=
  map_sum (AddMonoidHom.fst ℂ Aperture) u Finset.univ

private theorem inner_coeff (y p : Space3) :
    (∑ k : Axis, (y k : ℂ) * (Complex.I * (p k : ℂ))) = Complex.I * (⟪y,p⟫_ℝ : ℂ) := by
  rw [grazingInner_coords, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul]
  ring

private theorem angular_coeff (y p : Space3) (i : Axis) :
    (∑ k : Axis, (Null.crossMatrix y i k : ℂ) * (Complex.I * (p k : ℂ))) =
      Complex.I * (grazingCross y p i : ℂ) := by
  rw [grazingCross_apply, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul]
  ring

private theorem laplace_coeff (p : Space3) :
    (∑ k : Axis, (Complex.I * (p k : ℂ)) * (Complex.I * (p k : ℂ))) = -(‖p‖ ^ 2 : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_two, mul_pow, Complex.I_sq, neg_one_mul, Complex.ofReal_pow]

private theorem euler_first (z : Parameters) (u : Expansion) :
    (euler z u).1 = (Complex.I * (⟪z.2.1,z.2.2.1⟫_ℝ : ℂ)) * u.1 := by
  simp only [euler, sum_fst, mulPosition, derivative, affine, coordinateCLM_apply]
  simp_rw [← mul_assoc _ _ u.1]
  rw [← Finset.sum_mul, inner_coeff]

private theorem angular_first (z : Parameters) (i : Axis) (u : Expansion) :
    (angular z i u).1 = (Complex.I * (grazingCross z.2.1 z.2.2.1 i : ℂ)) * u.1 := by
  simp only [angular, sum_fst, mulPosition, derivative, affine, coordinateCLM_apply, angularCLM_apply]
  simp_rw [← mul_assoc _ _ u.1]
  rw [← Finset.sum_mul, angular_coeff]

private theorem laplace_first (z : Parameters) (u : Expansion) :
    (laplace z u).1 = -(‖z.2.2.1‖ ^ 2 : ℝ) * u.1 := by
  simp only [laplace, sum_fst, derivative, affine, coordinateCLM_apply]
  simp_rw [← mul_assoc _ _ u.1]
  rw [← Finset.sum_mul, laplace_coeff]

private theorem tensor_first (i j : Axis) (z : Parameters) :
    (tensor i j z).1 = pilotGrazingOddSymbol z.2.1 z.2.2.1 i j := by
  simp only [tensor, Prod.fst_add, Prod.fst_sub, euler_first, laplace_first, lower,
    angular_first, mulPosition, derivative, affine, coordinateCLM_apply, zero_add, mul_one,
    pilotGrazingOddSymbol]
  push_cast
  ring_nf
  simp [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
  ring

attribute [local irreducible] tensor

private theorem tensor_formula {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (f : Aperture) (i j : Axis) (x : Space3) :
    grazingPolynomialTensor i j (pilotGrazingModulate l y p (((l : ℂ)⁻¹ ^ 6) • f)) x =
      pilotGrazingModulate l y p
        (pilotGrazingOddSymbol y p i j • f + (l : ℂ)⁻¹ • (tensor i j ((l : ℂ)⁻¹, y, p, f)).2) x := by
  have h := (physical_tensor hl y p f i j x).symm
  rw [expansionValue_apply, tensor_first] at h
  exact h

theorem pilotGrazingDemod {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ (l : ℝ), 1 ≤ l →
    ∀ y p : Space3, ‖y‖ ≤ R → ‖p‖ ≤ 2 → ∀ f ∈ U, ∀ i j : Axis,
    ∃ g ∈ V, ∀ x : Space3,
      grazingPolynomialTensor i j (pilotGrazingModulate l y p (((l:ℂ)⁻¹ ^ 6) • f)) x =
        pilotGrazingModulate l y p (pilotGrazingOddSymbol y p i j • f + (l:ℂ)⁻¹ • g) x := by
  let K : Set Parameters := Metric.closedBall 0 1 ×ˢ
    (Metric.closedBall 0 R ×ˢ (Metric.closedBall 0 2 ×ˢ U))
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).prod ((isCompact_closedBall (0 : Space3) R).prod
      ((isCompact_closedBall (0 : Space3) 2).prod hU))
  let W (i j : Axis) : Set Aperture := (fun z => (tensor i j z).2) '' K
  have hW (i j : Axis) : IsCompact (W i j) := hK.image (continuous_tensor i j).snd
  let V : Set Aperture := ⋃ i : Axis, ⋃ j : Axis, W i j
  have hV : IsCompact V :=
    isCompact_iUnion (f := fun i : Axis => ⋃ j : Axis, W i j) fun i =>
      isCompact_iUnion (f := W i) (hW i)
  refine ⟨V, hV, ?_⟩
  intro l hl y p hy hp f hf i j
  have hpos : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let z : Parameters := ((l : ℂ)⁻¹, y, p, f)
  have hz : z ∈ K := by
    have hs : ‖(l : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact (inv_le_one₀ hpos).mpr hl
    have hs' : (l : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hs
    have hy' : y ∈ Metric.closedBall (0 : Space3) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have hp' : p ∈ Metric.closedBall (0 : Space3) 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    exact ⟨hs', hy', hp', hf⟩
  have hg : (tensor i j z).2 ∈ W i j := ⟨z, hz, rfl⟩
  have hgV : (tensor i j z).2 ∈ V :=
    Set.mem_iUnion_of_mem (s := fun k : Axis => ⋃ q : Axis, W k q) i
      (Set.mem_iUnion_of_mem (s := W i) j hg)
  refine ⟨(tensor i j z).2, hgV, ?_⟩
  intro x
  exact tensor_formula hpos.ne' y p f i j x

end QG.Scalar.Measurements.Stations
