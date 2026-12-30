import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import QG.Canonical.CellFrame

/-! Haar projections to a joint axial weight and scalar parity. -/

noncomputable section
open Set Filter MeasureTheory AddCircle
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

abbrev AxialParameter := AddCircle (1 : ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The strongly continuous little rotation action, together with the
commuting physical scalar reflection. -/
structure AxialAction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  rotation : AxialParameter → H ≃ₗᵢ[ℂ] H
  rotation_zero : ∀ x, rotation 0 x = x
  rotation_add : ∀ a b x, rotation (a+b) x = rotation a (rotation b x)
  rotation_continuous : ∀ x, Continuous (fun a => rotation a x)
  sign : H ≃ₗᵢ[ℂ] H
  sign_involutive : ∀ x, sign (sign x) = x
  sign_rotation : ∀ a x, sign (rotation a x) = rotation a (sign x)

namespace AxialAction

def character (s : ℤ) (a : AxialParameter) : ℂ := fourier s a

private theorem character_norm (s : ℤ) (a : AxialParameter) : ‖character s a‖ = 1 :=
  Circle.norm_coe _

private theorem character_add (s : ℤ) (a b : AxialParameter) :
    character s (a + b) = character s a * character s b := by
  simp [character, fourier_apply, toCircle_add]

private theorem character_cancel (s : ℤ) (a : AxialParameter) :
    character s a * character (-s) a = 1 := by
  unfold character
  rw [← fourier_add (m := s) (n := -s)]
  simp

private def twist (U : AxialAction H) (s : ℤ) (a : AxialParameter) : H →L[ℂ] H :=
  character (-s) a • (U.rotation a).toLinearIsometry.toContinuousLinearMap

private theorem twist_apply (U : AxialAction H) (s : ℤ) (a : AxialParameter) (x : H) :
    U.twist s a x = character (-s) a • U.rotation a x := rfl

private theorem twist_norm (U : AxialAction H) (s : ℤ) (a : AxialParameter) (x : H) :
    ‖U.twist s a x‖ = ‖x‖ := by
  rw [twist_apply, norm_smul, character_norm, one_mul, (U.rotation a).norm_map]

private theorem twist_continuous (U : AxialAction H) (s : ℤ) (x : H) :
    Continuous (fun a => U.twist s a x) :=
  (fourier (-s)).continuous.smul (U.rotation_continuous x)

private theorem twist_integrable (U : AxialAction H) (s : ℤ) (x : H) :
    Integrable (fun a => U.twist s a x) haarAddCircle :=
  (U.twist_continuous s x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem twist_add (U : AxialAction H) (s : ℤ) (a b : AxialParameter) (x : H) :
    U.twist s (a + b) x = U.twist s a (U.twist s b x) := by
  simp only [twist_apply, character_add, U.rotation_add, map_smul, smul_smul]
  rw [mul_comm]

variable [CompleteSpace H]

def projection (U : AxialAction H) (s : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ a, U.twist s a x ∂haarAddCircle
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (U.twist_integrable s x) (U.twist_integrable s y)
      map_smul' := fun z x => by simp only [map_smul, integral_smul, RingHom.id_apply] }
    1 (fun x => by
      change ‖∫ a, U.twist s a x ∂haarAddCircle‖ ≤ 1 * ‖x‖
      simpa only [U.twist_norm, one_mul, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
        using norm_integral_le_integral_norm (μ := haarAddCircle) (f := fun a => U.twist s a x))

omit [CompleteSpace H] in
private theorem projection_apply (U : AxialAction H) (s : ℤ) (x : H) :
    U.projection s x = ∫ a, U.twist s a x ∂haarAddCircle := rfl

theorem rotation_projection (U : AxialAction H) (s : ℤ) (a : AxialParameter) (x : H) :
    U.rotation a (U.projection s x) = character s a • U.projection s x := by
  have h : U.twist s a (U.projection s x) = U.projection s x := by
    rw [projection_apply, ← (U.twist s a).integral_comp_comm (U.twist_integrable s x)]
    simp_rw [← U.twist_add]
    exact integral_add_left_eq_self (fun b => U.twist s b x) a
  rw [twist_apply] at h
  calc
    _ = character s a • (character (-s) a • U.rotation a (U.projection s x)) := by
      rw [smul_smul, character_cancel, one_smul]
    _ = _ := congrArg ((character s a) • ·) h

theorem projection_eq_self (U : AxialAction H) (s : ℤ) {x : H}
    (h : ∀ a, U.rotation a x = character s a • x) : U.projection s x = x := by
  rw [projection_apply]
  simp_rw [twist_apply, h, smul_smul, mul_comm (character (-s) _) _, character_cancel, one_smul]
  simp

theorem projection_commutes (U : AxialAction H) (s : ℤ)
    (T : H →L[ℂ] H) (h : ∀ a x, T (U.rotation a x) = U.rotation a (T x)) (x : H) :
    T (U.projection s x) = U.projection s (T x) := by
  rw [projection_apply, projection_apply, ← T.integral_comp_comm (U.twist_integrable s x)]
  simp only [twist_apply, map_smul, h]

theorem projection_fixed_iff (U : AxialAction H) (s : ℤ) (x : H) :
    U.projection s x = x ↔ ∀ a, U.rotation a x = character s a • x := by
  exact ⟨fun h a => h ▸ U.rotation_projection s a x, U.projection_eq_self s⟩

omit [CompleteSpace H] in
def paritySign (odd : Bool) : ℂ := if odd then -1 else 1

omit [CompleteSpace H] in
private theorem paritySign_sq (odd : Bool) : paritySign odd * paritySign odd = 1 := by
  cases odd <;> simp [paritySign]

section Parity
omit [CompleteSpace H]

def parityProjection (U : AxialAction H) (odd : Bool) : H →L[ℂ] H :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ H +
    paritySign odd • U.sign.toLinearIsometry.toContinuousLinearMap)

theorem parityProjection_apply (U : AxialAction H) (odd : Bool) (x : H) :
    U.parityProjection odd x = (2 : ℂ)⁻¹ • (x + paritySign odd • U.sign x) := rfl

theorem sign_parityProjection (U : AxialAction H) (odd : Bool) (x : H) :
    U.sign (U.parityProjection odd x) = paritySign odd • U.parityProjection odd x := by
  rw [parityProjection_apply, map_smul, map_add, map_smul, U.sign_involutive,
    smul_comm (paritySign odd)]
  congr 1
  rw [smul_add, smul_smul, paritySign_sq, one_smul, add_comm]

theorem parityProjection_fixed_iff (U : AxialAction H) (odd : Bool) (x : H) :
    U.parityProjection odd x = x ↔ U.sign x = paritySign odd • x := by
  constructor
  · intro h
    exact h ▸ U.sign_parityProjection odd x
  · intro h
    rw [parityProjection_apply, h, smul_smul, paritySign_sq, one_smul, ← two_smul ℂ x,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem parityProjection_commutes (U : AxialAction H) (odd : Bool)
    (T : H →L[ℂ] H) (h : ∀ x, T (U.sign x) = U.sign (T x)) (x : H) :
    T (U.parityProjection odd x) = U.parityProjection odd (T x) := by
  simp [parityProjection_apply, h]

end Parity

def classProjection (U : AxialAction H) (s : ℤ) (odd : Bool) : H →L[ℂ] H :=
  (U.projection s).comp (U.parityProjection odd)

theorem classProjection_commutes (U : AxialAction H) (s : ℤ) (odd : Bool)
    (T : H →L[ℂ] H) (hrotate : ∀ a x, T (U.rotation a x) = U.rotation a (T x))
    (hsign : ∀ x, T (U.sign x) = U.sign (T x)) (x : H) :
    T (U.classProjection s odd x) = U.classProjection s odd (T x) := by
  simp only [classProjection, ContinuousLinearMap.comp_apply,
    U.projection_commutes s T hrotate, U.parityProjection_commutes odd T hsign]

theorem classProjection_apply_action (U : AxialAction H) (s : ℤ) (odd : Bool) (x : H) :
    (∀ a, U.rotation a (U.classProjection s odd x) =
      character s a • U.classProjection s odd x) ∧
      U.sign (U.classProjection s odd x) = paritySign odd • U.classProjection s odd x := by
  refine ⟨fun a => U.rotation_projection s a _, ?_⟩
  have h := U.projection_commutes s U.sign.toLinearIsometry.toContinuousLinearMap U.sign_rotation
  change U.sign (U.projection s (U.parityProjection odd x)) = _
  rw [show U.sign (U.projection s (U.parityProjection odd x)) =
      U.projection s (U.sign (U.parityProjection odd x)) from h _, U.sign_parityProjection, map_smul]
  rfl

theorem classProjection_fixed_iff (U : AxialAction H) (s : ℤ) (odd : Bool) (x : H) :
    U.classProjection s odd x = x ↔
      (∀ a, U.rotation a x = character s a • x) ∧ U.sign x = paritySign odd • x := by
  refine ⟨fun h => h ▸ U.classProjection_apply_action s odd x, ?_⟩
  rintro ⟨ha,hp⟩
  change U.projection s (U.parityProjection odd x) = x
  rw [(U.parityProjection_fixed_iff odd x).mpr hp]
  exact U.projection_eq_self s ha

private theorem inner_projection_of_weight (U : AxialAction H) (s : ℤ) (x y : H)
    (hy : ∀ a, U.rotation a y = character s a • y) :
    ⟪y, U.projection s x⟫_ℂ = ⟪y, x⟫_ℂ := by
  change innerSL ℂ y (U.projection s x) = _
  rw [projection_apply, ← (innerSL ℂ y).integral_comp_comm (U.twist_integrable s x)]
  have h (a : AxialParameter) : ⟪y, U.twist s a x⟫_ℂ = ⟪y, x⟫_ℂ := by
    have hrot := (U.rotation a).toLinearIsometry.inner_map_map y x
    change ⟪U.rotation a y, U.rotation a x⟫_ℂ = _ at hrot
    rw [hy a, inner_smul_left] at hrot
    have hc : conj (character s a) = character (-s) a := fourier_neg.symm
    rw [hc] at hrot
    rw [twist_apply, inner_smul_right]
    exact hrot
  simp only [innerSL_apply_apply, h, integral_const, probReal_univ, one_smul]

omit [CompleteSpace H] in
private theorem inner_parityProjection_of_sign (U : AxialAction H) (odd : Bool) (x y : H)
    (hy : U.sign y = paritySign odd • y) :
    ⟪y, U.parityProjection odd x⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h := U.sign.toLinearIsometry.inner_map_map y x
  change ⟪U.sign y, U.sign x⟫_ℂ = _ at h
  rw [hy, inner_smul_left] at h
  have hreal : conj (paritySign odd) = paritySign odd := by cases odd <;> simp [paritySign]
  rw [hreal] at h
  rw [parityProjection_apply, inner_smul_right, inner_add_right, inner_smul_right, h]
  ring

/-- The closed joint eigenspace of axial weight and scalar parity. -/
def classSpace (U : AxialAction H) (s : ℤ) (odd : Bool) : Submodule ℂ H :=
  (U.classProjection s odd - ContinuousLinearMap.id ℂ H).ker

theorem mem_classSpace (U : AxialAction H) (s : ℤ) (odd : Bool) (x : H) :
    x ∈ U.classSpace s odd ↔
      (∀ a, U.rotation a x = character s a • x) ∧ U.sign x = paritySign odd • x := by
  change U.classProjection s odd x - x = 0 ↔ _
  rw [sub_eq_zero, U.classProjection_fixed_iff]

instance classSpace_closed (U : AxialAction H) (s : ℤ) (odd : Bool) :
    IsClosed (U.classSpace s odd : Set H) :=
  (U.classProjection s odd - ContinuousLinearMap.id ℂ H).isClosed_ker

theorem classProjection_eq_starProjection (U : AxialAction H) (s : ℤ) (odd : Bool) (x : H) :
    U.classProjection s odd x = (U.classSpace s odd).starProjection x := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (U.mem_classSpace s odd _).mpr (U.classProjection_apply_action s odd x)
  · intro y hy
    obtain ⟨hrot, hsign⟩ := (U.mem_classSpace s odd y).mp hy
    rw [inner_sub_left, sub_eq_zero]
    have h : ⟪y, x⟫_ℂ = ⟪y, U.projection s (U.parityProjection odd x)⟫_ℂ := by
      rw [U.inner_projection_of_weight s _ _ hrot, U.inner_parityProjection_of_sign odd _ _ hsign]
    simpa only [inner_conj_symm, classProjection, ContinuousLinearMap.comp_apply] using congrArg (starRingEnd ℂ) h

theorem classProjection_isStarProjection (U : AxialAction H) (s : ℤ) (odd : Bool) :
    IsStarProjection (U.classProjection s odd) := by
  have h : U.classProjection s odd = (U.classSpace s odd).starProjection :=
    ContinuousLinearMap.ext (U.classProjection_eq_starProjection s odd)
  rw [h]
  exact isStarProjection_starProjection

theorem classProjection_norm_le (U : AxialAction H) (s : ℤ) (odd : Bool) (x : H) :
    ‖U.classProjection s odd x‖ ≤ ‖x‖ := by
  rw [U.classProjection_eq_starProjection]
  exact (U.classSpace s odd).norm_starProjection_apply_le x

private theorem projection_weight (U : AxialAction H) (s t : ℤ) (x : H)
    (h : ∀ a, U.rotation a x = character t a • x) :
    U.projection s x = (if s = t then 1 else (0 : ℂ)) • x := by
  rw [projection_apply]
  simp_rw [twist_apply, h, smul_smul]
  rw [integral_smul_const]
  change fourierCoeff (fourier t : C(AxialParameter, ℂ)) s • x = _
  rw [fourierCoeff_fourier]
  by_cases hst : s = t
  · subst t
    simp
  · simp [Pi.single, hst]

theorem classSpaces_orthogonal (U : AxialAction H) {s t : ℤ} {odd even : Bool}
    (hne : (s, odd) ≠ (t, even)) {x y : H}
    (hx : x ∈ U.classSpace s odd) (hy : y ∈ U.classSpace t even) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨hxr, hxs⟩ := (U.mem_classSpace s odd x).mp hx
  obtain ⟨hyr, hys⟩ := (U.mem_classSpace t even y).mp hy
  by_cases hst : s = t
  · have hpar : odd ≠ even := fun h => hne (Prod.ext hst h)
    have h := U.sign.toLinearIsometry.inner_map_map x y
    change ⟪U.sign x, U.sign y⟫_ℂ = _ at h
    rw [hxs, hys, inner_smul_left, inner_smul_right] at h
    cases odd <;> cases even <;> simp [paritySign] at hpar h ⊢ <;> linear_combination -h / 2
  · have h := U.inner_projection_of_weight s y x hxr
    rw [U.projection_weight s t y hyr, ite_eq_right hst, zero_smul, inner_zero_right] at h
    exact h.symm

private theorem eq_zero_of_projection_eq_zero (U : AxialAction H) (x : H)
    (h : ∀ s, U.projection s x = 0) : x = 0 := by
  let f : C(AxialParameter, ℂ) := ⟨fun a => ⟪x, U.rotation a x⟫_ℂ,
    (innerSL ℂ x).continuous.comp (U.rotation_continuous x)⟩
  have hcoeff (s : ℤ) : fourierCoeff f s = 0 := by
    have hi := (innerSL ℂ x).integral_comp_comm (U.twist_integrable s x)
    rw [← U.projection_apply] at hi
    rw [h s, map_zero] at hi
    change (∫ a, character (-s) a * ⟪x, U.rotation a x⟫_ℂ ∂haarAddCircle) = 0
    simpa only [Function.comp_apply, innerSL_apply_apply, twist_apply,
      inner_smul_right] using hi
  have hf : HasSum (fun _ : ℤ => (0 : ℂ)) (f 0) := by
    have hs : Summable (fourierCoeff f) := by
      rw [funext hcoeff]
      exact summable_zero
    simpa only [hcoeff, zero_smul] using has_pointwise_sum_fourier_series_of_summable hs 0
  have hz : ⟪x, x⟫_ℂ = 0 := by
    have he := hf.tsum_eq.symm
    rw [tsum_zero] at he
    change ⟪x, U.rotation 0 x⟫_ℂ = 0 at he
    rwa [U.rotation_zero] at he
  exact inner_self_eq_zero.mp hz

/-- The joint projections detect all vectors of the internal Hilbert space. -/
theorem eq_zero_of_classProjection_eq_zero (U : AxialAction H) (x : H)
    (h : ∀ s odd, U.classProjection s odd x = 0) : x = 0 := by
  have hsum : U.parityProjection false x + U.parityProjection true x = x := by
    rw [parityProjection_apply, parityProjection_apply, ← smul_add]
    simp only [paritySign, Bool.false_eq_true, ite_false, one_smul, ite_true, neg_smul]
    rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ x, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  apply U.eq_zero_of_projection_eq_zero
  intro s
  rw [← hsum, map_add]
  exact (congrArg₂ (· + ·) (h s false) (h s true)).trans (zero_add 0)

omit [CompleteSpace H] in
/-- Borel evaluation of the class projections from a jointly strongly
measurable rotation action and a strongly measurable scalar sign evaluation. -/
theorem stronglyMeasurable_classProjection {B : Type*} [MeasurableSpace B]
    (U : B → AxialAction H) (s : ℤ) (odd : Bool) (v : B → H)
    (hv : StronglyMeasurable v) (hsign : StronglyMeasurable (fun p => (U p).sign (v p)))
    (hrot : ∀ w : B → H, StronglyMeasurable w → StronglyMeasurable
      (fun z : B × AxialParameter => (U z.1).rotation z.2 (w z.1))) :
    StronglyMeasurable (fun p => (U p).classProjection s odd (v p)) := by
  have hpar : StronglyMeasurable (fun p => (U p).parityProjection odd (v p)) := by
    simp only [parityProjection_apply]
    exact (hv.add (hsign.const_smul _)).const_smul _
  have h := hrot (fun p => (U p).parityProjection odd (v p)) hpar
  have hi : StronglyMeasurable (fun z : B × AxialParameter =>
      (U z.1).twist s z.2 ((U z.1).parityProjection odd (v z.1))) :=
    ((fourier (-s)).continuous.stronglyMeasurable.comp_measurable measurable_snd).smul h
  exact hi.integral_prod_right'

end AxialAction

end QG.Scalar.Scattering
