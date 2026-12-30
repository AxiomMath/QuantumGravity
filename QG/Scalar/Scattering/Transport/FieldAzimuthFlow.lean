import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedAngleNull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Azimuthal rotations on the physical two-particle angular measure. -/

noncomputable section

open Function MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private def azimuthVelocity (x : Space3) : Space3 :=
  (-x 1) • axis 0 + x 0 • axis 1

private def azimuthRotate (t : ℝ) (x : Space3) : Space3 :=
  Real.cos t • (x 0 • axis 0 + x 1 • axis 1) + Real.sin t • azimuthVelocity x + x 2 • axis 2

private theorem azimuthRotate_coord (t : ℝ) (x : Space3) (i : Axis) :
    azimuthRotate t x i =
      ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1, x 2] i := by
  fin_cases i <;> simp [azimuthRotate, azimuthVelocity, axis] <;> ring

private theorem azimuthRotate_zero (x : Space3) : azimuthRotate 0 x = x := by
  ext i
  fin_cases i <;> simp [azimuthRotate_coord]

private theorem azimuthRotate_add (s t : ℝ) (x : Space3) :
    azimuthRotate (s + t) x = azimuthRotate s (azimuthRotate t x) := by
  ext i
  fin_cases i <;> simp [azimuthRotate_coord, Real.cos_add, Real.sin_add] <;> ring

private theorem azimuthRotate_norm (t : ℝ) (x : Space3) : ‖azimuthRotate t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, azimuthRotate_coord]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq t

private def azimuthIsometry (t : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv :=
    { toFun := azimuthRotate t
      invFun := azimuthRotate (-t)
      left_inv := fun x => by rw [← azimuthRotate_add, neg_add_cancel, azimuthRotate_zero]
      right_inv := fun x => by rw [← azimuthRotate_add, add_neg_cancel, azimuthRotate_zero]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [azimuthRotate_coord] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [azimuthRotate_coord] <;> ring }
  norm_map' := azimuthRotate_norm t

private theorem continuous_azimuthVelocity : Continuous azimuthVelocity := by
  unfold azimuthVelocity
  fun_prop

private theorem continuous_azimuthRotate : Continuous (uncurry azimuthRotate) := by
  change Continuous (fun z : ℝ × Space3 => azimuthRotate z.1 z.2)
  unfold azimuthRotate azimuthVelocity
  fun_prop

private theorem strictDeriv_azimuthRotate (x : Space3) :
    HasStrictDerivAt (fun t => azimuthRotate t x) (azimuthVelocity x) 0 := by
  have hc := (Real.hasStrictDerivAt_cos 0).smul_const (x 0 • axis 0 + x 1 • axis 1)
  have hs := (Real.hasStrictDerivAt_sin 0).smul_const (azimuthVelocity x)
  simpa only [azimuthRotate, Pi.add_apply, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add]
    using (hc.add hs).add_const (x 2 • axis 2)

private theorem ae_azimuthVelocity_ne_zero : ∀ᵐ l : Angle ∂phaseTwo, azimuthVelocity l.val ≠ 0 := by
  let north : Angle := ⟨axis 2, by simp [axis]⟩
  let south : Angle := ⟨-axis 2, by simp [axis]⟩
  have hn : ∀ᵐ l : Angle ∂phaseTwo, l ≠ north := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using phaseTwo_singleton_zero north
  have hs : ∀ᵐ l : Angle ∂phaseTwo, l ≠ south := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using phaseTwo_singleton_zero south
  filter_upwards [hn, hs] with l hNorth hSouth
  intro hv
  have h0 : l.val 0 = 0 := by
    simpa [azimuthVelocity, axis, PiLp.single_apply] using congrArg (fun x : Space3 => x 1) hv
  have h1 : l.val 1 = 0 := by
    simpa [azimuthVelocity, axis, PiLp.single_apply] using congrArg (fun x : Space3 => x 0) hv
  have h2 : l.val 2 ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp l.property)
    simpa only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, h0, h1, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, one_pow] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2.trans (one_pow 2).symm) with h2 | h2
  · apply hNorth
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [north, axis, h0, h1, h2]
  · apply hSouth
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [south, axis, h0, h1, h2]

/-- The azimuthal flow preserves the exact two-particle angular measure.
Its strict velocity vanishes only at the two poles. -/
theorem exists_fieldAzimuthFlow : ∃ (R : ℝ → Angle → Angle) (V : Angle → Space3),
    Measurable (Function.uncurry R) ∧
    (∀ t, MeasurePreserving (R t) phaseTwo phaseTwo) ∧
    (∀ s t l, R (s+t) l = R s (R t l)) ∧
    (∀ l, R 0 l = l) ∧ Measurable V ∧
    (∀ᵐ l ∂phaseTwo, V l ≠ 0) ∧
    (∀ l, HasStrictDerivAt (fun s => (R s l).val) (V l) 0) := by
  let R (t : ℝ) := angleIsometry (azimuthIsometry t)
  let V (l : Angle) := azimuthVelocity l.val
  let p (z : ℝ × Angle) : ℝ × Space3 := (z.1, z.2.val)
  have hp : Continuous p := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hR : Measurable (uncurry R) := by
    have hm : Measurable (fun z : ℝ × Angle => (R z.1 z.2).val) := by
      change Measurable (uncurry azimuthRotate ∘ p)
      exact (continuous_azimuthRotate.comp hp).measurable
    exact hm.subtype_mk
  exact ⟨R, V, hR, fun t => angleIsometry_measurePreserving (azimuthIsometry t),
    fun s t l => Subtype.ext (azimuthRotate_add s t l.val),
    fun l => Subtype.ext (azimuthRotate_zero l.val),
    continuous_azimuthVelocity.measurable.comp measurable_subtype_coe,
    ae_azimuthVelocity_ne_zero, fun l => strictDeriv_azimuthRotate l.val⟩

end QG.Scalar.Scattering
