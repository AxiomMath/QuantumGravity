import QG.Scalar.Integration.LocalTests.RegisteredTensorProfile
import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryLocal
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

/-! Proper rotation of the Cartesian TT dyad and its incoming screen. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.TensorTests QG.Scalar.Binding
open BindingInternalRotation (spatial)
open BindingSourceRotation (spinEntry spinWeight)
open Scattering.FittedGramSymmetry (screenCoordinate_rotation)
open Fields.ScalarConversion (bump)
open private spinEntry_mul spinEntry_one spinEntry_inv spin_inner
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spatialMatrix spatialMatrix_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private bumpArgument from QG.Scalar.Fields.Occupation.ScalarConversion
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

/-- The one-leg Cartesian spin action on incident amplitudes. -/
def turn (G : VacancySO3) (v : Fibre) : Fibre :=
  fun a => ∑ d, spinEntry (spatial G) a d * v d

private def tensorEntry (G : VacancySO3) (b d : Axis × Axis) : ℂ :=
  spinEntry (spatial G) (.inl b) (.inl d)

private def tensorTurn (G : VacancySO3) (v : Axis × Axis → ℂ) (b : Axis × Axis) : ℂ :=
  ∑ d, tensorEntry G b d * v d

private theorem turn_tensor (G : VacancySO3) (v : Fibre) (b : Axis × Axis) :
    turn G v (.inl b) = tensorTurn G (fun d => v (.inl d)) b := by
  simp [turn, tensorTurn, tensorEntry, Fintype.sum_sum_type, spinEntry]

private theorem tensorEntry_mul (G H : VacancySO3) (b d : Axis × Axis) :
    tensorEntry (G * H) b d = ∑ e, tensorEntry G b e * tensorEntry H e d := by
  unfold tensorEntry
  rw [spinEntry_mul, Fintype.sum_sum_type]
  simp [spinEntry]

private theorem tensorEntry_inv (G : VacancySO3) (b d : Axis × Axis) :
    tensorEntry G⁻¹ b d = tensorEntry G d b := by
  rw [tensorEntry, spinEntry_inv, tensorEntry]
  rcases b with ⟨i, j⟩
  rcases d with ⟨r, s⟩
  simp [spinEntry, map_mul]

private theorem tensorEntry_one (b d : Axis × Axis) :
    tensorEntry 1 b d = if b = d then 1 else 0 := by
  simp [tensorEntry, spinEntry_one]

private theorem tensorEntry_rows (G : VacancySO3) (b d : Axis × Axis) :
    (∑ e, tensorEntry G b e * tensorEntry G d e) = if b = d then 1 else 0 := by
  calc
    _ = ∑ e, tensorEntry G b e * tensorEntry G⁻¹ e d := by
      simp only [tensorEntry_inv]
    _ = _ := by rw [← tensorEntry_mul, mul_inv_cancel, tensorEntry_one]

private theorem tensorEntry_cols (G : VacancySO3) (b d : Axis × Axis) :
    (∑ e, tensorEntry G e b * tensorEntry G e d) = if b = d then 1 else 0 := by
  calc
    _ = ∑ e, tensorEntry G⁻¹ b e * tensorEntry G e d := by
      simp only [tensorEntry_inv]
    _ = _ := by rw [← tensorEntry_mul, inv_mul_cancel, tensorEntry_one]

private theorem tensorTurn_pair (G : VacancySO3) (x y : Axis × Axis → ℂ) :
    (∑ b, tensorTurn G x b * tensorTurn G y b) = ∑ b, x b * y b := by
  calc
    _ = ∑ b, ∑ d, ∑ e, (tensorEntry G b d * tensorEntry G b e) * (x d * y e) := by
      simp only [tensorTurn, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ d, ∑ e, (∑ b, tensorEntry G b d * tensorEntry G b e) * (x d * y e) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [tensorEntry_cols, ite_mul]

private def momentumTensor (k : Space3) (b : Axis × Axis) : ℂ :=
  (k b.1 : ℂ) * (k b.2 : ℂ)

private theorem momentumTensor_rotation (G : VacancySO3) (k : Space3) (b : Axis × Axis) :
    momentumTensor (spatial G k) b = tensorTurn G (momentumTensor k) b := by
  rcases b with ⟨i, j⟩
  unfold momentumTensor
  rw [← spatialMatrix_coord (spatial G) k i, ← spatialMatrix_coord (spatial G) k j]
  simp only [tensorTurn, Fintype.sum_prod_type, tensorEntry, spinEntry,
    spatialMatrix, Matrix.of_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem contraction_rotation (G : VacancySO3) (v : Fibre) (k : Space3) :
    contraction (turn G v) (spatial G k) = contraction v k := by
  change (∑ i, ∑ j, momentumTensor (spatial G k) (i, j) * turn G v (.inl (i, j))) =
    ∑ i, ∑ j, momentumTensor k (i, j) * v (.inl (i, j))
  simp only [momentumTensor_rotation, turn_tensor]
  simpa only [Fintype.sum_prod_type] using
    tensorTurn_pair G (momentumTensor k) (fun b => v (.inl b))

private theorem screen_tensor_rotation (G : VacancySO3) (k : Space3) (a : Component)
    (b : Axis × Axis) :
    screenCoordinate (.inl b) (spatial G k) a =
      tensorTurn G (fun e => ∑ d, spinEntry (spatial G) a d * screenCoordinate (.inl e) k d) b := by
  have h (e : Axis × Axis) :
      (∑ c, screenCoordinate (.inl c) (spatial G k) a * tensorEntry G c e) =
        ∑ d, spinEntry (spatial G) a d * screenCoordinate (.inl e) k d := by
    have he := screenCoordinate_rotation G k a (.inl e)
    rw [Fintype.sum_sum_type] at he
    have hs (u : Unit) :
        spinEntry (spatial G) (.inr u) (.inl e) = 0 := rfl
    simpa only [tensorEntry, hs, mul_zero, Finset.sum_const_zero, add_zero] using he
  calc
    _ = ∑ c, (if b = c then 1 else 0) * screenCoordinate (.inl c) (spatial G k) a := by
      simp [ite_mul]
    _ = ∑ c, (∑ e, tensorEntry G b e * tensorEntry G c e) *
        screenCoordinate (.inl c) (spatial G k) a := by simp only [tensorEntry_rows]
    _ = ∑ e, tensorEntry G b e *
        ∑ c, screenCoordinate (.inl c) (spatial G k) a * tensorEntry G c e := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by simp only [tensorTurn, h]

private def overlapPair (k l : Space3) (a b : Component) : ℂ :=
  ∑ e : Axis × Axis, screenCoordinate (.inl e) k a * screenCoordinate (.inl e) l b

private theorem overlap_eq (k l : Space3) (s : Spins 2) :
    overlap k l s = overlapPair k l (s 0) (s 1) := by
  rw [overlapPair, Fintype.sum_prod_type]
  rfl

private theorem overlapPair_rotation (G : VacancySO3) (k l : Space3) (a b : Component) :
    overlapPair (spatial G k) (spatial G l) a b =
      ∑ d, ∑ e, spinEntry (spatial G) a d * spinEntry (spatial G) b e * overlapPair k l d e := by
  simp only [overlapPair, screen_tensor_rotation, tensorTurn_pair]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring

private theorem overlap_rotation (G : VacancySO3) (k l : Space3) (s : Spins 2) :
    overlap (spatial G k) (spatial G l) s =
      ∑ t, spinWeight (spatial G) s t * overlap k l t := by
  rw [overlap_eq, overlapPair_rotation]
  let f : Component × Component → ℂ := fun z =>
    spinEntry (spatial G) (s 0) z.1 * spinEntry (spatial G) (s 1) z.2 *
      overlapPair k l z.1 z.2
  change (∑ d, ∑ e, f (d, e)) = _
  rw [← Fintype.sum_prod_type f]
  rw [← (finTwoArrowEquiv Component).sum_comp f]
  exact Finset.sum_congr rfl fun t _ => by
    (rw [spinWeight, Fin.prod_univ_two, overlap_eq]; rfl)

/-- The two outgoing Cartesian spin indices rotate by the product spin action. -/
theorem raw_rotation (a : ℝ) (j : ℕ) (G : VacancySO3)
    (p k : Space3) (v : Fibre) (s : Spins 2) :
    raw a j (spatial G p) (spatial G k) (turn G v) s =
      ∑ t, spinWeight (spatial G) s t * raw a j p k v t := by
  have hb (q : Space3) : bump a j (spatial G q) = bump a j q := by
    simp only [bump, bumpArgument, LinearIsometryEquiv.norm_map]
  simp only [raw, ← map_sub, hb, contraction_rotation, overlap_rotation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The squared outgoing norm on the momentum fibre is rotation invariant. -/
theorem power_rotation (a : ℝ) (j : ℕ) (G : VacancySO3)
    (p : Space3) (v : Fibre) :
    power a j (spatial G p) (turn G v) = power a j p v := by
  unfold power
  rw [← (spatial G).measurePreserving.integral_comp (spatial G).toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    change (∑ s, ‖raw a j (spatial G p) (spatial G k) (turn G v) s‖ ^ 2) =
      ∑ s, ‖raw a j p k v s‖ ^ 2
    simp only [raw_rotation]
    have h := congrArg Complex.re (spin_inner G (raw a j p k v) (raw a j p k v))
    simpa only [Complex.re_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, smul_eq_mul] using h

/-- The incoming Cartesian screen intertwines the incident spin action. -/
theorem project_rotation (G : VacancySO3) (p : Space3) (v : Fibre) :
    trialScreenProject (spatial G p) (turn G v) =
      turn G (trialScreenProject p v) := by
  funext a
  simp only [trialScreenProject, turn, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e, (∑ b, screenCoordinate b (spatial G p) a * spinEntry (spatial G) b e) * v e := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ e, ∑ d, (spinEntry (spatial G) a d * screenCoordinate e p d) * v e := by
      simp only [screenCoordinate_rotation, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring


end QG.Scalar.Integration.RegisteredTensor
