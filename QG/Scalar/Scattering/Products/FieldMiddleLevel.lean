import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
import QG.Scalar.Scattering.Products.OrderedFinite
import Mathlib.LinearAlgebra.Lagrange

/-! The capped middle profile is a polynomial of the actual finite-mode
number operator on the physical count prefix. -/

noncomputable section

open scoped Classical ComplexConjugate Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Boson Oscillator Fields

open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupationCut wickOccupationCut_adjoint wickOccupationCut_sector from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

variable {H : Hilbert} {d : ℕ}

private theorem fieldMiddleLevel_adjoint_apply (T : Columns H (Occupation d))
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (a : Occupation d) (w : T.rem.E) :
    (relativeEntry_countMiddle T cap j F).adjoint (T.V a w) =
      if 0 < a j ∧ level (a - step j) ≤ cap then
        ((F (level (a - step j)) * Real.sqrt (a j : ℝ) : ℝ) : ℂ) • T.V (a - step j) w
      else 0 := by
  let b := a - step j
  have hSum :
      (relativeEntry_countMiddle T cap j F).adjoint (T.V a w) =
        ∑ l ∈ countMiddleOccupations cap, if l + step j = a then
          ((F (level l) * Real.sqrt ((l j : ℝ) + 1) : ℝ) : ℂ) • T.V l w
        else 0 := by
    simp only [relativeEntry_countMiddle, map_sum, map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, countMiddleEmbedding_adjoint]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l + step j = a
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero]
  rw [hSum]
  by_cases ha : 0 < a j
  · have hb : b + step j = a := tsub_add_cancel_of_le (step_le ha)
    have hEq (l : Occupation d) : l + step j = a ↔ l = b := by
      rw [← hb]
      exact add_right_cancel_iff
    have hReal : (b j : ℝ) + 1 = (a j : ℝ) := by
      exact_mod_cast (show b j + 1 = a j by simpa only [Pi.add_apply, step_self] using congrFun hb j)
    simp only [hEq, Finset.sum_ite_eq', mem_countMiddleOccupations, ha, true_and, b] at *
    rw [hReal]
  · rw [ite_eq_right (fun h => ha h.1)]
    refine Finset.sum_eq_zero fun l _ => ?_
    apply ite_eq_right
    intro he
    apply ha
    have h := congrFun he j
    simp only [Pi.add_apply, step_self] at h
    omega

/-- Sum of the mode counts obtained from the actual capped middle ladders. -/
def fieldModeNumber (T : Columns H (Occupation d)) (R : ℕ) : Op H :=
  ∑ j : Fin d, (relativeEntry_countMiddle T R j (fun _ => 1)).comp
    (relativeEntry_countMiddle T R j (fun _ => 1)).adjoint

/-- The summed ladder products act by total mode occupation through
level `R+1`, since each nonzero lowering step enters the cap `R`. -/
theorem fieldModeNumber_apply (T : Columns H (Occupation d)) (R : ℕ)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ R+1) :
    fieldModeNumber T R (T.V a w) = (level a : ℂ) • T.V a w := by
  simp only [fieldModeNumber, sum_apply, ContinuousLinearMap.comp_apply, Oscillator.level,
    Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fieldMiddleLevel_adjoint_apply]
  by_cases hj : 0 < a j
  · let b := a - step j
    have hb : b + step j = a := tsub_add_cancel_of_le (step_le hj)
    have hl : level b ≤ R := by
      have he : level b + 1 = level a := by rw [← level_add_step, hb]
      omega
    have hReal : (b j : ℝ) + 1 = (a j : ℝ) := by
      exact_mod_cast (show b j + 1 = a j by simpa only [Pi.add_apply, step_self] using congrFun hb j)
    rw [ite_eq_left ⟨hj, hl⟩, map_smul, relativeEntry_countMiddle_apply,
      ite_eq_left hl]
    change ((1 * Real.sqrt (a j : ℝ) : ℝ) : ℂ) •
      ((1 * Real.sqrt ((b j : ℝ) + 1) : ℝ) : ℂ) • T.V (b + step j) w =
        (a j : ℂ) • T.V a w
    rw [hReal, hb, smul_smul, one_mul, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]
    norm_cast
  · rw [ite_eq_right (fun h => hj h.1), map_zero, Nat.eq_zero_of_not_pos hj, Nat.cast_zero, zero_smul]

private theorem fieldModeNumber_aeval_apply (T : Columns H (Occupation d)) (R : ℕ)
    (p : ℂ[X]) (a : Occupation d) (w : T.rem.E) (ha : level a ≤ R+1) :
    Polynomial.aeval (fieldModeNumber T R) p (T.V a w) =
      p.eval (level a : ℂ) • T.V a w := by
  have hPow (i : ℕ) :
      (fieldModeNumber T R ^ i) (T.V a w) = (level a : ℂ)^i • T.V a w := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ']
      change fieldModeNumber T R ((fieldModeNumber T R ^ i) (T.V a w)) = _
      rw [hi, map_smul, fieldModeNumber_apply T R a w ha, smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp only [sum_apply, smul_apply, hPow, smul_smul, Finset.sum_smul]

/-- Lagrange interpolation of the real profile on the first `R+1` levels. -/
def fieldMiddlePolynomial (R : ℕ) (F : ℕ → ℝ) : ℂ[X] :=
  Lagrange.interpolate (Finset.range (R+1)) (fun k : ℕ => (k : ℂ)) (fun k => (F k : ℂ))

theorem fieldMiddlePolynomial_eval (R : ℕ) (F : ℕ → ℝ) {k : ℕ} (hk : k ≤ R) :
    (fieldMiddlePolynomial R F).eval (k : ℂ) = (F k : ℂ) := by
  exact Lagrange.eval_interpolate_at_node (fun k : ℕ => (F k : ℂ))
    (Nat.cast_injective.injOn) (Finset.mem_range_succ_iff.mpr hk)

private theorem fieldMiddleLevel_profile_create (T : Columns H (Occupation d))
    (R cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ R) :
    relativeEntry_countMiddle T cap j F (T.V a w) =
      relativeEntry_countMiddle T R j (fun _ => 1)
        (Polynomial.aeval (fieldModeNumber T R) (fieldMiddlePolynomial R F) (T.V a w)) := by
  rw [fieldModeNumber_aeval_apply T R _ a w (ha.trans (Nat.le_succ R)),
    fieldMiddlePolynomial_eval R F ha, map_smul, relativeEntry_countMiddle_apply,
    relativeEntry_countMiddle_apply, ite_eq_left ha, one_mul]
  by_cases hc : level a ≤ cap
  · rw [ite_eq_left hc, Complex.ofReal_mul, smul_smul]
  · rw [ite_eq_right hc, hF _ (lt_of_not_ge hc), Complex.ofReal_zero, zero_smul]

private theorem fieldMiddleLevel_profile_adjoint (T : Columns H (Occupation d))
    (R cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ R+1) :
    (relativeEntry_countMiddle T cap j F).adjoint (T.V a w) =
      Polynomial.aeval (fieldModeNumber T R) (fieldMiddlePolynomial R F)
        ((relativeEntry_countMiddle T R j (fun _ => 1)).adjoint (T.V a w)) := by
  rw [fieldMiddleLevel_adjoint_apply, fieldMiddleLevel_adjoint_apply]
  by_cases hj : 0 < a j
  · let b := a - step j
    have hb : b + step j = a := tsub_add_cancel_of_le (step_le hj)
    have hl : level b ≤ R := by
      have he : level b + 1 = level a := by rw [← level_add_step, hb]
      omega
    have hInside : 0 < a j ∧ level (a - step j) ≤ R := ⟨hj, hl⟩
    rw [ite_eq_left hInside, one_mul, map_smul,
      fieldModeNumber_aeval_apply T R _ (a - step j) w (hl.trans (Nat.le_succ R)),
      fieldMiddlePolynomial_eval R F hl]
    by_cases hc : level b ≤ cap
    · rw [ite_eq_left ⟨hj, hc⟩, Complex.ofReal_mul, smul_smul, mul_comm]
    · rw [ite_eq_right (fun h => hc h.2), show F (level (a - step j)) = 0 from hF _ (lt_of_not_ge hc),
        Complex.ofReal_zero, zero_smul, smul_zero]
  · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1), map_zero]

/-- The same polynomial represents the creator profile and its adjoint on
the span of columns at levels through `R`. -/
theorem fieldMiddleLevel_profile_onSpan (T : Columns H (Occupation d))
    (R cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {v : H.E} (hv : v ∈ Submodule.span ℂ
      {u : H.E | ∃ (a : Occupation d) (w : T.rem.E), level a ≤ R ∧ T.V a w = u}) :
    let m := relativeEntry_countMiddle T cap j F
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    let P := Polynomial.aeval (fieldModeNumber T R) (fieldMiddlePolynomial R F)
    m v = C (P v) ∧ m.adjoint v = P (C.adjoint v) := by
  intro m C P
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, w, ha, rfl⟩ := hu
    exact ⟨fieldMiddleLevel_profile_create T R cap j F hF a w ha,
      fieldMiddleLevel_profile_adjoint T R cap j F hF a w (ha.trans (Nat.le_succ R))⟩
  | zero => simp only [map_zero, and_self]
  | add u v _ _ hu hv => simp only [map_add, hu.1, hu.2, hv.1, hv.2, and_self]
  | smul z u _ hu => simp only [map_smul, hu.1, hu.2, and_self]

/-- Physical vectors in the original number prefix lie in the span of the
corresponding finite-mode columns. The spectator carrier stays unrestricted. -/
private theorem fieldMiddleLevel_orderedLow_span (S : Sectors H) (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (R : ℕ) {v : H.E} (hv : v ∈ orderedLow S R) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    v ∈ Submodule.span ℂ
      {u : H.E | ∃ (a : Occupation d) (w : T.rem.E), level a ≤ R ∧ T.V a w = u} := by
  intro T
  let K := wickOccupationCut T R
  have hSector (n : ℕ) (hn : n ≤ R) : K (orderedCount S n v) = orderedCount S n v := by
    have h := congrArg ContinuousLinearMap.adjoint (wickOccupationCut_sector S e he ho n R hn)
    change ((countNumberSector S n).comp K).adjoint = (countNumberSector S n).adjoint at h
    rw [ContinuousLinearMap.adjoint_comp, countNumberSector_adjoint S n,
      show K.adjoint = K from wickOccupationCut_adjoint T R] at h
    exact DFunLike.congr_fun h v
  have hFixed : K v = v := by
    conv_lhs => rw [← orderedLow_sum S hv, map_sum]
    refine (Finset.sum_congr rfl fun n hn => hSector n (Finset.mem_range_succ_iff.mp hn)).trans
      (orderedLow_sum S hv)
  rw [← hFixed]
  simp only [K, wickOccupationCut, sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ a ∈ countMiddleOccupations R, T.V a ((countMiddleEmbedding T a).adjoint v)) ∈
    Submodule.span ℂ {u : H.E | ∃ (a : Occupation d) (w : T.rem.E), level a ≤ R ∧ T.V a w = u}
  refine Submodule.sum_mem _ fun a ha => Submodule.subset_span ?_
  exact ⟨a, (countMiddleEmbedding T a).adjoint v, (mem_countMiddleOccupations R a).mp ha, rfl⟩

/-- On the original ordered number prefix, the capped physical middle
operator and its adjoint factor through the same finite-mode polynomial. -/
theorem fieldMiddleLevel_profile_orderedLow (S : Sectors H) (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (R cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {v : H.E} (hv : v ∈ orderedLow S R) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let m := relativeEntry_countMiddle T cap j F
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    let P := Polynomial.aeval (fieldModeNumber T R) (fieldMiddlePolynomial R F)
    m v = C (P v) ∧ m.adjoint v = P (C.adjoint v) :=
  fieldMiddleLevel_profile_onSpan _ R cap j F hF
    (fieldMiddleLevel_orderedLow_span S e he ho R hv)

end QG.Scalar.Scattering
