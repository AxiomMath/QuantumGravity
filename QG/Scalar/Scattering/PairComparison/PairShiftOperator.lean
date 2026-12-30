import QG.Scalar.Scattering.PairComparison.PairShiftScalar
import QG.Scalar.Scattering.PairComparison.PairShiftSupport
import QG.Scalar.Scattering.PairComparison.PairShiftFree
import QG.Scalar.Scattering.LowerClock.LowerClockBandOperators

/-! The scalar-pair raising operator and its actual adjoint. Summation
in operator norm preserves both the exact one-step count estimate and
the strong free limit, with unrestricted spectator spins. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (cut gate)
open private fieldShift_section from QG.Scalar.Scattering.Shifts.FieldShiftAction
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private fieldForm_bound from QG.Scalar.Scattering.Shifts.FieldStarForm
open private gatedShiftPrice gatedShiftPrice_nonneg gatedShiftPrice_summable
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator

variable {c : Constants} {B : ℝ} (x : Realized c) (ϑ : Cutoff) (hB : 0 < B) (hb : B ≤ c.mass/2)

include ϑ in
private theorem pairShift_form (n : ℕ) (out : Bool) :
    FieldStarForm x out (pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n) := by
  let f (b : Spins n) (u v : x.H.E) := ∫ k, LowerClock.shiftPair (hardShiftData c hB hb)
    (spectator x (pairShiftProject x b u) k b) (spectator x v k b)
  refine FieldStarForm.cut (P := cut x B (n+3))
    (FieldStarForm.mul (RadialForms.coefficient 2 3 n)
      (FieldStarForm.sum Finset.univ f ?_)) (lowerClock_cut_adjoint B _)
    (fieldFamilies_cut x B _ out)
  intro b _
  obtain ⟨T,he,ha,ha'⟩ := fieldShift_section hB hb x ϑ n b out
  have hQ := pairShiftProject_field x b out
  refine ⟨T * pairShiftProject x b, fun u v => he _ v, ha.mul hQ, ?_⟩
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul,
    (pairShiftProject_star x b).isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint]
  exact hQ.mul ha'

include ϑ in
theorem exists_pairShiftOperator :
    ∃ R : Op x.H, (∀ u v, ⟪v,R u⟫_ℂ =
        ∑' n, pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v) ∧
      let X := R - R.adjoint
      gate x B * X = X ∧
      (∀ N u, finiteCount x N u → finiteCount x (N+1) (X u)) ∧
      (∀ u, Tendsto (fun t => delayFreeConjugate x X t u) (cocompact ℝ) (𝓝 0)) ∧
      ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) X := by
  let Q : ∀ n, Spins n → Op x.H := fun _ b => pairShiftProject x b
  choose R he _ _ using fun n => pairShift_form x ϑ hB hb n false
  have hr : Summable (fun n => ‖R n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => fieldForm_bound (R n) (gatedShiftPrice_nonneg (c := c) (B := B) n)
      (fun u v => by rw [he]; exact pairShiftBlock_bound x hB hb n u v))
    (gatedShiftPrice_summable hB)
  let T := ∑' n, R n
  have ht : HasSum R T := hr.of_norm.hasSum
  refine ⟨T, ?_, ?_⟩
  · intro u v
    let L := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
    have h : HasSum (fun n => ⟪v,R n u⟫_ℂ) ⟪v,T u⟫_ℂ := L.hasSum ht
    simp_rw [he] at h
    exact h.tsum_eq.symm
  let D (n : ℕ) := R n - (R n).adjoint
  have hd : HasSum D (T - T.adjoint) := ht.sub ht.star
  have hs := fun n => pairShiftBlock_support hB hb Q (fun _ b => pairShiftProject_star x b)
    (fun _ b => pairShiftProject_count x b) (fun _ b => pairShiftProject_cut x b B) n (R n) (he n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hd.mul_left (gate x B)).unique (hd.congr_fun fun n => (hs n).1)
  · intro N u hu
    let P := x.F.number.P (Set.Iic ((N+1 : ℕ) : ℝ))
    let E := ContinuousLinearMap.apply ℂ x.H.E u
    exact ((P.comp E).hasSum hd).unique ((E.hasSum hd).congr_fun fun n => (hs n).2 N u hu)
  · intro u
    have hnorm : Summable (fun n => ‖D n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (norm_sub_le (R n) (R n).adjoint).trans_eq
        (by rw [ContinuousLinearMap.adjoint.norm_map])) (hr.add hr)
    have hlim (n : ℕ) : Tendsto (fun t => delayFreeConjugate x (D n) t u)
        (cocompact ℝ) (𝓝 0) := by
      obtain ⟨h,h'⟩ := pairShiftBlock_free hB hb Q (fun _ b => (pairShiftProject_star x b).norm_le)
        (fun _ b => pairShiftProject_free x b) n (R n) (he n) u
      simpa only [delayFreeConjugate_apply, D, sub_apply, map_sub, sub_zero] using h.sub h'
    simpa only [tsum_zero] using lowerClock_bandOperator_sum_free_tendsto D (T - T.adjoint)
      hnorm hd u (fun _ => 0) hlim
  · intro out
    apply fieldFamilies_hasSum hd
    intro n
    obtain ⟨S,he',ha,ha'⟩ := pairShift_form x ϑ hB hb n out
    have eq : R n = S := ContinuousLinearMap.ext fun u =>
      ext_inner_left ℂ fun v => (he n u v).trans (he' u v).symm
    unfold D
    rw [eq]
    exact ha.sub ha'

end QG.Scalar.Scattering
