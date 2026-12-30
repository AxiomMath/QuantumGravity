import QG.Scalar.Scattering.Products.FieldRemove

/-! Multiplication by a spectator below a common count ceiling. The
annihilators differentiate this product and the creators pass through it. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H) {R r s : ℕ} {u v : H.E}

/-- Fix one input of the finite Fock product as a bounded operator. -/
def fieldAttach (R : ℕ) (v : H.E) : Op H :=
  (fieldJoin S R R).comp (orderedInsert v)

theorem fieldAttach_apply (R : ℕ) (v u : H.E) :
    fieldAttach S R v u = fieldJoin S R R (orderedPure v u) := rfl

theorem fieldAttach_bound (R : ℕ) (v u : H.E) :
    ‖fieldAttach S R v u‖ ≤ ‖fieldJoin S R R‖ * (‖v‖*‖u‖) := by
  rw [fieldAttach_apply, ← orderedPure_norm]
  exact (fieldJoin S R R).le_opNorm _

theorem fieldAttach_eq (hv : v ∈ orderedLow S s) (hu : u ∈ orderedLow S r)
    (hs : s ≤ R) (hr : r ≤ R) :
    fieldAttach S R v u = fieldJoin S s r (orderedPure v u) :=
  fieldJoin_eq_of_low S (orderedLow_mono S hs hv) (orderedLow_mono S hr hu) hv hu

theorem fieldAttach_low (hv : v ∈ orderedLow S s) (hu : u ∈ orderedLow S r)
    (h : s+r ≤ R) : fieldAttach S R v u ∈ orderedLow S (s+r) := by
  rw [fieldAttach_eq S hv hu (by omega) (by omega)]
  exact fieldJoin_low S _ _ _

theorem fieldAttach_comm (hv : v ∈ orderedLow S R) (hu : u ∈ orderedLow S R) :
    fieldAttach S R v u = fieldAttach S R u v := fieldJoin_comm S hv hu

theorem fieldRemove_attach {f : Amp} (hf : Amplitude f) (hv : v ∈ orderedLow S s)
    (hu : u ∈ orderedLow S r) (h : s+r ≤ R) :
    fieldRemove S R hf (fieldAttach S R v u) =
      fieldAttach S R (fieldRemove S R hf v) u + fieldAttach S R v (fieldRemove S R hf u) := by
  have hs : s ≤ R := by omega
  have hr : r ≤ R := by omega
  rw [fieldAttach_eq S hv hu hs hr,
    fieldAttach_eq S (fieldRemove_low S R hf hv) hu hs hr,
    fieldAttach_eq S hv (fieldRemove_low S R hf hu) hs hr,
    fieldRemove_join S hf hv hu h]

theorem fieldCreate_attach {f : Amp} (hf : Amplitude f) (hv : v ∈ orderedLow S s)
    (hu : u ∈ orderedLow S r) (h : s+r < R) :
    (fieldRemove S R hf).adjoint (fieldAttach S R v u) =
      fieldAttach S R v ((fieldRemove S R hf).adjoint u) := by
  let a := orderedCount S 1 (S.expVec f)
  have ha : a ∈ orderedLow S 1 := orderedLow_of_count S le_rfl
    ((orderedCount_count S 1 1 (S.expVec f)).trans (ite_eq_left rfl))
  have hvu := fieldAttach_low S hv hu h.le
  have hw := fieldRemove_adjoint_low (R := R) S hf hu
  have hs : s ≤ R := by omega
  have hr : r ≤ R := by omega
  apply eqByTotal (config_total S)
  intro z
  rw [fieldRemove_adjoint S hf hvu h.le, fieldJoin_pair S ha hvu,
    fieldAttach_eq S hv hw hs (by omega), fieldJoin_pair S hv hw,
    fieldRemove_adjoint S hf hu hr, fieldJoin_pair S ha hu,
    fieldAttach_eq S hv hu hs hr, fieldJoin_pair S hv hu]
  exact mul_left_comm _ _ _

end QG.Scalar.Scattering
