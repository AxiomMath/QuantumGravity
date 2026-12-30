import QG.Scalar.Scattering.Transport.FieldAction
import QG.Scalar.Scattering.DatedPackets.FieldJoinCalculus
import QG.Scalar.Scattering.RadialRegistration

/-! Joining a bounded-count nonvacuum factor to a family of grouped products. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open private config_total from QG.Boson.Removal.Extension

set_option autoImplicit false

/-- The span of products of `g` independently dated nonvacuum factors, each through count `a`. -/
def groupProducts (c : Constants) (g a : ℕ) : Submodule ℂ (ℝ → completedHilbert.E) :=
  Submodule.span ℂ {u | ∃ v : Fin g → completedHilbert.E,
    (∀ i, v i ∈ orderedLow completedSectors a) ∧
    (∀ i, orderedCount completedSectors 0 (v i) = 0) ∧
    u = fieldGroup (x := base c) completedSectors a v}

private theorem fieldGroup_cons {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {g a b : ℕ}
    {w : Fin g → x.H.E} {v : x.H.E}
    (hw : ∀ i, w i ∈ orderedLow S a) (hv : v ∈ orderedLow S b)
    (hw' : ∀ i, Fin.cons (α := fun _ => x.H.E) v w i ∈ orderedLow S (a+b))
    (t : ℝ) :
    fieldMultiply S (a*g) b (fieldGroup (x := x) S a w t) (fieldFlight x t v) =
      fieldGroup (x := x) S (a+b) (Fin.cons v w) t := by
  have hl := fun i => fieldFlight_low S hF t (hw i)
  have hl' := fun i => fieldFlight_low S hF t (hw' i)
  have hv' := fieldFlight_low S hF t hv
  have hp : fieldGroup (x := x) S a w t ∈ orderedLow S (a*g) := by
    simpa only [fieldGroup, Finset.card_univ, Fintype.card_fin] using
      fieldProduct_low S a (fun i => fieldFlight x t (w i)) Finset.univ
  apply eqByTotal (config_total S)
  intro h
  rw [fieldMultiply_apply, fieldJoin_pair S hp hv', fieldGroup, fieldGroup,
    fieldProduct_pair S a hl, fieldProduct_pair S (a+b) hl', Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_comm]

/-- Joining a bounded-count nonvacuum factor preserves the eventual approximation by products. -/
theorem groupProducts_join {c : Constants} {g a b : ℕ} {out : Bool}
    {u : ℝ → completedHilbert.E} {v : completedHilbert.E}
    (hu : u ∈ fieldClose out (groupProducts c g a))
    (hv : v ∈ orderedLow completedSectors b) (hz : orderedCount completedSectors 0 v = 0) :
    (fun t => fieldMultiply completedSectors (a*g) b (u t) (fieldFlight (base c) t v)) ∈
      fieldClose out (groupProducts c (g+1) (a+b)) := by
  let B (t : ℝ) : completedHilbert.E →L[ℂ] completedHilbert.E :=
    (fieldMultiply completedSectors (a*g) b).flip (fieldFlight (base c) t v)
  let T : (ℝ → completedHilbert.E) →ₗ[ℂ] (ℝ → completedHilbert.E) :=
    { toFun := fun w t => B t (w t)
      map_add' := fun w z => funext fun t => (B t).map_add (w t) (z t)
      map_smul' := fun z w => funext fun t => (B t).map_smul z (w t) }
  have hMap : groupProducts c g a ≤ (groupProducts c (g+1) (a+b)).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hwz, rfl⟩
    let w' : Fin (g+1) → completedHilbert.E := Fin.cons v w
    have hw' (i : Fin (g+1)) : w' i ∈ orderedLow completedSectors (a+b) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [w', Fin.cons_zero] using
          orderedLow_mono completedSectors (Nat.le_add_left b a) hv
      · simpa only [w', Fin.cons_succ] using
          orderedLow_mono completedSectors (Nat.le_add_right a b) (hw j)
    have hw'z (i : Fin (g+1)) : orderedCount completedSectors 0 (w' i) = 0 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [w', Fin.cons_zero] using hz
      · simpa only [w', Fin.cons_succ] using hwz j
    have hEq : T (fieldGroup (x := base c) completedSectors a w) =
        fieldGroup (x := base c) completedSectors (a+b) w' := by
      funext t
      exact fieldGroup_cons completedSectors (x := base c) rfl hw hv hw' t
    change T (fieldGroup (x := base c) completedSectors a w) ∈ groupProducts c (g+1) (a+b)
    rw [hEq]
    exact Submodule.subset_span ⟨w', hw', hw'z, rfl⟩
  change T u ∈ fieldClose out (groupProducts c (g+1) (a+b))
  intro ε hε
  let C := (4 : ℝ)^(a*g+b) * ‖v‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨w, hw, hErr⟩ := hu _ (div_pos hε hC)
  refine ⟨T w, hMap hw, ?_⟩
  filter_upwards [hErr] with t ht
  change ‖(T u - T w) t‖ ≤ ε
  rw [← congrFun (T.map_sub u w) t]
  change ‖fieldMultiply completedSectors (a*g) b ((u - w) t)
    (fieldFlight (base c) t v)‖ ≤ ε
  rw [Pi.sub_apply]
  calc
    _ ≤ (4 : ℝ)^(a*g+b) * (‖u t - w t‖ * ‖fieldFlight (base c) t v‖) :=
      fieldMultiply_bound completedSectors (a*g) b _ _
    _ ≤ (4 : ℝ)^(a*g+b) * (‖u t - w t‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (fieldFlight_norm_le (base c) t v) (norm_nonneg _))
        (by positivity)
    _ ≤ C * ‖u t - w t‖ := by
      rw [mul_comm ‖u t - w t‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ ≤ ε := (le_div_iff₀' hC).mp ht

end QG.Scalar.Integration.RegisteredSplitting
