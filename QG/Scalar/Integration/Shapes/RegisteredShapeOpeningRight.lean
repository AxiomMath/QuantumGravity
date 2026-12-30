import QG.Scalar.Integration.ClockLines.RegisteredLineFlights
import QG.Canonical.BlackHoles.ClockChart

/-! The untruncated right optical operator at the native opening. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.ScalarModel.BH.IdleLaw (key opens)
open QG.Canonical.ReleasedColumn (atAge armMode Flight)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open private radius_pos from QG.Scalar.Integration.ClockLines.RegisteredLineFlights

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : Schedule} (P : LineFlights x s)

/-- The original right-slot optical action with all five prompted arms. -/
def openingRight (j : ℕ) (q : Front.Fine) : Op x.H :=
  let l := atAge q 0 (opens (key q.1)) 0
  if hl : Canonical.BH.valid s l then
    let row := P.row (r j) (radius_pos j) l hl q.2.2
    let age := opens (key l)
    let p := Real.sqrt (M l * total l * prompt l) • P.pulse l q.2.2
    let arms := (List.ofFn fun a : Fin 5 => (row.flight.arms a).pull (unitaryOp (x.F.D
      (armMode (c := c) P.H monopole l (row.flight.promptAt age p) a)))).prod
    row.phase age • arms.comp ((row.flight.fly age).toContinuousLinearMap.comp
      (row.band.enter.toLinearIsometry.toContinuousLinearMap.comp
        (P.incident.toPorts 0).toLinearIsometry.toContinuousLinearMap))
  else 0

/-- On a valid opening tag the input uses the original converted ports. -/
theorem openingRight_apply (j : ℕ) (q : Front.Fine)
    (hl : Canonical.BH.valid s (atAge q 0 (opens (key q.1)) 0)) (z : x.H.E) :
    let l := atAge q 0 (opens (key q.1)) 0
    let row := P.row (r j) (radius_pos j) l hl q.2.2
    let age := opens (key l)
    P.openingRight j q z =
      row.phase age • row.flight.applyConverted (P.pulse l q.2.2) age (P.incident.toPorts 0 z) := by
  dsimp only
  rw [openingRight, dite_eq_left hl]
  rfl

/-- Each arm pull, hence the ordered word, is contractive on the whole right space. -/
theorem openingRight_contract (j : ℕ) (q : Front.Fine) (z : x.H.E) :
    ‖P.openingRight j q z‖ ≤ ‖z‖ := by
  by_cases hl : Canonical.BH.valid s (atAge q 0 (opens (key q.1)) 0)
  · rw [P.openingRight_apply j q hl z]
    let l := atAge q 0 (opens (key q.1)) 0
    let row := P.row (r j) (radius_pos j) l hl q.2.2
    let age := opens (key l)
    let p := Real.sqrt (M l * total l * prompt l) • P.pulse l q.2.2
    let U (a : Fin 5) := x.F.D (armMode (c := c) P.H monopole l (row.flight.promptAt age p) a)
    let arms := List.ofFn fun a : Fin 5 => (row.flight.arms a).pull (unitaryOp (U a))
    have harm (a : Fin 5) : ‖(row.flight.arms a).pull (unitaryOp (U a))‖ ≤ 1 :=
      (QG.Witness.pullNorm _ _).trans (U a).toLinearIsometry.norm_toContinuousLinearMap_le
    have hne : arms ≠ [] := by
      intro h
      have hlength := congrArg List.length h
      simp [arms] at hlength
    have hword : ‖arms.prod‖ ≤ 1 := by
      apply (List.norm_prod_le' hne).trans
      have hbound (A : Op x.H) (hA : A ∈ arms) : ‖A‖ ≤ 1 := by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hA
        exact harm a
      simpa using List.prod_map_le_prod_map₀ (s := arms) norm (fun _ => (1 : ℝ))
        (fun A _ => norm_nonneg A) hbound
    let v := row.flight.fly age (row.band.enter (P.incident.toPorts 0 z))
    change ‖row.phase age • arms.prod v‖ ≤ ‖z‖
    rw [norm_smul, row.phaseUnit, one_mul]
    apply (arms.prod.le_of_opNorm_le hword v).trans
    rw [one_mul, show ‖v‖ = ‖z‖ from ((row.flight.fly age).norm_map _).trans
      ((row.band.enter.norm_map _).trans ((P.incident.toPorts 0).norm_map z))]
  · rw [openingRight, dite_eq_right hl, zero_apply, norm_zero]
    exact norm_nonneg z

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F}

/-- On a live key the original opening action is the installed frozen field. -/
theorem openingRight_installed (a : Canonical.BH.Inputs sys) (rows : StoppedRows a)
    (j : ℕ) (k : Canonical.BH.IdleLaw.Live sys) (q : Front.Fine) (hq : key q.1 = k.val)
    (z : x.H.E) :
    (installed a rows).openingRight j q z =
      a.released.frozen (Canonical.SpatialInput.oldLabel q) (a.released.incident.field.symm z) := by
  let u := opens (key q.1)
  have hl : Canonical.BH.valid sys.clock.s (atAge q 0 u 0) := by
    have hv := k.property.1
    rw [← hq] at hv
    exact hv
  rw [(installed a rows).openingRight_apply j q hl z]
  have eq := a.released.frozenAt (r j) (radius_pos j) q 0 u 0 hl (a.released.incident.toPorts 0 z)
  exact eq.trans (congrArg (a.released.frozen (Canonical.SpatialInput.oldLabel q))
    ((a.released.incident.identify 0).apply_symm_apply (a.released.incident.field.symm z)))

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
