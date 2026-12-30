import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitProjection

/-! Finite-aperture terminal date read and its failure projection. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic.TerminalOccupation
open scoped Classical

namespace QG.Scalar.Microscopic.TerminalBand

open private chart event event_unique from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitProjection

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s} {H : Harmonics}
  {lines : Finset ℕ} (U : Basis c d lines H)

private def date (m D : ℕ) (n : U.carrier →₀ ℕ) : Option (Fin (D+1)) :=
  if h : ∃ a : Fin (D+1), event U m a.val n then some h.choose else none

private theorem date_some_iff {m D : ℕ} (hm : 0 < m) (a : Fin (D+1)) (n : U.carrier →₀ ℕ) :
    date U m D n = some a ↔ event U m a.val n := by
  by_cases h : ∃ b : Fin (D+1), event U m b.val n
  · rw [date, dite_eq_left h, Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he =>
      Fin.ext (event_unique U hm h.choose_spec he)⟩
  · rw [date, dite_eq_right h]
    exact ⟨by simp, fun he => (h ⟨a,he⟩).elim⟩

/-- Terminal number/date readout, with all outside events in the
single failure projection. The time aperture cuts only the dates. -/
def read (m D : ℕ) (i : Option ℕ) : Op x.H :=
  project (chart U) (fun n => (date U m D n).map Fin.val = i)

theorem read_resolve (m D : ℕ) :
    (∀ i, Body.project (read (x := x) U m D i)) ∧
      Pairwise (fun i j => read (x := x) U m D i * read (x := x) U m D j = 0) ∧
      ∀ v : x.H.E, HasSum (fun i => read (x := x) U m D i v) v := by
  refine ⟨fun _ => project_isProjection _ _, fun i j hij => project_disjoint _ _ _ ?_, ?_⟩
  · intro n hi hj
    exact hij (hi.symm.trans hj)
  · intro v
    exact project_partition_injective (chart (x := x) U) (date U m D)
      (Option.map_injective Fin.val_injective) v

theorem read_outside (m D a : ℕ) (ha : D < a) : read (x := x) U m D (some a) = 0 := by
  apply project_eq_zero
  intro n
  cases date U m D n with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.some.injEq]
    exact fun h => (Nat.not_lt_of_ge (Nat.le_of_lt_succ k.isLt)) (h ▸ ha)

variable {F : Barrier} {g : Gates F d} {μ : MeasureTheory.Measure Mat3}
  {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

theorem read_decode (E : ExitBands.Data g P) (U : Basis c d E.lines H)
    (hm : 0 < terminalSize d) {a aperture : ℕ} (ha : a ≤ aperture) (v : x.H.E) :
    read (x := x) U (terminalSize d) aperture (some a) v = v ↔ ExitBands.Sector E a v := by
  let k : Fin (aperture+1) := ⟨a, Nat.lt_succ_of_le ha⟩
  have he : (fun n => (date U (terminalSize d) aperture n).map Fin.val = some a) =
      event U (terminalSize d) a := by
    funext n
    apply propext
    rw [← date_some_iff U hm k n]
    have hf : Function.Injective (Option.map (Fin.val : Fin (aperture+1) → ℕ)) :=
      Option.map_injective Fin.val_injective
    change (date U (terminalSize d) aperture n).map Fin.val = (some k).map Fin.val ↔ _
    exact hf.eq_iff
  unfold read
  rw [he]
  exact event_decode E U a v

/-- Once a column has a determined terminal date in the aperture,
its failure reading is zero. -/
theorem read_none_of_sector (E : ExitBands.Data g P) (U : Basis c d E.lines H)
    (hm : 0 < terminalSize d) {a aperture : ℕ} (ha : a ≤ aperture)
    {v : x.H.E} (hv : ExitBands.Sector E a v) :
    read U (terminalSize d) aperture none v = 0 := by
  have hv' := (read_decode E U hm ha v).mpr hv
  have h := (read_resolve (x := x) U (terminalSize d) aperture).2.1
    (show (none : Option ℕ) ≠ some a by simp)
  have hzero := DFunLike.congr_fun h v
  change read U (terminalSize d) aperture none
    (read U (terminalSize d) aperture (some a) v) = 0 at hzero
  rwa [hv'] at hzero

/-- A convergent sum of dated columns in the aperture has no failure
component. This applies directly to an interaction-picture prefix. -/
theorem read_none_of_sector_sum (E : ExitBands.Data g P) (U : Basis c d E.lines H)
    (hm : 0 < terminalSize d) {ι : Type} {v : x.H.E} {w : ι → x.H.E}
    (hw : HasSum w v) {aperture : ℕ}
    (h : ∀ i, ∃ a ≤ aperture, ExitBands.Sector E a (w i)) :
    read U (terminalSize d) aperture none v = 0 := by
  apply ((read U (terminalSize d) aperture none).hasSum hw).unique
  refine hasSum_zero.congr_fun fun i => ?_
  obtain ⟨a,ha,hs⟩ := h i
  exact read_none_of_sector E U hm ha hs

end QG.Scalar.Microscopic.TerminalBand
