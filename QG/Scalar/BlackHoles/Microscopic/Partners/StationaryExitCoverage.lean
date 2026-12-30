import QG.Scalar.BlackHoles.Microscopic.Partners.ComparisonTerminalDate
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitHistorySector
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningExit

/-! Exact aperture coverage of the finite ordinary extraction. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic.ComparisonVacuum

open private terminal_monopole from QG.Scalar.BlackHoles.Microscopic.Partners.ComparisonVacuumVisit
open private read_step from QG.Scalar.BlackHoles.Microscopic.Partners.ComparisonTerminalDate
open private terminalLine_le from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBands
open private boundary_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}
  (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)
  (X : ExitBands.Data (gate (F := F) G A E) P)

private theorem terminal_paths_in_sector {M n : ℕ} (a : Row d M) (p : Path d M n)
    (hp : amplitude (F := F) G A E a p ≠ 0)
    (ha : 0 < level a) (hz : level (lastRow a p) = 0) :
    ∃ k < n, ExitBands.Sector X k (physicalHistory x H d G.spacing_pos n (words p)) := by
  obtain ⟨k, ⟨hk, hb, hzero, hterminal⟩, _⟩ := terminal_date G A E a p hp ha hz
  refine ⟨k, hk, TerminalBand.physicalHistory_sector X G.spacing_pos
    (fun l hl => (terminalLine_le G A E ((X.exactLines l).mp hl)).1)
    (words p) hk hterminal ?_ ?_⟩
  · intro i hi
    have hmode := terminal_monopole hterminal hi
    refine ⟨hmode, (X.exactLines i.2).mpr ?_⟩
    obtain ⟨e, he, hw, hc⟩ := read_step G A E a p hp hk
    have hz' : level e.1 = 0 := (congrArg level he).trans hzero
    have hrow : (row e.1).val = 0 := by
      have hdim : dimension d (level e.1) = 1 :=
        (congrArg (dimension d) hz').trans (visit_dimension_zero d)
      have ht := (row e.1).isLt.trans_le hdim.le
      omega
    change (gate (F := F) G A E).C (level e.1, (row e.1).val, (word e).val)
      (level (state a p k), (row (state a p k)).val, 0) ≠ 0 at hc
    have heq : (level e.1, (row e.1).val, (word e).val) = (0, 0, (words p k).val) :=
      Prod.ext hz' (Prod.ext hrow (congrArg Subtype.val hw))
    rw [heq] at hc
    exact ⟨_, hb, row (state a p k), (words p k).val,
      pow_pos (norm_pos_iff.mpr hc) _, by simpa only [show (monopole, i.2) = i from Prod.ext hmode.symm rfl] using hi⟩
  · intro l hl hne i hi
    obtain ⟨e, _, hw, hc⟩ := read_step G A E a p hp hl
    have ht : 0 < transition (gate (F := F) G A E) (level (state a p l)) (word e).val :=
      (stationaryTransition_of_coefficient (row (state a p l)) (row e.1) hc).1
    rw [hw] at ht
    have hu := (state a p l).1.property
    rcases hu with hu | hu | hu | hu
    · have hv := ground_word G A E (state a p l) e hc hu
      rw [hw.symm.trans hv] at hi
      simp at hi
    · exact X.earlier _ (Or.inl hu) _ ht i hi
    · exact X.earlier _ (Or.inr hu) _ ht i hi
    · have hv := other_words_vacuum G A E a p hp hk (boundary_pos G hb) hzero hl
          (lt_or_gt_of_ne hne |>.elim (fun h => Or.inr ⟨h, hu⟩) Or.inl)
      rw [hv] at hi
      simp at hi

/-- The comparison walk's finite extracted prefix has zero failure
projection whenever the final visit lies within the cubic aperture.
The initial row is the ordinary microscopic vacuum column. -/
theorem extract_failure_zero (C : TerminalBand.Basis c d X.lines H)
    (hm : 0 < terminalSize d) (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {M n aperture : ℕ} (a : Row d M) (ha : 0 < level a) (hDate : n ≤ aperture + 1) :
    TerminalBand.read C (terminalSize d) aperture none
      (visitExitAt (visitStep x H d G.spacing_pos (gate (F := F) G A E))
        (visitFree d x) (visitEmpty d x.H) n (visitBody d x.H (level a) (row a) x.F.o)) = 0 := by
  rw [extract G A E x H hsep, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hz, hcoef⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨k, hk, hs⟩ := terminal_paths_in_sector G A E X a p hcoef ha hz
  rw [map_smul, TerminalBand.read_none_of_sector X C hm (by omega) hs, smul_zero]

end QG.Scalar.Microscopic.ComparisonVacuum

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Exit entry)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {copies : ℕ} (D : PhysicalShapeDyads.Family B copies)
  (q : Fin copies) (l : D.Late) (E : Inputs B l.val.val)
  (X : ExitBands.Data (opening D q l E).gates (opening D q l E).ports)
  (C : TerminalBand.Basis c E.d X.lines B.H)

/-- Install the canonical terminal decoder on the selected opening.
The only numerical premise is that the selected finite read lies in
the original date aperture. -/
def openingExitOfSlots
    (hslots : (opening D q l E).noSlots ≤ ⌊r l.val.val.1 ^ 3⌋₊ + 1) :
    Exit (opening D q l E) :=
  openingExit D q l E X C fun j => by
    let M := opening D q l E
    let m := entry E.d B
    have hm : 0 < m := by
      by_contra! h
      have hzero : m = 0 := Nat.eq_zero_of_le_zero h
      have h := E.entryHigh
      change threshold l.val.val < IdleLaw.mass l.val.val m at h
      simp only [hzero, IdleLaw.mass, Nat.cast_zero, zero_mul] at h
      exact h.not_ge (by unfold threshold r; positivity)
    let a : ComparisonVacuum.Row E.d m :=
      ⟨⟨⟨m, Nat.lt_succ_self m⟩, Or.inr (Or.inl E.entryBand)⟩, j⟩
    rw [show x.o = x.F.o from x.Q.vacuum]
    exact ComparisonVacuum.extract_failure_zero E.contact E.allocation E.exterior X C
      (openingTerminalSize_pos D l E) E.thresholdGap a hm hslots

open private terminalLine_le from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBands
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-- Use the full terminal-band basis on the exact finite line set. The
construction is independent of any basis chosen for the occupied states. -/
def openingDatedExit
    (hslots : (opening D q l E).noSlots ≤ ⌊r l.val.val.1 ^ 3⌋₊ + 1) :
    Exit (opening D q l E) :=
  openingExitOfSlots D q l E X
    (TerminalBand.basis (c := c) (d := E.d) (lines := X.lines) B.H E.contact.spacing_pos
      (fun n hn => (terminalLine_le E.contact E.allocation E.exterior ((X.exactLines n).mp hn)).1))
    hslots

/-- The table's own slot bound puts the literal extraction in the
cubic aperture, so the terminal bands suffice to produce its decoder. -/
theorem Family.eventually_datedExit (A : Family B) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ExitBands.Data (A.table.atKey l).gates (A.table.atKey l).ports →
      Nonempty (Exit (A.table.atKey l)) := by
  filter_upwards [A.table.bounds 0 1 zero_lt_one] with j hj l hl X
  have hs : ((A.table.atKey l).noSlots : ℝ) ≤ r l.val.1 ^ 3 := by
    rw [hl, ← Real.rpow_natCast (r j)]
    simpa only [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num] using (hj l hl).1
  exact ⟨openingDatedExit A.charts A.copy (late A.charts A.floor l) (A.atKey l) X
    ((Nat.le_floor hs).trans (Nat.le_succ _))⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
