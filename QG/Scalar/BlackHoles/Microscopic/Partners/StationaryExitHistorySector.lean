import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandBasis
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates

/-! A timed ordinary Fock history satisfies both terminal phase tests
when its one terminal word is separated from every other slot. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.TerminalBand

open private visit_coeff_spectator visit_coeff_terminal_band visit_coeff_terminal_slot
  slotPart_integrals wordOverlap_scaled terminal_size from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
open private cis_nat_pow from QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s} {H : Harmonics}
  {F : Barrier} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

private theorem history_phase (hs : 0 < spacing s) (u : ℕ → VisitSlotWord)
    {N a : ℕ} (ha : a < N)
    (hsize : (u a).val.sum (fun _ n => n) = terminalSize d) (t : ℝ) {f f' : Amp}
    (hf : Amplitude f) (hf' : Amplitude f')
    (hcoeff : ∀ k < N, ∀ i ∈ (u k).val.support,
      pairAmp (wave c H d i (-(k : ℤ))) f' =
        (if k = a then cis t else 1) * pairAmp (wave c H d i (-(k : ℤ))) f) :
    ⟪physicalHistory x H d hs N u, x.F.expVec f'⟫_ℂ =
      cis (t * terminalSize d) * ⟪physicalHistory x H d hs N u, x.F.expVec f⟫_ℂ := by
  have h : ⟪x.F.expVec f', physicalHistory x H d hs N u⟫_ℂ =
      conj (cis t ^ terminalSize d) * ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ := by
    rw [physicalHistory_coherent x H d hs N u f' hf', physicalHistory_coherent x H d hs N u f hf]
    unfold PartnerHistory.ordinaryOverlap
    calc
      _ = ∏ k ∈ Finset.range N, (if k = a then conj (cis t ^ terminalSize d) else 1) *
          conj (PartnerPorts.wordOverlap c H d (-(k : ℤ)) (u k).val f) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [wordOverlap_scaled H _ _ _ (hcoeff k (Finset.mem_range.mp hk)), map_mul]
        by_cases h : k = a
        · subst k
          simp [hsize]
        · simp [h]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr ha)]
  simpa only [map_mul, starRingEnd_self_apply, inner_conj_symm, cis_nat_pow] using congrArg conj h

/-- The literal terminal word has the canonical particle count, and
all ordinary spectators may occupy arbitrary angular modes. -/
theorem physicalHistory_sector (E : ExitBands.Data g P) (hs : 0 < spacing s)
    (hpos : ∀ l ∈ E.lines, 0 < l) (u : ℕ → VisitSlotWord)
    {N a m : ℕ} (ha : a < N) (hterminal : terminal d m (u a).val)
    (hline : ∀ i ∈ (u a).val.support, i.1 = monopole ∧ i.2 ∈ E.lines)
    (hbefore : ∀ k < N, k ≠ a → ∀ i ∈ (u k).val.support,
      Disjoint (closure (ExitBands.bands d E.lines)) (closure (PartnerPorts.portBand d i.2))) :
    ExitBands.Sector E a (physicalHistory x H d hs N u) := by
  intro t f hf
  have hslot := (slotPart_integrals H E.lines a f (E.amplitude a)).1
  have hb := bandPart_valid (c := c) (d := d) E.lines hf
  refine ⟨history_phase hs u ha (terminal_size hterminal) t hf
    (amplitude_add hf (amplitude_smul _ hb)) ?_,
    history_phase hs u ha (terminal_size hterminal) t hf
      (amplitude_add hf (amplitude_smul _ hslot)) ?_⟩
  · intro k hk i hi
    by_cases he : k = a
    · subst k
      rw [ite_eq_left rfl]
      exact visit_coeff_terminal_band H E.lines i _ (hline i hi).2 t f
    · rw [ite_eq_right he, one_mul]
      exact (visit_coeff_spectator H E.lines i _ (hbefore k hk he i hi) a t f).1
  · intro k hk i hi
    by_cases he : k = a
    · subst k
      rw [ite_eq_left rfl]
      exact visit_coeff_terminal_slot H E.lines a t hs hpos (E.amplitude a) hf
        i ((u a).property i hi) (hline i hi).1 (hline i hi).2
    · rw [ite_eq_right he, one_mul]
      exact (visit_coeff_spectator H E.lines i _ (hbefore k hk he i hi) a t f).2

end QG.Scalar.Microscopic.TerminalBand
