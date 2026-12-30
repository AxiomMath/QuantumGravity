import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandBasis
import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalOccupationPhase
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates

/-! Exact simultaneous terminal-band and terminal-slot number
projections on the full physical Fock space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.BH hiding count
open QG.Boson QG.Canonical QG.Recognition QG.Scalar.Microscopic.TerminalOccupation
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.TerminalBand

set_option maxHeartbeats 1200000

open private slotPart_integrals from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
open private visitRemainder amplitude_ae from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s} {H : Harmonics}
  {lines : Finset ℕ} (U : Basis c d lines H)

private def slotModes (a : ℕ) (i : U.carrier) : Prop := ∃ l : lines, U.slot (a,l) = i

private theorem slotModes_disjoint {a b : ℕ} (hab : a ≠ b) (i : U.carrier) :
    slotModes U a i → ¬slotModes U b i := by
  rintro ⟨l, rfl⟩ ⟨k, h⟩
  exact hab (congrArg Prod.fst (U.slot.injective h.symm))

include U in
private theorem slotAmplitude_valid (a : ℕ) (l : ℕ) (hl : l ∈ lines) :
    Amplitude (ExitBands.monopoleAt c H d a l) :=
  amplitude_ae (U.mode_valid (U.slot (a,⟨l,hl⟩))) (U.slot_amplitude (a,⟨l,hl⟩))

private theorem slotPart_pair (a : ℕ) (f : Amp) (i : U.carrier) :
    pairAmp (U.mode i) (ExitBands.slotPart c H d lines a f) =
      if slotModes U a i then pairAmp (U.mode i) f else 0 := by
  rw [(slotPart_integrals H lines a f (slotAmplitude_valid U a)).2 _ (U.mode_valid i)]
  have hb (l : ℕ) (hl : l ∈ lines) :
      pairAmp (U.mode i) (ExitBands.monopoleAt c H d a l) =
        if i = U.slot (a,⟨l,hl⟩) then 1 else 0 := by
    rw [← realFrame_pair_congr EventuallyEq.rfl (U.slot_amplitude (a,⟨l,hl⟩))]
    exact U.gram i (U.slot (a,⟨l,hl⟩))
  by_cases hi : slotModes U a i
  · obtain ⟨k, hk⟩ := hi
    rw [ite_eq_left ⟨k,hk⟩, Finset.sum_eq_single_of_mem k.val k.property]
    · rw [hb _ k.property, ite_eq_left hk.symm, mul_one, ← realFrame_pair_congr (U.slot_amplitude (a,k))
        (EventuallyEq.rfl (f := f))]
      exact congrArg (fun z : U.carrier => pairAmp (U.mode z) f) hk
    · intro l hl hne
      rw [hb l hl, ite_eq_right (fun h => hne (congrArg (fun p : ℕ × lines => p.2.val)
        (U.slot.injective (h.symm.trans hk.symm)))), mul_zero]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun l hl => by
      rw [hb l hl, ite_eq_right (fun h => hi ⟨⟨l,hl⟩,h.symm⟩), mul_zero]

private theorem slotPart_remainder (a : ℕ) (f : Amp) (r : RemainderAmplitude U.mode) :
    pairAmp (ExitBands.slotPart c H d lines a f) r.val.val = 0 := by
  rw [← pair_conj r.val.val (ExitBands.slotPart c H d lines a f),
    (slotPart_integrals H lines a f (slotAmplitude_valid U a)).2 _ r.val.property]
  have hz : (∑ l ∈ lines, pairAmp (ExitBands.monopoleAt c H d a l) f *
      pairAmp r.val.val (ExitBands.monopoleAt c H d a l)) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have he : pairAmp r.val.val (ExitBands.monopoleAt c H d a l) = 0 := by
        have hpair : pairAmp r.val.val (U.mode (U.slot (a,⟨l,hl⟩))) =
            pairAmp r.val.val (ExitBands.monopoleAt c H d a l) :=
          realFrame_pair_congr EventuallyEq.rfl (U.slot_amplitude (a,⟨l,hl⟩))
        rw [← hpair, ← pair_conj (U.mode (U.slot (a,⟨l,hl⟩))) r.val.val,
          r.property (U.slot (a,⟨l,hl⟩)), map_zero]
      rw [he, mul_zero]
  rw [hz, map_zero]

private theorem bandPart_remainder (f : Amp) (r : RemainderAmplitude U.mode) :
    pairAmp (ExitBands.bandPart c d lines f) r.val.val = 0 := by
  have hr := U.remainder_bandPart r.val.property r.property
  change (∫ k : Space3, ∑ i, conj (ExitBands.bandPart c d lines f k i) * r.val.val k i) = 0
  calc
    _ = ∫ _ : Space3, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hr] with k hk
      by_cases he : frequency c k ∈ ExitBands.bands d lines
      · have hz : r.val.val k = 0 := by simpa [ExitBands.bandPart, he] using hk
        simp [hz]
      · simp [ExitBands.bandPart, he]
    _ = _ := integral_zero _ _

private theorem modeGram (i j : U.carrier) :
    pairAmp (U.mode i) (U.mode j) =
      @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0 := by
  by_cases h : i = j <;> simpa [h] using U.gram i j

private def chart : x.H.E ≃ₗᵢ[ℂ] lp
    (fun _ : U.carrier →₀ ℕ => (visitRemainder U.mode (visitSectors x)).E) 2 :=
  coordinates (visitSectors x) U.mode U.mode_valid (modeGram U)

private theorem bandPhase_coordinates {f : Amp} (hf : Amplitude f) (t : ℝ) (n : U.carrier →₀ ℕ) :
    chart (x := x) U ((visitSectors x).expVec (ExitBands.phase (ExitBands.bandPart c d lines) t f)) n =
      cis (t * (count (fun _ => True) n : ℝ)) • chart (x := x) U ((visitSectors x).expVec f) n := by
  let g := ExitBands.phase (ExitBands.bandPart c d lines) t f
  have hb := bandPart_valid (c := c) (d := d) lines hf
  have hg : Amplitude g := amplitude_add hf (amplitude_smul _ hb)
  refine phase_coordinates (ι := U.carrier) (K := x.H) (visitSectors x) U.mode U.mode_valid
    (modeGram U) (fun _ => True) t (f := f) (g := g) hf hg ?_ ?_ n
  · intro i
    rw [show g = f + (cis t - 1) • ExitBands.bandPart c d lines f from rfl, pair_add_right hf (amplitude_smul _ hb) (U.mode_valid i),
      pair_smul_right, U.bandPart_pair, ite_eq_left trivial]
    ring
  · intro r
    rw [show g = f + (cis t - 1) • ExitBands.bandPart c d lines f from rfl, pair_add_left hf (amplitude_smul _ hb) r.val.property,
      pair_smul_left, bandPart_remainder U f r, mul_zero, add_zero]

private theorem slotPhase_coordinates (a : ℕ) {f : Amp} (hf : Amplitude f) (t : ℝ)
    (n : U.carrier →₀ ℕ) :
    chart (x := x) U ((visitSectors x).expVec (ExitBands.phase (ExitBands.slotPart c H d lines a) t f)) n =
      cis (t * (count (slotModes U a) n : ℝ)) • chart (x := x) U ((visitSectors x).expVec f) n := by
  let g := ExitBands.phase (ExitBands.slotPart c H d lines a) t f
  have hb := (slotPart_integrals H lines a f (slotAmplitude_valid U a)).1
  have hg : Amplitude g := amplitude_add hf (amplitude_smul _ hb)
  refine phase_coordinates (ι := U.carrier) (K := x.H) (visitSectors x) U.mode U.mode_valid
    (modeGram U) (slotModes U a) t (f := f) (g := g) hf hg ?_ ?_ n
  · intro i
    rw [show g = f + (cis t - 1) • ExitBands.slotPart c H d lines a f from rfl, pair_add_right hf (amplitude_smul _ hb) (U.mode_valid i),
      pair_smul_right, slotPart_pair U a f i]
    split_ifs <;> ring
  · intro r
    rw [show g = f + (cis t - 1) • ExitBands.slotPart c H d lines a f from rfl, pair_add_left hf (amplitude_smul _ hb) r.val.property,
      pair_smul_left, slotPart_remainder U a f r, mul_zero, add_zero]

private def event (m a : ℕ) (n : U.carrier →₀ ℕ) : Prop :=
  count (fun _ => True) n = m ∧ count (slotModes U a) n = m

private theorem event_unique {m a b : ℕ} (hm : 0 < m) {n : U.carrier →₀ ℕ}
    (ha : event U m a n) (hb : event U m b n) : a = b := by
  by_contra h
  have hcount : count (slotModes U a) n + count (slotModes U b) n ≤ count (fun _ => True) n := by
    unfold count Finsupp.sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hai : slotModes U a i
    · simp [hai, slotModes_disjoint U h i hai]
    · by_cases hbi : slotModes U b i <;> simp [hai, hbi]
  rw [ha.2, hb.2, ha.1] at hcount
  omega

variable {F : Barrier} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}

/-- The simultaneous occupation event is exactly the two coherent
phase identities in the canonical terminal decoder. -/
theorem event_decode (E : ExitBands.Data g P) (U : Basis c d E.lines H)
    (a : ℕ) (v : x.H.E) :
    project (chart (x := x) U) (event U (terminalSize d) a) v = v ↔ ExitBands.Sector E a v := by
  have hp (part : Amp → Amp) t {f : Amp} (hf : Amplitude f) (hv : Amplitude (ExitBands.phase part t f)) :
      x.F.expVec (ExitBands.phase part t f) = (visitSectors x).expVec (ExitBands.phase part t f) ∧
      x.F.expVec f = (visitSectors x).expVec f :=
    ⟨(visitSectors_expVec x _ hv).symm, (visitSectors_expVec x _ hf).symm⟩
  have hband t f (hf : Amplitude f) := hp (ExitBands.bandPart c d E.lines) t hf
    (amplitude_add hf (amplitude_smul _ (bandPart_valid (c := c) (d := d) E.lines hf)))
  have hslot t f (hf : Amplitude f) := hp (ExitBands.slotPart c H d E.lines a) t hf
    (amplitude_add hf (amplitude_smul _
      (slotPart_integrals H E.lines a f (slotAmplitude_valid U a)).1))
  have hB := phase_iff (K := x.H) (ι := U.carrier) (visitSectors x) (chart (x := x) U) (terminalSize d) v
    (p := fun _ => True) (g := ExitBands.phase (ExitBands.bandPart c d E.lines))
    (fun t f hf n => bandPhase_coordinates (x := x) U hf t n)
  have hS := phase_iff (K := x.H) (ι := U.carrier) (visitSectors x) (chart (x := x) U) (terminalSize d) v
    (p := slotModes U a) (g := ExitBands.phase (ExitBands.slotPart c H d E.lines a))
    (fun t f hf n => slotPhase_coordinates (x := x) U a hf t n)
  refine (project_fix_iff (chart (x := x) U) (event U (terminalSize d) a) v).trans ?_
  constructor
  · intro hz t f hf
    have hband' := hB.mpr (fun n hn => hz n (fun he => hn he.1)) t f hf
    have hslot' := hS.mpr (fun n hn => hz n (fun he => hn he.2)) t f hf
    rw [← (hband t f hf).1, ← (hband t f hf).2] at hband'
    rw [← (hslot t f hf).1, ← (hslot t f hf).2] at hslot'
    exact ⟨hband', hslot'⟩
  · intro h
    have h₁ := hB.mp (fun t f hf => by
      rw [← (hband t f hf).1, ← (hband t f hf).2]; exact (h t f hf).1)
    have h₂ := hS.mp (fun t f hf => by
      rw [← (hslot t f hf).1, ← (hslot t f hf).2]; exact (h t f hf).2)
    intro n he
    by_cases hh : count (fun _ => True) n = terminalSize d
    · exact h₂ n (fun h' => he ⟨hh,h'⟩)
    · exact h₁ n hh

end QG.Scalar.Microscopic.TerminalBand
