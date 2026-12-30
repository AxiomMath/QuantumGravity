import QG.Canonical.BlackHoles.PartnerCode

/-! The terminal number and the terminal temporal slot are tested on the same physical
scalar bands. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Canonical.ExitBands
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
  {μ : MeasureTheory.Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}

def terminalLine (g : Gates F d) (l : ℕ) : Prop :=
  ∃ m, boundary d m ∧ ∃ (j : Fin (dimension d m)) (ν : ScalarModel.BH.IdleLaw.Word),
    0 < ‖g.C (0, 0, ν) (m, j.val, 0)‖ ^ 2 ∧ (monopole, l) ∈ ν.support

theorem positiveTerminalWord (g : Gates F d) {m : ℕ} (hm : boundary d m)
    (j : Fin (dimension d m)) {ν : ScalarModel.BH.IdleLaw.Word} (hne : ν ≠ 0)
    (hpos : 0 < ‖g.C (0, 0, ν) (m, j.val, 0)‖ ^ 2) : terminal d m ν := by
  obtain ⟨word, hw⟩ := g.last m hm
  have hc : g.C (0, 0, ν) (m, j.val, 0) ≠ 0 := by
    intro h
    simp [h] at hpos
  rcases (hw j).2.2 _ hc with h | h
  · exact (hne (congrArg (fun b : ScalarModel.BH.IdleLaw.Address => b.2.2) h)).elim
  · have hν : ν = word j := congrArg (fun b : ScalarModel.BH.IdleLaw.Address => b.2.2) h
    rw [hν]
    exact (hw j).1

def bands (d : Mesh s) (lines : Finset ℕ) : Set ℝ :=
  ⋃ l ∈ lines, PartnerPorts.portBand d l

def monopoleAt (c : Constants) (H : Harmonics) (d : Mesh s) (a l : ℕ) : Amp :=
  wave c H d (monopole, l) (-(a : ℤ))

structure Data (g : Gates F d) (P : PartnerPorts.Data x H F d D) where
  lines : Finset ℕ
  exactLines : ∀ l, l ∈ lines ↔ terminalLine g l
  earlier : ∀ m, main d m ∨ lowRange d m → ∀ ν, 0 < transition g m ν →
    ∀ i ∈ ν.support, Disjoint (closure (bands d lines)) (closure (PartnerPorts.portBand d i.2))
  partner : ∀ l ∈ P.lines, Disjoint (closure (bands d lines)) (closure (PartnerPorts.portBand d l))
  amplitude : ∀ a l, l ∈ lines → Amplitude (monopoleAt c H d a l)
  orthonormal : ∀ a l k, l ∈ lines → k ∈ lines →
    pairAmp (monopoleAt c H d a l) (monopoleAt c H d a k) = if l = k then 1 else 0

def bandPart (c : Constants) (d : Mesh s) (lines : Finset ℕ) (f : Amp) : Amp :=
  (frequency c ⁻¹' bands d lines).indicator f

def slotPart (c : Constants) (H : Harmonics) (d : Mesh s) (lines : Finset ℕ)
    (a : ℕ) (f : Amp) : Amp :=
  ∑ l ∈ lines, pairAmp (monopoleAt c H d a l) f • monopoleAt c H d a l

def phase (part : Amp → Amp) (t : ℝ) (f : Amp) : Amp :=
  f + (cis t - 1) • part f

/-- The second count excludes terminal-band particles in other temporal
or angular modes. Both counts allow arbitrary occupations of the spectator. -/
def Sector (E : Data g P) (a : ℕ) (v : x.H.E) : Prop :=
  ∀ t f, Amplitude f →
    ⟪v, x.F.expVec (phase (bandPart c d E.lines) t f)⟫_ℂ =
      cis (t * terminalSize d) * ⟪v, x.F.expVec f⟫_ℂ ∧
    ⟪v, x.F.expVec (phase (slotPart c H d E.lines a) t f)⟫_ℂ =
      cis (t * terminalSize d) * ⟪v, x.F.expVec f⟫_ℂ

theorem monopoleAt_zero (a l : ℕ) {k : Space3} (hk : frequency c k ∉ PartnerPorts.portBand d l) :
    monopoleAt c H d a l k = 0 := by
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hnorm : ‖c.length • k‖ = frequency c k := by
    rw [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hport : d.port ((frequency c k - mass s l) / (2 * Real.pi / period d)) = 0 := by
    by_contra hp
    exact hk (d.profile.2.2.1 (subset_tsupport _ (Function.mem_support.mpr hp)))
  funext i
  simp [monopoleAt, wave, dilate, mode, hnorm, port, hport]

theorem phase_spectator (lines : Finset ℕ) (a : ℕ) (t : ℝ) (f : Amp)
    {k : Space3} (hk : frequency c k ∉ bands d lines) :
    phase (bandPart c d lines) t f k = f k ∧
    phase (slotPart c H d lines a) t f k = f k := by
  have hslot : slotPart c H d lines a f k = 0 := by
    simp only [slotPart, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    have hmem : PartnerPorts.portBand d l ⊆ bands d lines := by
      intro f hf
      exact Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨hl, hf⟩⟩
    rw [monopoleAt_zero a l (fun h => hk (hmem h)), smul_zero]
  exact ⟨by simp [phase, bandPart, hk], by simp [phase, hslot]⟩

end QG.Canonical.ExitBands
