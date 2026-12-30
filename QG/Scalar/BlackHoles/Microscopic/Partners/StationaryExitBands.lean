import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Canonical.BlackHoles.ExitBands

/-! The exact finite set of terminal-frequency lines in the installed
contact, separated from ordinary outgoing words and the partner code. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.StationaryExterior

open private index_ge_of_mem mass_mono lowBand_mass_le from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}

variable (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)

private abbrev gate := stationaryGatesWithExterior (F := F) G A E

private theorem terminalLine_transition {l : ℕ} (h : ExitBands.terminalLine (gate (F := F) G A E) l) :
    ∃ m, boundary d m ∧ ∃ ν : IdleLaw.Word, 0 < transition (gate (F := F) G A E) m ν ∧
      (monopole, l) ∈ ν.support := by
  obtain ⟨m, hm, i, ν, hv, hν⟩ := h
  have hc : (gate (F := F) G A E).C (0,0,ν) (m,i.val,0) ≠ 0 := by
    intro hzero
    simp [hzero] at hv
  let zeroRow : Fin (dimension d 0) := ⟨0, by rw [visit_dimension_zero]; decide⟩
  exact ⟨m, hm, ν, (stationaryTransition_of_coefficient i zeroRow hc).1, hν⟩

private theorem terminalLine_le {l : ℕ} (h : ExitBands.terminalLine (gate (F := F) G A E) l) :
    0 < l ∧ l ≤ ⌊d.C * Real.sqrt (length₂ s) / spacing s⌋₊ := by
  obtain ⟨m, hm, ν, hv, hi⟩ := terminalLine_transition G A E h
  have hcharge := stationaryTransition_charge hv
  have hm' : (m : ℝ) ≤ d.C * Real.sqrt (length₂ s) / spacing s :=
    (le_div_iff₀ G.spacing_pos).mpr hm.2
  exact ⟨hcharge.2 _ hi, (index_ge_of_mem hi).trans (hcharge.1.trans (Nat.le_floor hm'))⟩

/-- The literal terminal lines of the exterior-completed gate. -/
def exitLines : Finset ℕ :=
  (Finset.range (⌊d.C * Real.sqrt (length₂ s) / spacing s⌋₊ + 1)).filter
    (ExitBands.terminalLine (gate (F := F) G A E))

theorem mem_exitLines {l : ℕ} :
    l ∈ exitLines (F := F) G A E ↔ ExitBands.terminalLine (gate (F := F) G A E) l := by
  rw [exitLines, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (terminalLine_le G A E h).2, h⟩⟩

private theorem terminal_word_index_lower {m : ℕ} {ν : IdleLaw.Word}
    (ht : terminal d m ν) {l : ℕ} (hl : (monopole, l) ∈ ν.support) :
    (2/5 : ℝ) * ((m : ℝ) / (terminalSize d / 2 : ℕ) - 1) ≤ (l : ℝ) := by
  obtain ⟨_, a, b, hab, rfl⟩ := ht
  have hparts : ∃ i, l = a i ∨ l = b i := by
    by_contra! h
    have hz : (∑ i, (Finsupp.single (monopole, a i) 1 + Finsupp.single (monopole, b i) 1) :
        IdleLaw.Word) (monopole, l) = 0 := by
      simp only [Finsupp.finsetSum_apply, Finsupp.add_apply]
      apply Finset.sum_eq_zero
      intro i _
      have h₁ : (monopole, a i) ≠ (monopole, l) := fun he => (h i).1 (congrArg Prod.snd he).symm
      have h₂ : (monopole, b i) ≠ (monopole, l) := fun he => (h i).2 (congrArg Prod.snd he).symm
      simp [Finsupp.single_eq_of_ne h₁.symm, Finsupp.single_eq_of_ne h₂.symm]
    exact (Finsupp.mem_support_iff.mp hl) hz
  obtain ⟨i, hi⟩ := hparts
  let u : ℝ := (a i + b i : ℕ)
  have hu₀ : 0 ≤ u := Nat.cast_nonneg _
  have hFloor : (m : ℝ) / (terminalSize d / 2 : ℕ) - 1 ≤ u := by
    refine (le_of_lt (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _))).trans (hab i).1.1
  have hmul : (2/5 : ℝ) * ((m : ℝ) / (terminalSize d / 2 : ℕ) - 1) ≤ (2/5 : ℝ) * u :=
    mul_le_mul_of_nonneg_left hFloor (by norm_num)
  have hua : (2/5 : ℝ) * u ≤ (a i : ℝ) := by
    by_cases hzero : u = 0
    · rw [hzero, mul_zero]
      positivity
    · apply (le_div_iff₀ (lt_of_le_of_ne hu₀ (Ne.symm hzero))).mp
      change (2/5 : ℝ) ≤ (a i : ℝ) / ((a i + b i : ℕ) : ℝ)
      have ha := (hab i).2.1
      norm_num at ha ⊢
      exact ha
  have hub : (2/5 : ℝ) * u ≤ (b i : ℝ) := by
    by_cases hzero : u = 0
    · rw [hzero, mul_zero]
      positivity
    · have h := (div_le_iff₀ (lt_of_le_of_ne hu₀ (Ne.symm hzero))).mp (hab i).2.2
      have he : u = (a i : ℝ) + (b i : ℝ) := Nat.cast_add _ _
      linarith only [h, he, hu₀]
  rcases hi with h | h <;> rw [h]
  · exact hmul.trans hua
  · exact hmul.trans hub

/-- The half-spacing cell around an active terminal frequency has a
lower edge determined by the actual terminal word floor. -/
theorem exitLine_lower {l : ℕ} (h : l ∈ exitLines (F := F) G A E) :
    (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) / (terminalSize d / 2 : ℕ) - spacing s)
      ≤ mass s l := by
  obtain ⟨m, hm, ν, hv, hi⟩ := terminalLine_transition G A E ((mem_exitLines G A E).mp h)
  have ht := stationaryTransition_terminal hm hv (Finsupp.support_nonempty_iff.mp ⟨_,hi⟩)
  have hlo := terminal_word_index_lower ht hi
  have hlo' := mul_le_mul_of_nonneg_right hlo G.spacing_pos.le
  have hm' := div_le_div_of_nonneg_right hm.1 (Nat.cast_nonneg (α := ℝ) (terminalSize d / 2))
  calc
    _ ≤ (2/5 : ℝ) * (mass s m / (terminalSize d / 2 : ℕ) - spacing s) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hm' _) (by norm_num)
    _ = ((2/5 : ℝ) * ((m : ℝ) / (terminalSize d / 2 : ℕ) - 1)) * spacing s := by
      unfold IdleLaw.mass
      ring
    _ ≤ _ := hlo'

private theorem ordinaryLine_upper (hL : 0 < length₂ s) {m : ℕ} (hm : main d m ∨ lowRange d m)
    {ν : IdleLaw.Word} (hν : 0 < transition (gate (F := F) G A E) m ν) {i : Bin}
    (hi : i ∈ ν.support) :
    mass s i.2 + spacing s/2 ≤
      max (d.high / s.2.1 + spacing s/2) ((1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s) := by
  have hil := ((gate (F := F) G A E).slots.bands m i).mp ((stationaryTransition_ordinary hm hν).2 hi)
  rcases hm with hm | hm
  · have hband := hil.2
    rw [ite_eq_left hm] at hband
    have hz : mass s i.2 ≤ d.high/s.2.1 :=
      (le_div_iff₀ G.total_pos).mpr (by simpa only [mul_comm] using hband.2.2)
    exact (add_le_add_left hz _).trans (le_max_left _ _)
  · have hz := lowBand_mass_le G.total_pos hL hm hil
    exact (show mass s i.2 + spacing s/2 ≤ (1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s
      by linarith only [hz]).trans (le_max_right _ _)

/-- Physical frequency data for the finite terminal reader. The one
strict gap separates every ordinary word from the terminal band,
including the closures of their profiles. -/
def exitBands (hL : 0 < length₂ s) (K : StationaryPartnerDesign P)
    (hgap : max (d.high / s.2.1 + spacing s/2) ((1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s) <
      (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) / (terminalSize d / 2 : ℕ) - spacing s)
        - spacing s / 2) :
    ExitBands.Data (gate (F := F) G A E) P where
  lines := exitLines G A E
  exactLines := fun _ => mem_exitLines G A E
  earlier := by
    intro m hm ν hν i hi
    let low := (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) /
      (terminalSize d / 2 : ℕ) - spacing s) - spacing s / 2
    have hterm : closure (ExitBands.bands d (exitLines (F := F) G A E)) ⊆ Ici low := by
      apply closure_minimal _ isClosed_Ici
      intro u hu
      obtain ⟨l, hl, hu⟩ := mem_iUnion₂.mp hu
      rw [stationaryPortBand_eq G.total_pos hL] at hu
      exact (sub_le_sub_right (exitLine_lower G A E hl) _).trans hu.1.le
    have hord : closure (PartnerPorts.portBand d i.2) ⊆ Iic (mass s i.2 + spacing s/2) := by
      apply closure_minimal _ isClosed_Iic
      rw [stationaryPortBand_eq G.total_pos hL]
      exact fun _ hv => hv.2.le
    exact Set.disjoint_left.mpr fun u hu hv =>
      ((hord hv).trans_lt ((ordinaryLine_upper G A E hL hm hν hi).trans_lt hgap)).not_ge (hterm hu)
  partner := by
    intro l hl
    have hterm : closure (ExitBands.bands d (exitLines (F := F) G A E)) ⊆ Iic (PartnerCode.cutoff s) := by
      apply closure_minimal _ isClosed_Iic
      intro u hu
      obtain ⟨j, hj, hu⟩ := mem_iUnion₂.mp hu
      obtain ⟨m, hm, ν, hv, hi⟩ := terminalLine_transition G A E ((mem_exitLines G A E).mp hj)
      have hBelow : u < PartnerCode.cutoff s := (stationaryUsed_port_below_cutoff
        G.total_pos hL K.ordinaryPorts (Or.inr (Or.inr (Or.inr hm))) hv hi).2 hu
      exact hBelow.le
    have hpartner : closure (PartnerPorts.portBand d l) ⊆ Ici (PartnerPorts.bandScale s / P.C) :=
      closure_minimal (fun _ hu => (P.bands l hl hu).1) isClosed_Ici
    exact Set.disjoint_left.mpr fun u hu hv => (K.partnerLower.trans_le (hpartner hv)).not_ge (hterm hu)
  amplitude := fun a l hl => visitWave_valid d G.spacing_pos c H (monopole,l)
    (terminalLine_le G A E ((mem_exitLines G A E).mp hl)).1 (-(a : ℤ))
  orthonormal := by
    intro a l k hl hk
    unfold ExitBands.monopoleAt
    rw [visitWave_orthonormal d G.spacing_pos c H _ _
      (terminalLine_le G A E ((mem_exitLines G A E).mp hl)).1
      (terminalLine_le G A E ((mem_exitLines G A E).mp hk)).1]
    simp

end QG.Scalar.Microscopic.StationaryExterior
