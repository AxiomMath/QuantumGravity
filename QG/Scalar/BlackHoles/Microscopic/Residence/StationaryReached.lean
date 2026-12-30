import QG.Canonical.BlackHoles.PartnerCode
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! Reached levels and frequency separation for the actual stationary contact. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical Set MeasureTheory
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {g : Gates F d}

private theorem vacuum_ok (m : ℕ) (j : Fin (dimension d m)) :
    acceptable d m (m, j.val, 0) := ⟨by simp [index], j.isLt, by simp⟩

/-- A positive transition is exactly a word with a nonzero entry in
some literal vacuum input column at the associated destination. -/
theorem stationaryTransition_pos_iff {m : ℕ} {ν : IdleLaw.Word} :
    0 < transition g m ν ↔
      ∃ (j : Fin (dimension d m)) (k : Fin (dimension d (m-index ν))),
        g.C (m-index ν, k.val, ν) (m,j.val,0) ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    simp [transition, hz] at h
  · rintro ⟨j, k, hc⟩
    have hp : 0 < ‖g.C (m-index ν, k.val, ν) (m,j.val,0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hc)
    have hin : 0 < ∑ l : Fin (dimension d (m-index ν)),
        ‖g.C (m-index ν, l.val, ν) (m,j.val,0)‖ ^ 2 :=
      hp.trans_le (Finset.single_le_sum (fun l _ => sq_nonneg
        ‖g.C (m-index ν, l.val, ν) (m,j.val,0)‖) (Finset.mem_univ k))
    unfold transition
    apply div_pos _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt))
    exact hin.trans_le (Finset.single_le_sum (fun p _ => Finset.sum_nonneg
      (fun (l : Fin (dimension d (m-index ν))) _ => sq_nonneg ‖g.C (m-index ν, l.val, ν) (m,p.val,0)‖)) (Finset.mem_univ j))

/-- The exact charge behind a positive transition, before any use of
mass scales or allowed regimes. -/
theorem stationaryTransition_charge {m : ℕ} {ν : IdleLaw.Word} (h : 0 < transition g m ν) :
    index ν ≤ m ∧ ∀ i ∈ ν.support, 0 < i.2 := by
  obtain ⟨j, k, hC⟩ := stationaryTransition_pos_iff.mp h
  have hv := g.charge m _ (vacuum_ok m j) _ hC
  exact ⟨by have hprice : m-index ν + index ν = m := hv.1; omega, hv.2.2⟩

private theorem index_ge_of_mem {ν : IdleLaw.Word} {i : Bin} (hi : i ∈ ν.support) :
    i.2 ≤ index ν := calc
  i.2 ≤ i.2 * ν i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  _ ≤ index ν := Finset.single_le_sum (f := fun i => i.2 * ν i) (fun _ _ => Nat.zero_le _) hi

/-- The positive transition descends strictly when a nonempty word is emitted. -/
theorem stationaryTransition_strict {m : ℕ} {ν : IdleLaw.Word}
    (h : 0 < transition g m ν) (hne : ν ≠ 0) : m-index ν < m := by
  have hv := stationaryTransition_charge h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos := (hv.2 i hi).trans_le (index_ge_of_mem hi)
  omega

/-- Every exact nonzero vacuum coefficient contributes to the positive
transition for its word and destination. -/
theorem stationaryTransition_of_coefficient {m n : ℕ} (j : Fin (dimension d m))
    (k : Fin (dimension d n)) {ν : IdleLaw.Word}
    (hc : g.C (n,k.val,ν) (m,j.val,0) ≠ 0) :
    0 < transition g m ν ∧ n = m-index ν := by
  have h : n + index ν = m := (g.charge m _ (vacuum_ok m j) _ hc).1
  have hn : n = m-index ν := by omega
  subst n
  exact ⟨stationaryTransition_pos_iff.mpr ⟨j, k, hc⟩, rfl⟩

private theorem emitted_debit {m r : ℕ} {b : Address}
    (h : IdleLaw.amplitude g.slots F m r b ≠ 0) :
    10 * index b.2.2 ≤ m ∧ part b.2.2 (g.slots.I m) := by
  unfold IdleLaw.amplitude at h
  split at h
  next he =>
    let y := Classical.choose he
    have hy : reaches g.slots m y.1 y.2 := (Classical.choose_spec he).1
    change (if b.2.1 = g.slots.label (g.slots.I m) b.1 (y.1-b.2.2) y.2 ∧ acceptable d m b then
      emitted s F m y.1 b.2.2 else 0) ≠ 0 at h
    split at h
    next =>
      have hsub : b.2.2 ≤ y.1 := by
        by_contra hn
        exact h (ite_eq_right hn)
      have hidx := index_split hsub
      have hdebit := hy.2
      refine ⟨by omega, ?_⟩
      intro i hi
      apply hy.1.1
      exact Finsupp.mem_support_iff.mpr (fun hz =>
        Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (hz ▸ hsub i)))
    next => exact False.elim (h rfl)
  next => exact False.elim (h rfl)

/-- The ordinary bound and list membership apply to the emitted word
of each positive transition of the exact mixed gate. -/
theorem stationaryTransition_ordinary {m : ℕ} {ν : IdleLaw.Word}
    (hm : main d m ∨ lowRange d m) (h : 0 < transition g m ν) :
    10 * index ν ≤ m ∧ part ν (g.slots.I m) := by
  by_cases hz : ν = 0
  · simp [hz, index, IdleLaw.part]
  obtain ⟨j, k, hc⟩ := stationaryTransition_pos_iff.mp h
  have hsum := g.positive m hm j (m - index ν,k.val,ν) hz
  rw [hsum] at hc
  obtain ⟨r, hr⟩ : ∃ r : Fin (dimension d m),
      IdleLaw.amplitude g.slots F m r.val (m - index ν,k.val,ν) ≠ 0 := by
    by_contra! hn
    simp [hn] at hc
  exact emitted_debit hr

/-- A nonempty positive transition from the terminal band is one of
the fitted terminal words, and its destination is the ground. -/
theorem stationaryTransition_terminal {m : ℕ} {ν : IdleLaw.Word}
    (hm : boundary d m) (h : 0 < transition g m ν) (hne : ν ≠ 0) : terminal d m ν := by
  obtain ⟨j, k, hc⟩ := stationaryTransition_pos_iff.mp h
  obtain ⟨words, hw⟩ := g.last m hm
  rcases (hw j).2.2 _ hc with he | he
  · exact (hne (congrArg (fun a : Address => a.2.2) he)).elim
  · rw [show ν = words j from congrArg (fun a : Address => a.2.2) he]
    exact (hw j).1

/-- All levels with prescribed physical contacts, including the ground. -/
def stationaryUsed (d : Mesh s) : Set ℕ :=
  {m | m = 0 ∨ main d m ∨ lowRange d m ∨ boundary d m}

private theorem mass_mono (hs : 0 ≤ spacing s) {m n : ℕ} (hmn : m ≤ n) :
    IdleLaw.mass s m ≤ IdleLaw.mass s n :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hs

private theorem ordinary_destination_mass (hs : 0 < spacing s) {m n a : ℕ}
    (hn : n = m-a) (ha : 10*a ≤ m) :
    (9/10 : ℝ) * IdleLaw.mass s m ≤ IdleLaw.mass s n := by
  have ham : a ≤ m := by omega
  have hcast : (10 : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha
  unfold IdleLaw.mass
  rw [hn, Nat.cast_sub ham, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hs.le

private theorem main_or_low {m : ℕ}
    (hl : d.C * Real.sqrt (length₂ s) < IdleLaw.mass s m) (hu : IdleLaw.mass s m ≤ 2 * s.2.1) :
    main d m ∨ lowRange d m := by
  by_cases hm : d.x₀ * s.2.1 ≤ IdleLaw.mass s m
  · exact Or.inl ⟨hm, hu⟩
  · exact Or.inr ⟨hl, lt_of_not_ge hm⟩

private theorem ordinary_mass_bounds (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) {m : ℕ}
    (hm : main d m ∨ lowRange d m) :
    d.C * Real.sqrt (length₂ s) < IdleLaw.mass s m ∧ IdleLaw.mass s m ≤ 2 * s.2.1 := by
  rcases hm with hm | hm
  · exact ⟨hsep.trans_le hm.1, hm.2⟩
  · exact ⟨hm.1, hm.2.le.trans (mul_le_mul_of_nonneg_right
      (d.allowed.2.2.2.1.2.le.trans (by norm_num)) hR)⟩

/-- A positive transition whose source is prescribed never enters the
fallback region. The ordinary debit lands above the bottom of the
terminal band, and a nonempty terminal transition reaches zero. -/
theorem stationaryUsed_step (hs : 0 < spacing s) (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) {m : ℕ}
    (hm : m ∈ stationaryUsed d) {ν : IdleLaw.Word} (h : 0 < transition g m ν) :
    m-index ν ∈ stationaryUsed d := by
  have hord (ho : main d m ∨ lowRange d m) : m-index ν ∈ stationaryUsed d := by
    have ⟨hl, hu⟩ := ordinary_mass_bounds hR hsep ho
    have hstay := ordinary_destination_mass hs rfl (stationaryTransition_ordinary ho h).1
    have hl' := (mul_lt_mul_of_pos_left hl (by norm_num : (0 : ℝ) < 9/10)).le.trans hstay
    by_cases hb : IdleLaw.mass s (m-index ν) ≤ d.C * Real.sqrt (length₂ s)
    · refine Or.inr (Or.inr (Or.inr ⟨?_, hb⟩))
      convert hl' using 1
      ring
    · rcases main_or_low (lt_of_not_ge hb)
        ((mass_mono hs.le (Nat.sub_le m (index ν))).trans hu) with hmain | hlow
      · exact Or.inr (Or.inl hmain)
      · exact Or.inr (Or.inr (Or.inl hlow))
  rcases hm with hm | hm | hm | hm
  · exact Or.inl (by omega)
  · exact hord (Or.inl hm)
  · exact hord (Or.inr hm)
  · by_cases hzero : ν = 0
    · exact Or.inr (Or.inr (Or.inr (by simpa [hzero, index] using hm)))
    · have hidx := (stationaryTransition_terminal hm h hzero).1
      exact Or.inl (by omega)

/-- Descent and fallback exclusion along the actual reflexive transitive
closure of positive word transitions. -/
theorem stationaryReached_used (hs : 0 < spacing s) (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1) {initial m : ℕ}
    (hi : initial ∈ stationaryUsed d) (hm : PartnerCode.Reached g initial m) :
    m ≤ initial ∧ m ∈ stationaryUsed d := by
  induction hm with
  | refl => exact ⟨le_rfl, hi⟩
  | tail _ he ih =>
      obtain ⟨ν, hν, rfl⟩ := he
      exact ⟨(Nat.sub_le _ _).trans ih.1, stationaryUsed_step hs hR hsep ih.2 hν⟩

/-- When the threshold is above the terminal band, every positive
transition across it starts in the exact partner crossing interval. -/
theorem stationaryUsed_crossing (hs : 0 < spacing s)
    (hthreshold : d.C * Real.sqrt (length₂ s) ≤ threshold s) {m n : ℕ}
    (hm : m ∈ stationaryUsed d) {ν : IdleLaw.Word} (h : 0 < transition g m ν)
    (hn : n = m - index ν) (hcross : PartnerWalk.crossing s m n) : PartnerPorts.crosses s m := by
  have hordinary : main d m ∨ lowRange d m := by
    rcases hm with h0 | hmain | hlow | hb
    · have hnonneg : 0 ≤ threshold s := (mul_nonneg
        (zero_le_one.trans d.allowed.2.2.2.2.2.2.1.le) (Real.sqrt_nonneg _)).trans hthreshold
      have he := hcross.1
      simp [h0, IdleLaw.mass, not_lt_of_ge hnonneg] at he
    · exact Or.inl hmain
    · exact Or.inr hlow
    · exact ((hb.2.trans hthreshold).not_gt hcross.1).elim
  have hdebit := ordinary_destination_mass hs hn (stationaryTransition_ordinary hordinary h).1
  exact ⟨hcross.1, by linarith only [hdebit, hcross.2]⟩

/-- The coefficient formulation required by `PartnerWalk.Data.usedCrossings`. -/
theorem stationaryUsed_crossing_edge (hs : 0 < spacing s)
    (hthreshold : d.C * Real.sqrt (length₂ s) ≤ threshold s) {m : ℕ}
    (hm : m ∈ stationaryUsed d) (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (hx : PartnerWalk.crossing s m e.level) (hc : g.C e.address (m,j.val,0) ≠ 0) :
    PartnerPorts.crosses s m := by
  obtain ⟨h, hn⟩ := stationaryTransition_of_coefficient j e.row hc
  exact stationaryUsed_crossing hs hthreshold hm h hn hx

/-- Each actual port is the open half-spacing band about its price. -/
theorem stationaryPortBand_eq (hR : 0 < s.2.1) (hL : 0 < length₂ s) (j : ℕ) :
    PartnerPorts.portBand d j = Set.Ioo (IdleLaw.mass s j - spacing s/2)
      (IdleLaw.mass s j + spacing s/2) := by
  have he : 0 < 1 + d.ε := by linarith [d.allowed.2.2.2.2.2.1.1]
  have hspace : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hγ : 0 < spacing s / (1+d.ε) := div_pos hspace he
  have hwidth : 2 * Real.pi / period d = spacing s / (1 + d.ε) := by
    unfold period spacing
    field_simp
  have hscale : ((1+d.ε)/2) * (spacing s/(1+d.ε)) = spacing s/2 := by
    field_simp
  ext u
  unfold PartnerPorts.portBand
  change (-(1+d.ε)/2 < (u-IdleLaw.mass s j)/(2*Real.pi/period d) ∧
    (u-IdleLaw.mass s j)/(2*Real.pi/period d) < (1+d.ε)/2) ↔ _
  rw [hwidth, lt_div_iff₀ hγ, div_lt_iff₀ hγ,
    neg_div, neg_mul, hscale, Set.mem_Ioo]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem lowBand_mass_le (hR : 0 < s.2.1) (hL : 0 < length₂ s) {m : ℕ} {i : Bin}
    (hm : lowRange d m) (hi : listed d m i) :
    IdleLaw.mass s i.2 ≤ (1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s/2 := by
  let E := IdleLaw.mass s m
  let B := d.C * Real.sqrt (length₂ s)
  have hB : 0 < B := mul_pos (zero_lt_one.trans d.allowed.2.2.2.2.2.2.1) (Real.sqrt_pos.mpr hL)
  have hE : 0 < E := hB.trans hm.1
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hnmain : ¬main d m := fun h => hm.2.not_ge h.1
  have hil := hi.2
  rw [ite_eq_right hnmain] at hil
  obtain ⟨_, _, n, hy, hn⟩ := hil
  let y := (n : ℝ) * 2 * Real.pi / length₂ s
  change Driven.nearest (y/(E * spacing s)) = i.2 at hn
  have hy₀ : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 0.1).trans hy.1
  have hr := QG.Scalar.Records.nearest (y/(E * spacing s)) (div_nonneg hy₀ (mul_pos hE hs).le)
  rw [hn, abs_le] at hr
  have h := mul_le_mul_of_nonneg_right hr.2 hs.le
  have hcancel : (y/(E * spacing s)) * spacing s = y/E := by field_simp
  rw [sub_mul, hcancel] at h
  calc
    IdleLaw.mass s i.2 ≤ y/E + spacing s/2 := by unfold IdleLaw.mass; linarith only [h]
    _ ≤ (1/5)/B + spacing s/2 := add_le_add
      ((div_le_div_of_nonneg_right (hy.2.trans_eq (by norm_num)) hE.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hB hm.1.le)) le_rfl

/-- Finite design bounds sufficient to put every emitted ordinary port
strictly below the partner-code cutoff. The three bounds cover main,
low, and terminal words respectively. -/
structure StationaryPortMargins (d : Mesh s) : Prop where
  main : d.high / s.2.1 + spacing s/2 ≤ PartnerCode.cutoff s
  low : (1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s ≤ PartnerCode.cutoff s
  terminal : d.C * Real.sqrt (length₂ s) + spacing s/2 ≤ PartnerCode.cutoff s

/-- Actual occupied ports for all positive words from the prescribed
levels. This includes every fitted terminal word. -/
theorem stationaryUsed_port_below_cutoff (hR : 0 < s.2.1) (hL : 0 < length₂ s)
    (hmargin : StationaryPortMargins d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {ν : IdleLaw.Word} (h : 0 < transition g m ν) {i : Bin} (hi : i ∈ ν.support) :
    0 < i.2 ∧ PartnerPorts.portBand d i.2 ⊆ Set.Iio (PartnerCode.cutoff s) := by
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hc := stationaryTransition_charge h
  have hi₀ := hc.2 i hi
  have hidx := index_ge_of_mem hi
  refine ⟨hi₀, ?_⟩
  rw [stationaryPortBand_eq hR hL]
  intro u hu
  apply hu.2.trans_le
  rcases hm with h0 | hmain | hlow | hb
  · omega
  · have hil := (g.slots.bands m i).mp ((stationaryTransition_ordinary (Or.inl hmain) h).2 hi)
    have hband := hil.2
    rw [ite_eq_left hmain] at hband
    have hmass : IdleLaw.mass s i.2 ≤ d.high/s.2.1 :=
      (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hband.2.2)
    exact (add_le_add hmass le_rfl).trans hmargin.main
  · have hil := (g.slots.bands m i).mp ((stationaryTransition_ordinary (Or.inr hlow) h).2 hi)
    have hmass := lowBand_mass_le hR hL hlow hil
    exact (show IdleLaw.mass s i.2 + spacing s/2 ≤
      (1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s by linarith only [hmass]).trans hmargin.low
  · exact (add_le_add ((mass_mono hs.le (hidx.trans hc.1)).trans hb.2) le_rfl).trans
      hmargin.terminal

section Partner

variable {c : Constants} {x : Realized c} {H : Harmonics} {μ : MeasureTheory.Measure Mat3}
    {frame : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d frame)

/-- The finite separation margin on the lower physical partner edge
puts all its actual ports above the code cutoff. -/
theorem stationaryPartnerBands_above_cutoff (hpartner : PartnerCode.cutoff s < PartnerPorts.bandScale s/P.C) :
    ∀ j ∈ P.lines, PartnerPorts.portBand d j ⊆ Set.Ioi (PartnerCode.cutoff s) := by
  intro j hj u hu
  exact hpartner.trans_le (P.bands j hj hu).1

/-- Ordinary occupied lines are positive and excluded from the actual
partner list, with the full physical port below the cutoff. -/
theorem stationaryUsed_ordinary_ports (hR : 0 < s.2.1) (hL : 0 < length₂ s)
    (hmargin : StationaryPortMargins d)
    (hpartner : PartnerCode.cutoff s < PartnerPorts.bandScale s/P.C) {m : ℕ}
    (hm : m ∈ stationaryUsed d) {ν : IdleLaw.Word} (h : 0 < transition g m ν)
    {i : Bin} (hi : i ∈ ν.support) : 0 < i.2 ∧ i.2 ∉ P.lines ∧
      PartnerPorts.portBand d i.2 ⊆ Set.Iio (PartnerCode.cutoff s) := by
  obtain ⟨hi₀, hbelow⟩ := stationaryUsed_port_below_cutoff hR hL hmargin hm h hi
  refine ⟨hi₀, ?_, hbelow⟩
  intro hline
  have hcenter : IdleLaw.mass s i.2 ∈ PartnerPorts.portBand d i.2 := by
    rw [stationaryPortBand_eq hR hL]
    have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
    exact ⟨by linarith only [hs], by linarith only [hs]⟩
  have hlo : PartnerCode.cutoff s < IdleLaw.mass s i.2 :=
    stationaryPartnerBands_above_cutoff P hpartner i.2 hline hcenter
  have hhi : IdleLaw.mass s i.2 < PartnerCode.cutoff s := hbelow hcenter
  exact hlo.not_gt hhi

end Partner

end QG.Scalar.Microscopic
