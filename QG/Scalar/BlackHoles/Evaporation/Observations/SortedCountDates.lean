import QG.Scalar.BlackHoles.Evaporation.Observations.PartnerCountRead
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import QG.Scalar.BlackHoles.Evaporation.Observations.RecordPrice
import QG.Canonical.BlackHoles.ClockRun

/-! Terminal date identification on the physical count projector spans. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.BH.IdleLaw
open QG.Scalar.Microscopic QG.Boson
open private cis_nat_pow from QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead

namespace QG.Scalar.Evaporation.SortedCountDates

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {T : Table B} (s : Live B)

abbrev OpeningRecord := QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)

/-- The stationary band margin and the prescribed initial contact at a setting. -/
structure StationaryMargins : Prop where
  gap : (T.atKey s).d.C * Real.sqrt (length₂ s.val) < (T.atKey s).d.x₀ * s.val.2.1
  initial : (T.atKey s).initial ∈ stationaryUsed (T.atKey s).d

private theorem level_le (u : OpeningRecord (T := T) s) (k : ℕ) : u.m (k + 1) ≤ u.m k := by
  have h := u.down k
  omega

/-- The whole completed record remains in the prescribed stationary bands. -/
theorem record_used (H : StationaryMargins (T := T) s) (u : OpeningRecord (T := T) s) :
    ∀ k, u.m k ∈ stationaryUsed (T.atKey s).d := by
  have hR : 0 ≤ s.val.2.1 :=
    (mul_nonneg (by norm_num) (by unfold r; positivity)).trans s.property.2.1.1
  intro k
  induction k with
  | zero => simpa only [u.initial] using H.initial
  | succ k ih =>
    by_cases h : 0 < u.m k
    · have he : u.m (k + 1) = u.m k - index (u.emitted k) := by
        have hd := u.down k
        omega
      rw [he]
      exact stationaryUsed_step (opening_slot_spacing_pos s (T.atKey s)) hR H.gap ih (u.allowed k h)
    · exact Or.inl (Nat.eq_zero_of_le_zero ((level_le s u k).trans (Nat.le_of_not_gt h)))

/-- A complete record has a unique positive-to-zero transition, sourced
in the terminal band and carrying a fitted terminal word. -/
theorem record_terminal (H : StationaryMargins (T := T) s) (u : OpeningRecord (T := T) s) :
    ∃! a, a < (T.atKey s).noSlots ∧ 0 < u.m a ∧ u.m (a + 1) = 0 ∧
      boundary (T.atKey s).d (u.m a) ∧ terminal (T.atKey s).d (u.m a) (u.emitted a) := by
  have hstart : u.m 0 ≠ 0 := by
    intro h
    have hh := (T.atKey s).crossing.initialHigh
    rw [← u.initial, h, IdleLaw.mass, Nat.cast_zero, zero_mul] at hh
    exact (not_lt_of_ge (by unfold threshold r; positivity)) hh
  let found : ∃ k, u.m k = 0 := ⟨(T.atKey s).noSlots, u.finish⟩
  have hfind0 : Nat.find found ≠ 0 := by
    intro h
    have he := Nat.find_spec found
    rw [h] at he
    exact hstart he
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hfind0
  have ha' : a < (T.atKey s).noSlots := by
    have h := Nat.find_min' found u.finish
    omega
  have hpos : 0 < u.m a := by
    apply Nat.pos_of_ne_zero
    exact Nat.find_min found (by omega)
  have hzero : u.m (a + 1) = 0 := by
    change u.m a.succ = 0
    rw [← ha]
    exact Nat.find_spec found
  have hidx : index (u.emitted a) = u.m a := by
    simpa only [hzero, zero_add] using u.down a
  have hne : u.emitted a ≠ 0 := by
    intro h
    rw [h, IdleLaw.index, Finsupp.sum_zero_index] at hidx
    exact hpos.ne' hidx.symm
  have htransition := u.allowed a hpos
  have hb : boundary (T.atKey s).d (u.m a) := by
    rcases record_used s H u a with hz | hm | hl | hb
    · exact (hpos.ne' hz).elim
    · have ho := (stationaryTransition_ordinary (Or.inl hm) htransition).1
      omega
    · have ho := (stationaryTransition_ordinary (Or.inr hl) htransition).1
      omega
    · exact hb
  refine ⟨a, ⟨ha', hpos, hzero, hb, stationaryTransition_terminal hb htransition hne⟩, ?_⟩
  intro k hk
  exact record_terminalSlot_unique u ⟨hk.2.1, hk.2.2.1⟩ ⟨hpos, hzero⟩

/-- The date selected by the ordinary descent of a completed record. -/
def terminalSlot (H : StationaryMargins (T := T) s) (u : OpeningRecord (T := T) s) : ℕ :=
  (record_terminal s H u).exists.choose

theorem terminalSlot_spec (H : StationaryMargins (T := T) s) (u : OpeningRecord (T := T) s) :
    let a := terminalSlot s H u
    a < (T.atKey s).noSlots ∧ 0 < u.m a ∧ u.m (a + 1) = 0 ∧
      boundary (T.atKey s).d (u.m a) ∧ terminal (T.atKey s).d (u.m a) (u.emitted a) :=
  (record_terminal s H u).exists.choose_spec

/-- The physical terminal date fixes a count projector exactly when it
recognizes all the angular rows generating its physical count span. -/
theorem date_projection_iff (E : Exit (T.atKey s)) {u : ℕ → IdleLaw.Word} {b a : ℕ}
    {Q : Op x.H}
    (hQ : (T.atKey s).history.CountProjection (T.atKey s).noSlots u b Q)
    (ha : (a : ℝ) ≤ (r s.val.1)^3) :
    E.Z (some a) * Q = Q ↔ ∀ j,
      ExitBands.Sector E.bands a ((T.atKey s).history.vector (T.atKey s).noSlots u b j) := by
  let M := T.atKey s
  constructor
  · intro h j
    have hf := M.history.countIncludes hQ j
    apply (E.decode a ha _).mp
    have he : E.Z (some a) (Q (M.history.vector M.noSlots u b j)) =
        Q (M.history.vector M.noSlots u b j) :=
      DFunLike.congr_fun h _
    rwa [hf] at he
  · intro h
    have hincl : M.history.countSpan M.noSlots u b ≤ LinearMap.ker ((E.Z (some a)).toLinearMap - 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      change E.Z (some a) (M.history.vector M.noSlots u b j) - M.history.vector M.noSlots u b j = 0
      rw [(E.decode a ha _).mpr (h j), sub_self]
    ext v
    have hmem : Q v ∈ M.history.countSpan M.noSlots u b :=
      (hQ.2 (Q v)).mp (DFunLike.congr_fun hQ.1.2 v)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hincl hmem))

private theorem word_index_pos {ν : IdleLaw.Word} {i : Bin}
    (hi : i ∈ ν.support) (hpos : 0 < i.2) : 0 < index ν := by
  have hi' : 0 < ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  exact (Nat.mul_pos hpos hi').trans_le (Finset.single_le_sum
    (f := fun j => j.2 * ν j) (fun _ _ => Nat.zero_le _) hi)

private theorem other_word_ordinary (H : StationaryMargins (T := T) s)
    (u : OpeningRecord (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {k : ℕ} (hk : k < (T.atKey s).noSlots) (hne : k ≠ terminalSlot s H u)
    {i : Bin} (hi : i ∈ (u.emitted k).support) :
    main (T.atKey s).d (u.m k) ∨ lowRange (T.atKey s).d (u.m k) := by
  have hi' := word_index_pos hi (hu k hk i hi).1
  have hd := u.down k
  rcases record_used s H u k with hz | hm | hl | hb
  · omega
  · exact Or.inl hm
  · exact Or.inr hl
  · have hpos : 0 < u.m k := by omega
    have hν : u.emitted k ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨i, hi⟩
    have het := stationaryTransition_terminal hb (u.allowed k hpos) hν
    have hzero : u.m (k + 1) = 0 := by have ht := het.1; omega
    have ht := terminalSlot_spec s H u
    exact (hne (record_terminalSlot_unique u ⟨hpos, hzero⟩ ⟨ht.2.1, ht.2.2.1⟩)).elim

private theorem terminal_size {s₀ : IdleLaw.Setting} {d : Mesh s₀}
    {m : ℕ} {ν : IdleLaw.Word} (ht : terminal d m ν) :
    ν.sum (fun _ n => n) = terminalSize d := by
  obtain ⟨_, a, b, _, hν⟩ := ht
  let weight : Bin → ℕ → ℕ := fun _ n => n
  have h0 (j : Bin) : weight j 0 = 0 := rfl
  have hadd (j : Bin) (m n : ℕ) : weight j (m + n) = weight j m + weight j n := rfl
  change ν.sum weight = _
  rw [hν, ← Finsupp.sum_finsetSum_index h0 hadd]
  simp only [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 _),
    weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhalf : terminalSize d / 2 = ⌈d.A * d.C ^ 2 * Real.log s₀.2.1 / 2⌉₊ := by
    simp [terminalSize]
  rw [hhalf, terminalSize, Nat.mul_comm]
  rfl

private theorem terminal_mode {s₀ : IdleLaw.Setting} {d : Mesh s₀}
    {m : ℕ} {ν : IdleLaw.Word} (ht : terminal d m ν) {i : Bin} (hi : i ∈ ν.support) :
    i.1 = monopole := by
  obtain ⟨_, a, b, _, hν⟩ := ht
  by_contra hn
  apply Finsupp.mem_support_iff.mp hi
  rw [hν, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have ha : (monopole, a k) ≠ i := fun h => hn (congrArg Prod.fst h).symm
  have hb : (monopole, b k) ≠ i := fun h => hn (congrArg Prod.fst h).symm
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ha.symm,
    Finsupp.single_eq_of_ne hb.symm, add_zero]

private theorem terminal_word_lines (E : Exit (T.atKey s))
    (H : StationaryMargins (T := T) s) (u : OpeningRecord (T := T) s)
    {i : Bin} (hi : i ∈ (u.emitted (terminalSlot s H u)).support) :
    i.1 = monopole ∧ i.2 ∈ E.bands.lines := by
  let a := terminalSlot s H u
  let M := T.atKey s
  have ht := terminalSlot_spec s H u
  have hm := terminal_mode ht.2.2.2.2 hi
  refine ⟨hm, (E.bands.exactLines i.2).mpr ?_⟩
  obtain ⟨j, k, hc⟩ := stationaryTransition_pos_iff.mp (u.allowed a ht.2.1)
  have htidx : index (u.emitted a) = u.m a := ht.2.2.2.2.1
  have hzero : u.m a - index (u.emitted a) = 0 := Nat.sub_eq_zero_of_le htidx.ge
  have hdim : dimension M.d (u.m a - index (u.emitted a)) = 1 := by
    rw [hzero, visit_dimension_zero]
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (lt_of_lt_of_eq k.isLt hdim))
  have he : (u.m a - index (u.emitted a), k.val, u.emitted a) = (0, 0, u.emitted a) :=
    Prod.ext hzero (Prod.ext hk rfl)
  rw [he] at hc
  have hp : (monopole, i.2) = i := Prod.ext hm.symm rfl
  exact ⟨u.m a, ht.2.2.2.1, j, u.emitted a, sq_pos_of_pos (norm_pos_iff.mpr hc), hp.symm ▸ hi⟩

private theorem exit_line_pos (E : Exit (T.atKey s)) {l : ℕ} (hl : l ∈ E.bands.lines) :
    0 < l := by
  let M := T.atKey s
  obtain ⟨m, _, j, ν, hp, hν⟩ := (E.bands.exactLines l).mp hl
  let k : Fin (dimension M.d 0) := ⟨0, by rw [visit_dimension_zero]; decide⟩
  have hc : M.gates.C (0, k.val, ν) (m, j.val, 0) ≠ 0 := by
    intro hz
    change M.gates.C (0, 0, ν) (m, j.val, 0) = 0 at hz
    simp [M, hz] at hp
  have ht := (stationaryTransition_of_coefficient j k hc).1
  exact (stationaryTransition_charge ht).2 (monopole, l) hν

section Phases

variable {s₀ : IdleLaw.Setting} {d : Mesh s₀}

private theorem visit_wave_zero (H : Harmonics) (i : Bin) (slot : ℤ) {k : Space3}
    (hk : frequency c k ∉ PartnerPorts.portBand d i.2) :
    wave c H d i slot k = 0 := by
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hnorm : ‖c.length • k‖ = frequency c k := by
    rw [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hport : d.port ((frequency c k - mass s₀ i.2) / (2 * Real.pi / period d)) = 0 := by
    by_contra hp
    exact hk (d.profile.2.2.1 (subset_tsupport _ (Function.mem_support.mpr hp)))
  funext j
  simp [wave, dilate, mode, hnorm, port, hport]

private theorem visit_coeff_eq (H : Harmonics) (i : Bin) (slot : ℤ) {f g : Amp}
    (he : ∀ k, frequency c k ∈ PartnerPorts.portBand d i.2 → f k = g k) :
    pairAmp (wave c H d i slot) f = pairAmp (wave c H d i slot) g := by
  apply integral_congr_ae
  filter_upwards [] with k
  by_cases hk : frequency c k ∈ PartnerPorts.portBand d i.2
  · rw [he k hk]
  · rw [visit_wave_zero H i slot hk]
    simp

private theorem bandPart_valid (lines : Finset ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (ExitBands.bandPart c d lines f) := by
  have hb (l : ℕ) : MeasurableSet (PartnerPorts.portBand d l) := by
    apply measurableSet_Ioo.preimage
    fun_prop
  have hband : MeasurableSet (ExitBands.bands d lines) := by
    unfold ExitBands.bands
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => hb l
  have hfreq : Measurable (frequency c) := by unfold frequency; fun_prop
  refine ⟨fun i => ?_, ?_⟩
  · convert (hf.1 i).indicator (hband.preimage hfreq).nullMeasurableSet using 1
    funext k
    by_cases hk : frequency c k ∈ ExitBands.bands d lines <;> simp [ExitBands.bandPart, hk]
  · filter_upwards [hf.2] with k hk
    by_cases he : frequency c k ∈ ExitBands.bands d lines
    · simpa [ExitBands.bandPart, he] using hk
    · simp [ExitBands.bandPart, he, Screen]

private theorem visit_coeff_spectator (H : Harmonics) (lines : Finset ℕ) (i : Bin) (slot : ℤ)
    (hrange : Disjoint (closure (ExitBands.bands d lines)) (closure (PartnerPorts.portBand d i.2)))
    (a : ℕ) (t : ℝ) (f : Amp) :
    pairAmp (wave c H d i slot) (ExitBands.phase (ExitBands.bandPart c d lines) t f) =
        pairAmp (wave c H d i slot) f ∧
      pairAmp (wave c H d i slot) (ExitBands.phase (ExitBands.slotPart c H d lines a) t f) =
        pairAmp (wave c H d i slot) f := by
  have ht (k : Space3) (hk : frequency c k ∈ PartnerPorts.portBand d i.2) :
      frequency c k ∉ ExitBands.bands d lines := fun he =>
    Set.disjoint_left.mp hrange (subset_closure he) (subset_closure hk)
  exact ⟨visit_coeff_eq H i slot (fun k hk => (ExitBands.phase_spectator (H := H) lines a t f (ht k hk)).1),
    visit_coeff_eq H i slot (fun k hk => (ExitBands.phase_spectator (H := H) lines a t f (ht k hk)).2)⟩

private theorem visit_coeff_terminal_band (H : Harmonics) (lines : Finset ℕ) (i : Bin) (slot : ℤ)
    (hi : i.2 ∈ lines) (t : ℝ) (f : Amp) :
    pairAmp (wave c H d i slot) (ExitBands.phase (ExitBands.bandPart c d lines) t f) =
      cis t * pairAmp (wave c H d i slot) f := by
  rw [← pair_smul_right]
  apply visit_coeff_eq
  intro k hk
  have he : frequency c k ∈ ExitBands.bands d lines :=
    Set.mem_iUnion.mpr ⟨i.2, Set.mem_iUnion.mpr ⟨hi, hk⟩⟩
  ext j
  simp [ExitBands.phase, ExitBands.bandPart, he]
  ring

private theorem slotPart_integrals (H : Harmonics) (lines : Finset ℕ) (a : ℕ) (f : Amp)
    (hvalid : ∀ l ∈ lines, Amplitude (ExitBands.monopoleAt c H d a l)) :
    Amplitude (ExitBands.slotPart c H d lines a f) ∧
      ∀ g, Amplitude g → pairAmp g (ExitBands.slotPart c H d lines a f) =
        ∑ l ∈ lines, pairAmp (ExitBands.monopoleAt c H d a l) f *
          pairAmp g (ExitBands.monopoleAt c H d a l) := by
  unfold ExitBands.slotPart
  induction lines using Finset.induction_on with
  | empty => simp [zero_amplitude, pairAmp]
  | insert l lines hl ih =>
    have ha := amplitude_smul (pairAmp (ExitBands.monopoleAt c H d a l) f)
      (hvalid l (Finset.mem_insert_self l lines))
    obtain ⟨hrest, hpair⟩ := ih fun j hj => hvalid j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hl]
    exact ⟨amplitude_add ha hrest, fun g hg => by rw [pair_add_right ha hrest hg, pair_smul_right, hpair g hg]⟩

private theorem visit_coeff_terminal_slot (H : Harmonics) (lines : Finset ℕ) (a : ℕ) (t : ℝ)
    (hspace : 0 < spacing s₀) (hpos : ∀ l ∈ lines, 0 < l)
    (hvalid : ∀ l ∈ lines, Amplitude (ExitBands.monopoleAt c H d a l)) {f : Amp} (hf : Amplitude f)
    (i : Bin) (hi : 0 < i.2) (hmono : i.1 = monopole) (hline : i.2 ∈ lines) :
    pairAmp (wave c H d i (-(a : ℤ))) (ExitBands.phase (ExitBands.slotPart c H d lines a) t f) =
      cis t * pairAmp (wave c H d i (-(a : ℤ))) f := by
  obtain ⟨ha, hp⟩ := slotPart_integrals H lines a f hvalid
  let g := wave c H d i (-(a : ℤ))
  have hg : Amplitude g := visitWave_valid d hspace c H i hi _
  change pairAmp g _ = cis t * pairAmp g f
  rw [ExitBands.phase, pair_add_right hf (amplitude_smul _ ha) hg, pair_smul_right, hp g hg]
  have hparts (l : ℕ) (hl : l ∈ lines) :
      pairAmp g (ExitBands.monopoleAt c H d a l) = if i.2 = l then 1 else 0 := by
    have he : i = (monopole, l) ↔ i.2 = l :=
      ⟨congrArg Prod.snd, fun hj => Prod.ext hmono hj⟩
    simp only [g, ExitBands.monopoleAt,
      visitWave_orthonormal d hspace c H i (monopole, l) hi (hpos l hl), he, and_true]
  have he : (∑ l ∈ lines, pairAmp (ExitBands.monopoleAt c H d a l) f *
      pairAmp g (ExitBands.monopoleAt c H d a l)) = pairAmp g f := by
    rw [Finset.sum_eq_single_of_mem i.2 hline]
    · have hib : (monopole, i.2) = i := Prod.ext hmono.symm rfl
      rw [hparts i.2 hline, ite_eq_left rfl, mul_one]
      simp only [ExitBands.monopoleAt, hib, g]
    · intro l hl hne
      simp [hparts l hl, Ne.symm hne]
  rw [he]
  ring

private theorem wordOverlap_scaled (H : Harmonics) (slot : ℤ)
    (ν : IdleLaw.Word) (z : ℂ) {f f' : Amp}
    (hcoeff : ∀ i ∈ ν.support,
      pairAmp (wave c H d i slot) f' = z * pairAmp (wave c H d i slot) f) :
    PartnerPorts.wordOverlap c H d slot ν f' =
      z ^ (ν.sum fun _ n => n) * PartnerPorts.wordOverlap c H d slot ν f := by
  simp only [PartnerPorts.wordOverlap, Finsupp.prod, Finsupp.sum]
  calc
    _ = ∏ i ∈ ν.support, z ^ (ν i) *
      (pairAmp (wave c H d i slot) f ^ (ν i) / (Real.sqrt (ν i).factorial : ℂ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hcoeff i hi, mul_pow, mul_div_assoc]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem packet_overlap_eq {μ : Measure Mat3} {D : PartnerFrame.Data s₀ μ}
    (P : PartnerPorts.Data x B.H F d D) (slot : ℤ) (j : D.Index) {f f' : Amp}
    (hf : Amplitude f) (hf' : Amplitude f')
    (hcoeff : ∀ i : Bin, i.2 ∈ P.lines →
      pairAmp (wave c B.H d i slot) f' = pairAmp (wave c B.H d i slot) f) :
    ⟪x.F.expVec f', P.packet slot j⟫_ℂ = ⟪x.F.expVec f, P.packet slot j⟫_ℂ := by
  rw [P.expansion slot j _ hf', P.expansion slot j _ hf]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro ν hν
  have hword (σ : Equiv.Perm (Fin 3)) :
      PartnerPorts.wordOverlap c B.H d slot (P.layout.encode j.2 ν σ) f' =
      PartnerPorts.wordOverlap c B.H d slot (P.layout.encode j.2 ν σ) f := by
    have hused : P.layout.encode j.2 ν σ ∈ P.usedWords :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨ν, hν, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩⟩
    simpa only [one_pow, one_mul] using wordOverlap_scaled B.H slot _ 1
      (fun i hi => by rw [hcoeff i (P.usedLines _ hused i hi), one_mul])
  unfold PartnerPorts.signedOverlap
  simp_rw [hword]

end Phases

private theorem history_row_phase (u : OpeningRecord (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {a b : ℕ} (ha : a < (T.atKey s).noSlots) (hb : b < (T.atKey s).noSlots)
    (j : (T.atKey s).partnerFrame.Index) (t : ℝ) {f f' : Amp}
    (hf : Amplitude f) (hf' : Amplitude f')
    (hsize : (u.emitted a).sum (fun _ n => n) = terminalSize (T.atKey s).d)
    (hordinary : ∀ k < (T.atKey s).noSlots, ∀ i ∈ (u.emitted k).support,
      pairAmp (wave c B.H (T.atKey s).d i (-(k : ℤ))) f' =
        (if k = a then cis t else 1) * pairAmp (wave c B.H (T.atKey s).d i (-(k : ℤ))) f)
    (hpartner : ∀ i : Bin, i.2 ∈ (T.atKey s).ports.lines →
      pairAmp (wave c B.H (T.atKey s).d i (-(b : ℤ))) f' =
        pairAmp (wave c B.H (T.atKey s).d i (-(b : ℤ))) f) :
    ⟪(T.atKey s).history.vector (T.atKey s).noSlots u.emitted b j, x.F.expVec f'⟫_ℂ =
      cis (t * terminalSize (T.atKey s).d) *
        ⟪(T.atKey s).history.vector (T.atKey s).noSlots u.emitted b j, x.F.expVec f⟫_ℂ := by
  let M := T.atKey s
  have hOrd : PartnerHistory.ordinaryOverlap c B.H M.d M.noSlots u.emitted f' =
      conj (cis t ^ terminalSize M.d) * PartnerHistory.ordinaryOverlap c B.H M.d M.noSlots u.emitted f := by
    unfold PartnerHistory.ordinaryOverlap
    calc
      _ = ∏ k ∈ Finset.range M.noSlots, (if k = a then conj (cis t ^ terminalSize M.d) else 1) *
          conj (PartnerPorts.wordOverlap c B.H M.d (-(k : ℤ)) (u.emitted k) f) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [wordOverlap_scaled B.H _ _ _ (hordinary k (Finset.mem_range.mp hk)), map_mul]
        by_cases h : k = a
        · subst k
          simp [hsize, M]
        · simp [h, M]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr ha)]
  have he : ⟪x.F.expVec f', M.history.vector M.noSlots u.emitted b j⟫_ℂ =
      conj (cis t ^ terminalSize M.d) * ⟪x.F.expVec f, M.history.vector M.noSlots u.emitted b j⟫_ℂ := by
    rw [M.history.product M.noSlots u.emitted hu b hb j _ hf',
      M.history.product M.noSlots u.emitted hu b hb j _ hf,
      M.history.ordinaryExpansion M.noSlots u.emitted hu _ hf',
      M.history.ordinaryExpansion M.noSlots u.emitted hu _ hf,
      hOrd, packet_overlap_eq M.ports _ j hf hf' hpartner, mul_assoc]
  simpa only [map_mul, starRingEnd_self_apply, inner_conj_symm, cis_nat_pow] using congrArg conj he

/-- Both exit phase tests hold on every physical history row of the
canonical count at its positive-to-zero transition. -/
theorem history_row_sector (E : Exit (T.atKey s)) (H : StationaryMargins (T := T) s)
    (u : OpeningRecord (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {b : ℕ} (hb : b < (T.atKey s).noSlots) (j : (T.atKey s).partnerFrame.Index) :
    ExitBands.Sector E.bands (terminalSlot s H u)
      ((T.atKey s).history.vector (T.atKey s).noSlots u.emitted b j) := by
  intro t f hf
  let M := T.atKey s
  let a := terminalSlot s H u
  let lines := E.bands.lines
  have ht := terminalSlot_spec s H u
  have hs : 0 < spacing s.val := opening_slot_spacing_pos s M
  have hsize := terminal_size ht.2.2.2.2
  have hslot : Amplitude (ExitBands.slotPart c B.H M.d lines a f) :=
    (slotPart_integrals B.H lines a f (E.bands.amplitude a)).1
  have hbefore {k : ℕ} (hk : k < M.noSlots) (hne : k ≠ a) {i : Bin} (hi : i ∈ (u.emitted k).support) :
      Disjoint (closure (ExitBands.bands M.d lines)) (closure (PartnerPorts.portBand M.d i.2)) := by
    have hi' := word_index_pos hi (hu k hk i hi).1
    have hd := u.down k
    exact E.bands.earlier _ (other_word_ordinary s H u hu hk hne hi) _
      (u.allowed k (by omega)) i hi
  constructor
  · apply history_row_phase s u hu ht.1 hb j t hf
      (amplitude_add hf (amplitude_smul _ (bandPart_valid lines hf))) hsize
    · intro k hk i hi
      by_cases he : k = a
      · subst k
        rw [ite_eq_left (show a = terminalSlot s H u from rfl)]
        exact visit_coeff_terminal_band B.H lines i _ (terminal_word_lines s E H u hi).2 t f
      · rw [ite_eq_right he, one_mul]
        exact (visit_coeff_spectator B.H lines i _ (hbefore hk he hi) a t f).1
    · intro i hi
      exact (visit_coeff_spectator B.H lines i _ (E.bands.partner i.2 hi) a t f).1
  · apply history_row_phase s u hu ht.1 hb j t hf
      (amplitude_add hf (amplitude_smul _ hslot)) hsize
    · intro k hk i hi
      by_cases he : k = a
      · subst k
        rw [ite_eq_left (show a = terminalSlot s H u from rfl)]
        obtain ⟨hi₁, hi₂⟩ := terminal_word_lines s E H u hi
        exact visit_coeff_terminal_slot B.H lines a t hs (fun l hl => exit_line_pos s E hl)
          (E.bands.amplitude a) hf i (hu a ht.1 i hi).1 hi₁ hi₂
      · rw [ite_eq_right he, one_mul]
        exact (visit_coeff_spectator B.H lines i _ (hbefore hk he hi) a t f).2
    · intro i hi
      exact (visit_coeff_spectator B.H lines i _ (E.bands.partner i.2 hi) a t f).2

/-- The table's eventual duration bound places the whole slot list
inside the aperture of the installed exit decoder. -/
theorem eventually_dates_aperture (T : Table B) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : Live B, s.val.1 = n →
      ((T.atKey s).noSlots : ℝ) ≤ (r s.val.1)^3 := by
  filter_upwards [T.bounds 0 1 zero_lt_one] with n hn s hs
  have he := (hn s hs).1
  rw [hs]
  simpa only [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] using he

section Photo

variable {R : ℝ} {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}
  {Z : Sorted N A i h} {G : Smoother}

/-- The exact row condition for the canonical counted date, at the
terminal slot determined by the record's ordinary words. -/
def CountDateSectors (photo : Photo G Z)
    (H : ∀ s ∈ Z.settings, StationaryMargins (T := T) s) : Prop :=
  ∀ s (hs : s ∈ Z.settings) (l : Fin (photo.counts s).n),
    let M := T.atKey s
    let u := (photo.counts s).result l
    ∀ b < M.noSlots, PartnerWalk.crossing s.val (u.m b) (u.m (b + 1)) →
      ∀ j, ExitBands.Sector (N.source s).E.bands (terminalSlot s (H s hs) u)
        (M.history.vector M.noSlots u.emitted b j)

/-- The canonical counted-date assertion reduces to the coherent row
test of the installed exit spectrum inside its decoded aperture. -/
theorem countedDates_iff_sectors (photo : Photo G Z)
    (H : ∀ s ∈ Z.settings, StationaryMargins (T := T) s)
    (hdate : ∀ s (hs : s ∈ Z.settings) (l : Fin (photo.counts s).n),
      (terminalSlot s (H s hs) ((photo.counts s).result l) : ℝ) ≤ (r s.val.1)^3) :
    countedDates Z photo ↔ CountDateSectors photo H := by
  constructor
  · intro hcount s hs l
    dsimp only
    intro b hb hcross
    let u := (photo.counts s).result l
    let a := terminalSlot s (H s hs) u
    obtain ⟨a', _, hpos, hzero, _, _, hfix⟩ := hcount s hs l
    obtain ⟨_, hpos', hzero', _, _⟩ := terminalSlot_spec s (H s hs) u
    have he : a' = a := record_terminalSlot_unique u ⟨hpos, hzero⟩ ⟨hpos', hzero'⟩
    rw [he] at hfix
    obtain ⟨_, b', hb', hc', hQ⟩ := (photo.counts s).packet l
    obtain ⟨_, _, hUnique⟩ := record_partner_firstCrossing T s u
    have hbb : b' = b := (hUnique b' ⟨hb', hc'⟩).trans (hUnique b ⟨hb, hcross⟩).symm
    subst b'
    exact (date_projection_iff s (N.source s).E hQ (hdate s hs l)).mp hfix
  · intro hrows s hs l
    let u := (photo.counts s).result l
    let a := terminalSlot s (H s hs) u
    obtain ⟨ha, hpos, hzero, hboundary, hterminal⟩ := terminalSlot_spec s (H s hs) u
    obtain ⟨_, b, hb, hc, hQ⟩ := (photo.counts s).packet l
    exact ⟨a, ha, hpos, hzero, hboundary, hterminal,
      (date_projection_iff s (N.source s).E hQ (hdate s hs l)).mpr (hrows s hs l b hb hc)⟩

/-- The canonical counted date is installed on every separated physical
photo count once the actual terminal slot lies inside the exit aperture. -/
theorem countedDates_of_stationary (photo : Photo G Z)
    (H : ∀ s ∈ Z.settings, StationaryMargins (T := T) s)
    (hdate : ∀ s (hs : s ∈ Z.settings) (l : Fin (photo.counts s).n),
      (terminalSlot s (H s hs) ((photo.counts s).result l) : ℝ) ≤ (r s.val.1)^3) :
    countedDates Z photo := by
  apply (countedDates_iff_sectors photo H hdate).mpr
  intro s hs l
  dsimp only
  intro b hb _ j
  exact history_row_sector s (N.source s).E (H s hs) ((photo.counts s).result l)
    ((photo.counts s).packet l).1 hb j

/-- A duration bound on the full slot list suffices for every count
date, independently of the particular photo smoother. -/
theorem countedDates_of_stationary_of_slots (photo : Photo G Z)
    (H : ∀ s ∈ Z.settings, StationaryMargins (T := T) s)
    (hslots : ∀ s ∈ Z.settings, ((T.atKey s).noSlots : ℝ) ≤ (r s.val.1)^3) :
    countedDates Z photo := by
  apply countedDates_of_stationary photo H
  intro s hs l
  exact (Nat.cast_le.mpr (terminalSlot_spec s (H s hs) ((photo.counts s).result l)).1.le).trans
    (hslots s hs)

end Photo

end QG.Scalar.Evaporation.SortedCountDates
