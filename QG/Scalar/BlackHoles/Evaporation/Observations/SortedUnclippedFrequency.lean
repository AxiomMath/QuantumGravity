import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCenteredFrequency
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedEmittedGram

/-! The original physical energy and the nonterminal centered frequency
on the coherent accepted terminal sections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.RecordTape
open QG.ScalarModel.BH.IdleLaw (spacing length₂ reserve threshold)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Boson QG.Recognition QG.Scalar.Records

namespace QG.Scalar.Evaporation.SortedUnclippedFrequency

open SortedSectionClock (Section)
open SortedTapeOrder SortedCountCoverage SortedNewPrice SortedCenteredFrequency
open private total_div_mass from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceEmptyPrice
open private band_center lineWeight_measurable clippedEnergy clippedSectionOp
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCenteredFrequency
open private sumBands_ofFn sumBands clip_borel from QG.Scalar.BlackHoles.Evaporation.Observations.SortedNewPrice
open private acceptedHistory emitted_eq_history history_vector_eq_of_prefix
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedEmittedGram
open private AcceptedHistory.record AcceptedHistory.word_eq AcceptedHistory.slot
  AcceptedHistory.slot_lt AcceptedHistory.row AcceptedHistory.separated AcceptedHistory.crossing
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedEmittedGram

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {T : Table B} {P : Tape} {settings : Finset (Live B)}
  {lastOld : Fin P.n} {release : Live B → ℕ → Fin P.n}

private theorem energy_event (S : Set ℝ) (hS : MeasurableSet S) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P S v) k =
      if (freeTotal c.hbar k).1 ∈ S then x.F.wave n v k else 0 := by
  rw [x.F.totalEnergy S hS]
  exact x.F.particles _ (measurable_fst hS) n v

private theorem energy_coordinate_event (S : Set ℝ) (hS : MeasurableSet S)
    (v : x.H.E) (q : WaveIndex) :
    ∀ᵐ k ∂waveMeasure q, (QG.Scalar.Microscopic.visitSectors x).coordinate q (x.F.energy.P S v) k =
      if (freeTotal c.hbar k).1 ∈ S then (QG.Scalar.Microscopic.visitSectors x).coordinate q v k else 0 := by
  let V := QG.Scalar.Microscopic.visitSectors x
  filter_upwards [V.coordinate_ae q (x.F.energy.P S v), V.coordinate_ae q v,
    energy_event S hS v q.1] with k ho hi he
  rw [ho, hi]
  change x.F.wave q.1 (x.F.energy.P S v) k q.2 = _
  rw [he]
  split <;> rfl

private theorem energy_wave_graph {g : ℝ → ℂ} (hg : Measurable g) (v z : x.H.E) :
    Graph (x.F.energy.mult g) v z ↔
      ∀ n, ∀ᵐ k ∂volume, x.F.wave n z k = g (freeTotal c.hbar k).1 • x.F.wave n v k := by
  let V := QG.Scalar.Microscopic.visitSectors x
  have hmeas (q : WaveIndex) : Measurable (fun k : Shell q.1 => (freeTotal c.hbar k).1) :=
    measurable_fst.comp ((ShellObservable.charge c.hbar).measurable q.1)
  rw [QG.Spectral.sectorGraph V.coordinate_sum hmeas energy_coordinate_event hg]
  constructor
  · intro h n
    refine (ae_all_iff.2 fun j : Spins n => ?_).mono fun k hk => funext hk
    filter_upwards [h ⟨n,j⟩, V.coordinate_ae ⟨n,j⟩ z, V.coordinate_ae ⟨n,j⟩ v]
      with k hq hz hv
    exact hz.symm.trans (hq.trans (congrArg (g (freeTotal c.hbar k).1 * ·) hv))
  · intro h q
    filter_upwards [h q.1, V.coordinate_ae q z, V.coordinate_ae q v] with k hq hz hv
    rw [hz, hv]
    exact congrFun hq q.2

private theorem clippedEnergy_wave (hR : 0 ≤ R) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (clippedEnergy x R v) k =
      ((min (R ^ 5) (max 0 ((freeTotal c.hbar k).1 / c.mass)) : ℝ) : ℂ) • x.F.wave n v k :=
  (energy_wave_graph (clip_borel (c := c) (pow_nonneg hR 5)).1 v _).mp
    (QG.Spectral.graphBounded _ (clip_borel (c := c) (pow_nonneg hR 5)) v) n

variable (s : Live B)

private theorem grid_on_row (u : Record (s := s) (T.atKey s)) (v : x.H.E)
    (hassign : RowBandAssignments s u v) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 →
      (∑ l, IdleLaw.center s.val (frequency c (k l))) = entryPrice s T := by
  filter_upwards [hassign n] with k hk j hj
  obtain ⟨ν, hν, labels, hl, hf⟩ := hk j hj
  calc
    _ = ∑ l, IdleLaw.mass s.val (labels l).2.2 :=
      Finset.sum_congr rfl fun l _ => band_center (T.atKey s).d (T.atKey s).ports.spacingPositive (hf l)
    _ = _ := by
      rw [← sumBands_ofFn labels (fun q => IdleLaw.mass s.val q.2.2), hl]
      exact historyBands_price s u hν

private theorem frequency_on_window (v : x.H.E) (width : ℝ)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) v = v)
    (hcap : entryPrice s T + width ≤ R ^ 5) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → Body.energy c k ≤ R ^ 5 := by
  filter_upwards [energy_event _ (priceWindow_measurable c (entryPrice s T) width) v n]
    with k hk j hj
  rw [hfix] at hk
  have hmem : (freeTotal c.hbar k).1 ∈ priceWindow c (entryPrice s T) width := by
    by_contra hn
    rw [ite_eq_right hn] at hk
    exact hj (congrFun hk j)
  have hupper : (freeTotal c.hbar k).1 / c.mass ≤ entryPrice s T + width := hmem.2
  rw [total_div_mass] at hupper
  exact hupper.trans hcap

private theorem frequency_nonneg (k : Space3) : 0 ≤ frequency c k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem energy_nonneg {n : ℕ} (k : Shell n) : 0 ≤ Body.energy c k :=
  Finset.sum_nonneg fun _ _ => frequency_nonneg _

/-- Clipping has no effect on the count window below the installed cap.
The resulting vector belongs to the graph of the original normalized
physical energy. -/
theorem unclipped_graph_of_count_window (hR : 0 ≤ R) (v : x.H.E) (width : ℝ)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) v = v)
    (hcap : entryPrice s T + width ≤ R ^ 5) :
    Graph (x.F.energy.mult (fun e => ((e / c.mass : ℝ) : ℂ))) v (clippedEnergy x R v) := by
  apply (energy_wave_graph (by fun_prop) _ _).mpr
  intro n
  filter_upwards [clippedEnergy_wave hR v n, frequency_on_window s v width hfix hcap n]
    with k hk hsupport
  rw [hk, total_div_mass]
  funext j
  change _ * x.F.wave n v k j = _ * x.F.wave n v k j
  by_cases hj : x.F.wave n v k j = 0
  · simp only [hj, mul_zero]
  · rw [max_eq_right (energy_nonneg k), min_eq_right (hsupport j hj)]

variable (L : PaddedSort.Layout T R P settings lastOld release)
    (counts : CountFamily T)

private theorem emitted_count_row (hcount : Enumerates L counts)
    {s : Live B} (hs : s ∈ settings) {a : P.String} (ha : L.accepts s a) :
    ∃ l : Fin (counts s).n, ∃ b < (T.atKey s).noSlots,
      PartnerWalk.crossing s.val (((counts s).result l).m b) (((counts s).result l).m (b + 1)) ∧
      ∃ j, L.emitted s a =
        (T.atKey s).history.vector (T.atKey s).noSlots ((counts s).result l).emitted b j := by
  let A := acceptedHistory L s a ha
  obtain ⟨l, hl⟩ := hcount s hs a ha
  let u := (counts s).result l
  have he (k : ℕ) (hk : k < (T.atKey s).noSlots) : (AcceptedHistory.record A).emitted k = u.emitted k := by
    rw [AcceptedHistory.word_eq A, ite_eq_left hk, hl k hk]
  have hm (k : ℕ) (hk : k ≤ (T.atKey s).noSlots) : (AcceptedHistory.record A).m k = u.m k := by
    induction k with
    | zero => exact (AcceptedHistory.record A).initial.trans u.initial.symm
    | succ k ih =>
      have hk' := Nat.lt_of_succ_le hk
      apply Nat.add_right_cancel (m := IdleLaw.index (u.emitted k))
      calc
        _ = (AcceptedHistory.record A).m k := by rw [← he k hk', (AcceptedHistory.record A).down k]
        _ = u.m k := ih hk'.le
        _ = _ := (u.down k).symm
  refine ⟨l, (AcceptedHistory.slot A), (AcceptedHistory.slot_lt A), ?_, (AcceptedHistory.row A), (emitted_eq_history L ha A).trans ?_⟩
  · rw [← hm (AcceptedHistory.slot A) (AcceptedHistory.slot_lt A).le, ← hm ((AcceptedHistory.slot A) + 1) (AcceptedHistory.slot_lt A)]
    exact AcceptedHistory.crossing A
  · exact history_vector_eq_of_prefix s (AcceptedHistory.separated A) ((counts s).packet l).1 he (AcceptedHistory.slot_lt A) (AcceptedHistory.row A)

private theorem centered_abs_le_frequency (hs : 0 < spacing s.val) (k : Space3) :
    |centeredWeight c s.val k| ≤ frequency c k := by
  let e := frequency c k
  let y := e / spacing s.val + 1 / 2
  have he : 0 ≤ e := frequency_nonneg k
  have hy : 0 ≤ y := by positivity
  have hmul : y * spacing s.val = e + spacing s.val / 2 := by
    dsimp [y]
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
    ring
  change |e - (⌊y⌋₊ : ℝ) * spacing s.val| ≤ e
  apply abs_le.mpr
  refine ⟨?_, sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hs.le)⟩
  by_cases hz : ⌊y⌋₊ = 0
  · simpa [hz] using neg_le_self he
  · have hlow : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hfloor := mul_le_mul_of_nonneg_right (Nat.floor_le hy) hs.le
    have hspacing := mul_le_mul_of_nonneg_right hlow hs.le
    rw [hmul] at hfloor
    linarith

private def shellSum (g : Space3 → ℝ) (hg : Measurable g) : ShellObservable ℝ where
  value _ k := ∑ j, g (k j)
  measurable _ := Finset.measurable_sum _ fun j _ => hg.comp (measurable_pi_apply j)
  perm _ σ k := Equiv.sum_comp σ (fun j => g (k j))

private def signedCut (cap z : ℝ) : ℝ := max (-cap) (min cap z)

private theorem signedCut_bb (cap : ℝ) (hc : 0 ≤ cap) :
    IsBoundedBorel (fun z => ((signedCut cap z : ℝ) : ℂ)) := by
  refine ⟨(measurable_const.max (measurable_const.min measurable_id)).complex_ofReal, cap, fun z => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private def shellWeightOp (x : Realized c) (cap : ℝ) (g : Space3 → ℝ) (hg : Measurable g) : Op x.H :=
  ((shellSum g hg).spectral (QG.Scalar.Microscopic.visitSectors x)).bounded
    (fun z => ((signedCut cap z : ℝ) : ℂ))

private theorem shellWeight_wave (cap : ℝ) (hc : 0 ≤ cap)
    {g : Space3 → ℝ} (hg : Measurable g) (hbound : ∀ k, |g k| ≤ frequency c k)
    (v : x.H.E) (n : ℕ)
    (hv : ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → Body.energy c k ≤ cap) :
    ∀ᵐ k ∂volume, ∀ j, x.F.wave n (shellWeightOp x cap g hg v) k j =
      (∑ l, (g (k l) : ℂ)) * x.F.wave n v k j := by
  filter_upwards [(shellSum g hg).spectral_bounded (QG.Scalar.Microscopic.visitSectors x)
    (signedCut_bb cap hc) n v, hv] with k hk henergy j
  have hj := congrFun hk j
  change x.F.wave n (shellWeightOp x cap g hg v) k j =
    (signedCut cap (∑ l, g (k l)) : ℂ) * x.F.wave n v k j at hj
  rw [hj, ← Complex.ofReal_sum]
  by_cases hz : x.F.wave n v k j = 0
  · simp only [hz, mul_zero]
  · have hsum : |∑ l, g (k l)| ≤ cap :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun l _ => hbound (k l)).trans (henergy j hz))
    rw [signedCut, min_eq_right (abs_le.mp hsum).2, max_eq_right (abs_le.mp hsum).1]

/-- One-particle centered weight off the two installed isolated groups. -/
def nonterminalWeight (E : Exit (T.atKey s)) (k : Space3) : ℝ :=
  if frequency c k ∈ ExitBands.bands (T.atKey s).d ((T.atKey s).ports.lines ∪ E.bands.lines)
  then 0 else centeredWeight c s.val k

private theorem bandSets_disjoint (E : Exit (T.atKey s)) : Disjoint
    (ExitBands.bands (T.atKey s).d (T.atKey s).ports.lines)
    (ExitBands.bands (T.atKey s).d E.bands.lines) := by
  rw [Set.disjoint_left]
  intro e hp he
  obtain ⟨l, hl⟩ := mem_iUnion.mp hp
  obtain ⟨hl', he'⟩ := mem_iUnion.mp hl
  exact Set.disjoint_left.mp (E.bands.partner l hl') (subset_closure he) (subset_closure he')

private theorem centered_partition (E : Exit (T.atKey s)) (k : Space3) :
    centeredWeight c s.val k =
      lineWeight (T.atKey s).d c (T.atKey s).ports.lines k +
        lineWeight (T.atKey s).d c E.bands.lines k + nonterminalWeight s E k := by
  have hu : frequency c k ∈ ExitBands.bands (T.atKey s).d ((T.atKey s).ports.lines ∪ E.bands.lines) ↔
      frequency c k ∈ ExitBands.bands (T.atKey s).d (T.atKey s).ports.lines ∨
      frequency c k ∈ ExitBands.bands (T.atKey s).d E.bands.lines := by
    simp only [ExitBands.bands, mem_iUnion, Finset.mem_union]
    constructor
    · rintro ⟨l, hl | hl, he⟩
      · exact Or.inl ⟨l, hl, he⟩
      · exact Or.inr ⟨l, hl, he⟩
    · rintro (⟨l, hl, he⟩ | ⟨l, hl, he⟩)
      · exact ⟨l, Or.inl hl, he⟩
      · exact ⟨l, Or.inr hl, he⟩
  by_cases hp : frequency c k ∈ ExitBands.bands (T.atKey s).d (T.atKey s).ports.lines
  · have ht : frequency c k ∉ ExitBands.bands (T.atKey s).d E.bands.lines :=
      fun ht => Set.disjoint_left.mp (bandSets_disjoint s E) hp ht
    simp [lineWeight, nonterminalWeight, hu, hp, ht]
  · by_cases ht : frequency c k ∈ ExitBands.bands (T.atKey s).d E.bands.lines <;>
      simp [lineWeight, nonterminalWeight, hu, hp, ht]

private theorem nonterminalWeight_measurable (E : Exit (T.atKey s)) :
    Measurable (nonterminalWeight s E) := by
  have hf : Measurable (frequency c) := by unfold frequency; fun_prop
  have hcenter : Measurable (IdleLaw.center s.val) :=
    (measurable_of_countable (IdleLaw.mass s.val)).comp (Nat.measurable_floor.comp (by fun_prop))
  have hbands : MeasurableSet (ExitBands.bands (T.atKey s).d ((T.atKey s).ports.lines ∪ E.bands.lines)) := by
    unfold ExitBands.bands
    refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
    apply measurableSet_Ioo.preimage
    fun_prop
  exact measurable_const.piecewise (hbands.preimage hf) (hf.sub (hcenter.comp hf))

private theorem lineWeight_abs (lines : Finset ℕ) (k : Space3) :
    |lineWeight (T.atKey s).d c lines k| ≤ frequency c k := by
  unfold lineWeight
  split
  · exact centered_abs_le_frequency s (T.atKey s).ports.spacingPositive k
  · simpa using frequency_nonneg (c := c) k

private theorem nonterminalWeight_abs (E : Exit (T.atKey s)) (k : Space3) :
    |nonterminalWeight s E k| ≤ frequency c k := by
  unfold nonterminalWeight
  split
  · simpa using frequency_nonneg (c := c) k
  · exact centered_abs_le_frequency s (T.atKey s).ports.spacingPositive k

private def groupOp (R : ℝ) (lines : Finset ℕ) : Op x.H :=
  shellWeightOp x (R ^ 5) (lineWeight (T.atKey s).d c lines)
    (lineWeight_measurable (T.atKey s).d c lines)

/-- Bounded representative of the literal nonterminal centered multiplier.
Its cutoff is inactive on all nonzero count components in the price window. -/
def nonterminalOp (R : ℝ) (E : Exit (T.atKey s)) : Op x.H :=
  shellWeightOp x (R ^ 5) (nonterminalWeight s E) (nonterminalWeight_measurable s E)

/-- The nonterminal operator acts on the original sector by its uncapped signed sum. -/
theorem nonterminalOp_wave (E : Exit (T.atKey s)) (hR : 0 ≤ R) (v : x.H.E) (width : ℝ)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) v = v)
    (hcap : entryPrice s T + width ≤ R ^ 5) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j, x.F.wave n (nonterminalOp s R E v) k j =
      (∑ l, (nonterminalWeight s E (k l) : ℂ)) * x.F.wave n v k j :=
  shellWeight_wave (R ^ 5) (pow_nonneg hR 5) _ (nonterminalWeight_abs s E) v n
    (frequency_on_window s v width hfix hcap n)

private theorem groupOp_wave (hR : 0 ≤ R) (lines : Finset ℕ) (v : x.H.E) (width : ℝ)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) v = v)
    (hcap : entryPrice s T + width ≤ R ^ 5) (n : ℕ) :
    x.F.wave n (groupOp (T := T) s R lines v) =ᵐ[volume]
      lineSector (T.atKey s).d c lines (x.F.wave n v) :=
  (shellWeight_wave (R ^ 5) (pow_nonneg hR 5) _ (lineWeight_abs s lines) v n
    (frequency_on_window s v width hfix hcap n)).mono fun _ hk => funext hk

set_option maxHeartbeats 800000 in
private theorem energy_row_eq (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : Record (s := s) (T.atKey s)) (v : x.H.E) (width : ℝ)
    (hassign : RowBandAssignments s u v)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) v = v)
    (hcap : entryPrice s T + width ≤ R ^ 5) :
    clippedEnergy x R v =
      (entryPrice s T : ℂ) • v + groupOp (T := T) s R (T.atKey s).ports.lines v +
      groupOp (T := T) s R E.bands.lines v + nonterminalOp s R E v := by
  let V := QG.Scalar.Microscopic.visitSectors x
  let p := (entryPrice s T : ℂ) • v
  let a := groupOp (T := T) s R (T.atKey s).ports.lines v
  let b := groupOp (T := T) s R E.bands.lines v
  let d := nonterminalOp s R E v
  change clippedEnergy x R v = p + a + b + d
  apply V.ext
  intro n
  have henergy := (energy_wave_graph (g := fun e => ((e / c.mass : ℝ) : ℂ)) (by fun_prop) v _).mp
    (unclipped_graph_of_count_window s hR v width hfix hcap) n
  filter_upwards [henergy, grid_on_row s u v hassign n,
    groupOp_wave s hR (T.atKey s).ports.lines v width hfix hcap n,
    groupOp_wave s hR E.bands.lines v width hfix hcap n,
    nonterminalOp_wave s E hR v width hfix hcap n,
    V.wave_add n (p + a + b) d, V.wave_add n (p + a) b, V.wave_add n p a,
    V.wave_smul n (entryPrice s T : ℂ) v] with k hk hgrid ha hb hd h₁ h₂ h₃ hp
  change x.F.wave n (clippedEnergy x R v) k = x.F.wave n (p + a + b + d) k
  change x.F.wave n (p + a + b + d) k = x.F.wave n (p + a + b) k + x.F.wave n d k at h₁
  change x.F.wave n (p + a + b) k = x.F.wave n (p + a) k + x.F.wave n b k at h₂
  change x.F.wave n (p + a) k = x.F.wave n p k + x.F.wave n a k at h₃
  change x.F.wave n p k = (entryPrice s T : ℂ) • x.F.wave n v k at hp
  rw [h₁, h₂, h₃, hp, hk, total_div_mass]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change x.F.wave n a k = _ at ha
  change x.F.wave n b k = _ at hb
  change ∀ j, x.F.wave n d k j = _ at hd
  rw [ha, hb, hd]
  simp only [lineSector]
  by_cases hz : x.F.wave n v k j = 0
  · simp [hz]
  · have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun l _ => centered_partition s E (k l))
    simp only [centeredWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib, hgrid j hz] at hsum
    have he : Body.energy c k =
        entryPrice s T + (∑ l, lineWeight (T.atKey s).d c (T.atKey s).ports.lines (k l)) +
          (∑ l, lineWeight (T.atKey s).d c E.bands.lines (k l)) +
            (∑ l, nonterminalWeight s E (k l)) := by
      change Body.energy c k - _ = _ at hsum
      linarith
    rw [he]
    push_cast
    ring

private theorem groupOp_pair_zero (hR : 0 ≤ R) (lines : Finset ℕ)
    (v w : x.H.E) (width : ℝ)
    (hfix : x.F.energy.P (priceWindow c (entryPrice s T) width) w = w)
    (hcap : entryPrice s T + width ≤ R ^ 5)
    (hzero : ∀ n, physicalLinePair (T.atKey s).d x lines n v w = 0) :
    ⟪v, groupOp (T := T) s R lines w⟫_ℂ = 0 := by
  rw [← (x.F.inner v (groupOp (T := T) s R lines w)).tsum_eq]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) (fun n => ?_)).trans tsum_zero
  rw [sectorInner_congr EventuallyEq.rfl (groupOp_wave s hR lines w width hfix hcap n)]
  exact hzero n

/-- The full physical row matrix has the exact grid price and only the
nonterminal centered frequency. The partner and terminal matrices vanish
between distinct rows as well as on their diagonals. -/
theorem count_row_matrix (E : Exit (T.atKey s))
    (H : SortedCountDates.StationaryMargins (T := T) s) (hR : 0 ≤ R)
    (width : ℝ) (hcap : entryPrice s T + width ≤ R ^ 5)
    (hrows : CountPriceRows counts s width) (l m : Fin (counts s).n)
    {a b : ℕ} (ha : a < (T.atKey s).noSlots) (hb : b < (T.atKey s).noSlots)
    (hc : PartnerWalk.crossing s.val (((counts s).result m).m b) (((counts s).result m).m (b + 1)))
    (j k : (T.atKey s).partnerFrame.Index) :
    let M := T.atKey s
    let v := M.history.vector M.noSlots ((counts s).result l).emitted a j
    let w := M.history.vector M.noSlots ((counts s).result m).emitted b k
    ⟪v, clippedEnergy x R w⟫_ℂ =
      (entryPrice s T : ℂ) * ⟪v,w⟫_ℂ + ⟪v, nonterminalOp s R E w⟫_ℂ := by
  dsimp only
  let M := T.atKey s
  let v := M.history.vector M.noSlots ((counts s).result l).emitted a j
  let w := M.history.vector M.noSlots ((counts s).result m).emitted b k
  have hwindow := hrows m b hb hc k
  have hassign := SortedHistoryBands.countBandAssignments s counts m b hb hc k
  change ⟪v, clippedEnergy x R w⟫_ℂ =
    (entryPrice s T : ℂ) * ⟪v,w⟫_ℂ + ⟪v, nonterminalOp s R E w⟫_ℂ
  rw [energy_row_eq s E hR ((counts s).result m) w width hassign hwindow hcap]
  simp only [inner_add_right, inner_smul_right]
  rw [groupOp_pair_zero s hR M.ports.lines v w width hwindow hcap
    (fun n => countPartner_centered s counts n l m ha hb j k),
    groupOp_pair_zero s hR E.bands.lines v w width hwindow hcap
      (fun n => countTerminal_centered s E H counts n l m ha hb j k), add_zero, add_zero]


variable (G : SectionGram L) (fail : Hilbert)

/-- The ideal section of the original accepted tape superposition. -/
def idealSection (α : Accepted L → ℂ) (s : Live B) : Section T s :=
  SortedSectionClock.view T settings fail s
    (acceptedIso L G fail (∑ a, α a • ket a))

/-- Its pointwise representative retains the old/new pair from every
accepted string and the complex coefficients of the common tape vector. -/
theorem idealSection_ae (α : Accepted L → ℂ) {s : Live B} (hs : s ∈ settings) :
    idealSection L G fail α s =ᵐ[terminalMeasure (T.atKey s).frame.μ]
      fun p => ∑ a, α a • L.vector s a.val p := by
  have he : idealSection L G fail α s =
      ∑ a, α a • SortedSectionClock.view T settings fail s (column L G fail a) := by
    unfold idealSection
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => by
      change α a • SortedSectionClock.view T settings fail s (acceptedIso L G fail (ket a)) = _
      rw [acceptedIso_ket]
  rw [he]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [eventually_all.mpr (fun a : Accepted L =>
    view_column L G fail hs a), eventually_all.mpr (fun a : Accepted L =>
    Lp.coeFn_smul (α a) (SortedSectionClock.view T settings fail s (column L G fail a)))]
    with p hp hsmul
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [hsmul a]; simp only [Pi.smul_apply, hp a]

private def sectionPull (s : Live B) (Q : Op x.H) : Section T s →L[ℂ] Section T s :=
  ((T.atKey s).join.joint.right.pull Q).compLpL 2 (terminalMeasure (T.atKey s).frame.μ)

/-- The coherent ideal section is entirely in the physical right-leg
price window. This uses the original count projections on each pair. -/
theorem idealSection_price_window (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    (width : ℝ) (hrows : CountPriceRows counts s width) (α : Accepted L → ℂ) :
    sectionPull (T := T) s (x.F.energy.P (priceWindow c (entryPrice s T) width))
      (idealSection L G fail α s) = idealSection L G fail α s := by
  let u := idealSection L G fail α s
  let A := x.F.energy.P (priceWindow c (entryPrice s T) width)
  let Q := (T.atKey s).join.joint.right.pull A
  have hfix (a : P.String) (p : Four × Mat3 × PartnerFrame.Signs) :
      Q (L.vector s a p) = L.vector s a p := by
    unfold PaddedSort.Layout.vector
    split
    · rename_i ha
      have hem := countSum_emitted L counts hcount hs ha
      have he : A (L.emitted s a) = L.emitted s a :=
        (congrArg A hem.symm).trans
          ((DFunLike.congr_fun (priceWindow_covers_counts counts s hrows) (L.emitted s a)).trans hem)
      rw [(T.atKey s).join.joint.second, he]
    · exact map_zero _
  apply Lp.ext
  filter_upwards [idealSection_ae L G fail α hs, Q.coeFn_compLpL u] with p hp hQ
  change (Q.compLpL 2 _ u) p = u p
  change u p = _ at hp
  rw [hQ, hp, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hfix]

/-- The literal nonterminal centered read after the original right leg. -/
def nonterminalMean (R : ℝ) (s : Live B) (E : Exit (T.atKey s)) (u : Section T s) : ℝ :=
  (⟪u, sectionPull s (nonterminalOp s R E) u⟫_ℂ).re

private theorem vector_entry (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    (E : Exit (T.atKey s)) (H : SortedCountDates.StationaryMargins (T := T) s)
    (hR : 0 ≤ R) (width : ℝ) (hcap : entryPrice s T + width ≤ R ^ 5)
    (hrows : CountPriceRows counts s width) (a b : P.String)
    (p : Four × Mat3 × PartnerFrame.Signs) :
    let S := (T.atKey s).join.joint
    ⟪L.vector s a p, S.right.pull (clippedEnergy x R) (L.vector s b p)⟫_ℂ =
      (entryPrice s T : ℂ) * ⟪L.vector s a p, L.vector s b p⟫_ℂ +
        ⟪L.vector s a p, S.right.pull (nonterminalOp s R E) (L.vector s b p)⟫_ℂ := by
  dsimp only
  by_cases ha : L.accepts s a
  · by_cases hb : L.accepts s b
    · obtain ⟨l, j, hj, _, i, hleft⟩ := emitted_count_row L counts hcount hs ha
      obtain ⟨m, k, hk, hc, n, hright⟩ := emitted_count_row L counts hcount hs hb
      simp only [PaddedSort.Layout.vector, ite_eq_left ha, ite_eq_left hb,
        (T.atKey s).join.joint.second, (T.atKey s).join.joint.inner]
      rw [hleft, hright, count_row_matrix s counts E H hR width hcap hrows l m hj hk hc i n]
      ring
    · simp [PaddedSort.Layout.vector, hb]
  · simp [PaddedSort.Layout.vector, ha]

private theorem coherent_density (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    (E : Exit (T.atKey s)) (H : SortedCountDates.StationaryMargins (T := T) s)
    (hR : 0 ≤ R) (width : ℝ) (hcap : entryPrice s T + width ≤ R ^ 5)
    (hrows : CountPriceRows counts s width) (α : Accepted L → ℂ)
    (p : Four × Mat3 × PartnerFrame.Signs) :
    let z := ∑ a, α a • L.vector s a.val p
    let S := (T.atKey s).join.joint
    ⟪z, S.right.pull (clippedEnergy x R) z⟫_ℂ =
      (entryPrice s T : ℂ) * ⟪z,z⟫_ℂ + ⟪z, S.right.pull (nonterminalOp s R E) z⟫_ℂ := by
  let S := (T.atKey s).join.joint
  let C := S.right.pull (clippedEnergy x R)
  let B := S.right.pull (nonterminalOp s R E)
  let price := (entryPrice s T : ℂ)
  let D := C - B - price • (1 : Op (T.atKey s).join.total)
  let y (a : Accepted L) := L.vector s a.val p
  let z := ∑ a, α a • y a
  have hzero (a b : Accepted L) : ⟪y a, D (y b)⟫_ℂ = 0 := by
    simp only [D, sub_apply, inner_sub_right, smul_apply, inner_smul_right, one_apply_eq_self]
    have he := vector_entry L counts hcount hs E H hR width hcap hrows a.val b.val p
    change ⟪y a, C (y b)⟫_ℂ = price * ⟪y a, y b⟫_ℂ + ⟪y a, B (y b)⟫_ℂ at he
    rw [he]
    ring
  have hz : ⟪z, D z⟫_ℂ = 0 := by
    simp only [z, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hzero, mul_zero, Finset.sum_const_zero]
  simp only [D, sub_apply, inner_sub_right, smul_apply, inner_smul_right, one_apply_eq_self] at hz
  change ⟪z,C z⟫_ℂ = price * ⟪z,z⟫_ℂ + ⟪z,B z⟫_ℂ
  linear_combination hz

/-- The accepted coherent terminal sections use the actual unclipped
frequency, with the exact grid price at the ideal weight. -/
theorem ideal_frequency (hcount : Enumerates L counts) {s : Live B} (hs : s ∈ settings)
    (E : Exit (T.atKey s)) (H : SortedCountDates.StationaryMargins (T := T) s)
    (hR : 0 ≤ R) (width : ℝ) (hcap : entryPrice s T + width ≤ R ^ 5)
    (hrows : CountPriceRows counts s width) (α : Accepted L → ℂ) :
    clippedSectionMean R s (idealSection L G fail α s) =
      ‖idealSection L G fail α s‖ ^ 2 * entryPrice s T +
        nonterminalMean R s E (idealSection L G fail α s) := by
  let u := idealSection L G fail α s
  let C := sectionPull (T := T) s (clippedEnergy x R)
  let B := sectionPull (T := T) s (nonterminalOp s R E)
  let price := (entryPrice s T : ℂ)
  have hc : ⟪u, C u⟫_ℂ = price * ⟪u,u⟫_ℂ + ⟪u,B u⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def u u, L2.inner_def u (B u), ← integral_const_mul,
      ← integral_add ((L2.integrable_inner (𝕜 := ℂ) u u).const_mul price)
        (L2.integrable_inner (𝕜 := ℂ) u (B u))]
    apply integral_congr_ae
    filter_upwards [idealSection_ae L G fail α hs,
      ((T.atKey s).join.joint.right.pull (clippedEnergy x R)).coeFn_compLpL u,
      ((T.atKey s).join.joint.right.pull (nonterminalOp s R E)).coeFn_compLpL u]
      with p hp hc hb
    change (C u) p = _ at hc
    change (B u) p = _ at hb
    rw [hc, hb]
    change u p = _ at hp
    rw [hp]
    exact coherent_density L counts hcount hs E H hR width hcap hrows α p
  change (⟪u,C u⟫_ℂ).re = ‖u‖ ^ 2 * entryPrice s T + (⟪u,B u⟫_ℂ).re
  rw [hc, inner_self_eq_norm_sq_to_K]
  simp [price, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, mul_comm]


open private partnerWord_positive from QG.Scalar.BlackHoles.Evaporation.Observations.SortedHistoryBands

private theorem bands_spacing_bound (bands : Multiset BandLabel)
    (hpos : ∀ q ∈ bands, 0 < q.2.2) (hs : 0 < spacing s.val) :
    (bands.card : ℝ) * spacing s.val ≤ (bands.map (fun q => IdleLaw.mass s.val q.2.2)).sum := by
  induction bands using Multiset.induction_on with
  | empty => simp
  | @cons q bands ih =>
    have hrest := ih (fun i hi => hpos i (Multiset.mem_cons_of_mem hi))
    have hq : (1 : ℝ) ≤ (q.2.2 : ℝ) := by
      exact_mod_cast (hpos q (Multiset.mem_cons_self _ _))
    have hmul := mul_le_mul_of_nonneg_right hq hs.le
    simp only [Multiset.card_cons, Nat.cast_succ, add_mul, Multiset.map_cons, Multiset.sum_cons,
      IdleLaw.mass, one_mul] at *
    linarith

/-- Every occupied positive bin contributes at least one grid spacing.
Thus half the grid price bounds the whole count-window width. -/
theorem countWindow_half_price : CountPriceRows counts s (entryPrice s T / 2) := by
  refine countPriceRows_of_port_spacing s counts (SortedHistoryBands.countBandAssignments s counts) _ ?_
  intro l ν hν
  let u := (counts s).result l
  have hsep := ((counts s).packet l).1
  have hpos (q : BandLabel) (hq : q ∈ historyBands s u ν) : 0 < q.2.2 := by
    rw [historyBands, Multiset.mem_add, Multiset.mem_sum] at hq
    rcases hq with ⟨k, hk, hq⟩ | hq
    · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
      exact (hsep k (Finset.mem_range.mp hk) i ((Finsupp.mem_toMultiset _ _).mp hi)).1
    · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
      exact partnerWord_positive s hν ((Finsupp.mem_toMultiset _ _).mp hi)
  have hbound := bands_spacing_bound s _ hpos (T.atKey s).ports.spacingPositive
  rw [historyBands_price s u hν] at hbound
  convert div_le_div_of_nonneg_right hbound (show 0 ≤ (2 : ℝ) by norm_num) using 1
  ring

section Reached

variable {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}

/-- The half-price count window fits under the physical clipping cap
throughout the retained aperture for the canonical large-radius range. -/
theorem count_half_price_le_cap_of_active (Z : Sorted N A i h) (hR : 100 ≤ R)
    {t : Live B} (ht : t ∈ Z.settings) : entryPrice t T + entryPrice t T / 2 ≤ R ^ 5 := by
  have hact := Z.active t ht
  have hsmall : R / 4 ≤ r t.val.1 := hact.2.1.1
  have hlarge : r t.val.1 ≤ 4 * R := hact.2.1.2
  have hm : 10 ≤ t.val.2.1 := by linarith [hact.1.2.1.1]
  have hm' : t.val.2.1 ≤ (2.1 : ℝ) * r t.val.1 := hact.1.2.1.2
  have hlog : 1 ≤ Real.log t.val.2.1 := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < t.val.2.1)).2
    linarith [Real.exp_one_lt_d9]
  have hlen : 1 ≤ length₂ t.val := by
    simpa only [one_pow, length₂] using pow_le_pow_left₀ zero_le_one hlog 2
  have hden : 10 ≤ t.val.2.1 * length₂ t.val := by
    simpa using mul_le_mul hm hlen (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have hs : 0 < spacing t.val := (T.atKey t).ports.spacingPositive
  have hs₁ : spacing t.val ≤ 1 := by
    apply (div_le_one (by linarith : 0 < t.val.2.1 * length₂ t.val)).2
    linarith [Real.pi_lt_four]
  let base := t.val.2.1 - stopped B t.val - (T.atKey t).d.partner - reserve t.val
  let y := base / spacing t.val - 1 / 2
  have hstart : (T.atKey t).initial = ⌈y⌉₊ := (T.atKey t).starting
  have hbound : entryPrice t T ≤ 9 * R := by
    rw [entryPrice, hstart, IdleLaw.mass]
    have hreserve : 0 ≤ reserve t.val := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hcost := hact.1.2.2.2.1.1
    by_cases hy : y ≤ 0
    · have hzero := hstart.trans (Nat.ceil_eq_zero.mpr hy)
      have hh := opening_initialHigh t (T.atKey t)
      rw [hzero] at hh
      simp only [IdleLaw.mass, Nat.cast_zero, zero_mul] at hh
      have hlo : 0 ≤ threshold t.val := by unfold threshold r; positivity
      linarith
    · have hyn : -1 < y := by linarith
      have hp := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one_of_gt_neg_one hyn).le hs.le
      have he : (y + 1) * spacing t.val = base + spacing t.val / 2 := by
        rw [show y + 1 = base / spacing t.val + 1 / 2 by dsimp [y]; ring,
          add_mul, div_mul_cancel₀ _ hs.ne']
        ring
      rw [he] at hp
      dsimp [base] at hp
      linarith
  have hpow : (27 / 2 : ℝ) ≤ R ^ 4 :=
    (by norm_num : (27 / 2 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hR 4)
  calc
    entryPrice t T + entryPrice t T / 2 ≤ (27 / 2 : ℝ) * R := by linarith
    _ ≤ R ^ 4 * R := mul_le_mul_of_nonneg_right hpow (by linarith)
    _ = R ^ 5 := by ring

/-- The reached weight uses the norm of the reached section. The same
section comparison controls its difference from the ideal weight. -/
theorem ideal_price_weight_error (Z : Sorted N A i h) (v : Letters.E)
    (ideal : ∀ t, Section T t) :
    |(∑ t ∈ Z.settings, ‖ideal t‖ ^ 2 * entryPrice t T) -
      (∑ t ∈ Z.settings, Z.weight t v * entryPrice t T)| ≤
      ∑ t ∈ Z.settings, |entryPrice t T| *
        ((‖Z.view t (Z.state v)‖ + ‖ideal t‖) * ‖Z.view t (Z.state v) - ideal t‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  have hnorm : Z.weight t v = ‖Z.view t (Z.state v)‖ ^ 2 := by
    unfold Sorted.weight Sorted.branch
    rw [Z.norm]
  rw [hnorm, ← sub_mul, abs_mul, mul_comm _ |entryPrice t T|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let u := Z.view t (Z.state v)
  change |‖ideal t‖ ^ 2 - ‖u‖ ^ 2| ≤ (‖u‖ + ‖ideal t‖) * ‖u - ideal t‖
  rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u (ideal t))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The reached physical read compares to the reached grid price with
explicit norm-comparison and nonterminal mean budgets. On the ideal
sections there is no clipping error under the certified count cap. -/
theorem newActual_error_of_accepted_ideal (Z : Sorted N A i h) (hR : 100 ≤ R)
    (v : Letters.E) (α : Accepted L → ℂ) (hcount : Enumerates L counts)
    (hsettings : Z.settings ⊆ settings) (E : ∀ t, Exit (T.atKey t))
    (H : ∀ t ∈ Z.settings, SortedCountDates.StationaryMargins (T := T) t)
    (reachedErr weightErr nonterminalErr : ℝ)
    (hreached : R ^ 5 * ∑ t ∈ Z.settings,
      (‖Z.view t (Z.state v)‖ + ‖idealSection L G fail α t‖) *
        ‖Z.view t (Z.state v) - idealSection L G fail α t‖ ≤ reachedErr)
    (hweight : (∑ t ∈ Z.settings, |entryPrice t T| *
      ((‖Z.view t (Z.state v)‖ + ‖idealSection L G fail α t‖) *
        ‖Z.view t (Z.state v) - idealSection L G fail α t‖)) ≤ weightErr)
    (hnonterminal : |∑ t ∈ Z.settings, nonterminalMean R t (E t) (idealSection L G fail α t)| ≤
      nonterminalErr) :
    |newActual Z v - ∑ t ∈ Z.settings, Z.weight t v * entryPrice t T| ≤
      reachedErr + weightErr + nonterminalErr := by
  let ideal := idealSection L G fail α
  let I := ∑ t ∈ Z.settings, clippedSectionMean R t (ideal t)
  let W := ∑ t ∈ Z.settings, Z.weight t v * entryPrice t T
  let V := ∑ t ∈ Z.settings, ‖ideal t‖ ^ 2 * entryPrice t T
  let K := ∑ t ∈ Z.settings, nonterminalMean R t (E t) (ideal t)
  have hi : I = V + K := by
    dsimp only [I, V, K]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => ideal_frequency L counts G fail hcount
      (hsettings ht) (E t) (H t ht) (by linarith) _ (count_half_price_le_cap_of_active Z hR ht)
      (countWindow_half_price t counts) α
  have hr : |newActual Z v - I| ≤ reachedErr :=
    (newActual_clipped_ideal_error Z (by linarith) v ideal).trans hreached
  have hw : |V - W| ≤ weightErr := (ideal_price_weight_error Z v ideal).trans hweight
  change |newActual Z v - W| ≤ _
  rw [show newActual Z v - W = (newActual Z v - I) + (V - W) + K by rw [hi]; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hr hw)) hnonterminal)

end Reached

end QG.Scalar.Evaporation.SortedUnclippedFrequency
