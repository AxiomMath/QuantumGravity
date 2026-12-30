import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport

/-! Support of the marked moving coefficient on its physical graph and ordered shell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingSupport

set_option maxHeartbeats 1000000

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered measurable_domain)
open MovingFieldBridge (physical shellMeasure ae_shell_iff)
open MovingBlockSymmetrization (Admitted HardScalar movingBands orderedCoefficient)
open MovingPhysicalSupport (Momenta SpinString)
open MovingCellInternal (Allowed)
open PrivateSchedule (Schedule digits positive)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private halfDensity_tests measurable_enlarged scalar_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private primary secondary primary_eq secondary_bounds boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private abbrev shellBase (c : Constants) (e : Ordered a.val) : Base := (physical c a.val e).1

private abbrev Pack (n l : ℕ) (q : Shell n × Shell a.val.hardCount × Shell l)
    (t : Spins n) (f : Spins l) : Ordered a.val :=
  (⟨n,q.1,t⟩, q.2.1, ⟨l,q.2.2,f⟩)

/-- The travelling and hard cuts and the nonzero digit and hard labels on the
same ordered shell. The filling spin string is the one read by the digit. -/
structure Support (z : Base) (e : Ordered a.val) : Prop where
  domain : a.val.fibreDomain S.first z.1 z.2
  enlarged : a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c
  hardRatios : ∀ j, frequency c (e.2.1 j) / z.1 ∈ Ioo (1/10 : ℝ) (15/100)
  hardBands : ∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
    frequency c (e.2.1 j) ∉ Body.low a.val.scale
  regularShape : hardShape (a := a.val) (shape e.2.1)
  recoil : ‖Body.momentum c e.2.1‖ < z.1 / 100
  fillingBand : ∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale
  admitted : Admitted (n := e.1.1) (h := a.val.hardCount) (l := e.2.2.1)
    (movingBands c a.val.scale) (Momenta a e)
  hardScalar : HardScalar (n := e.1.1) (h := a.val.hardCount) (l := e.2.2.1) (SpinString a e)
  digit : ∃ i : Fin (digits S m), PrivateMovingCell.fill S hm a e.2.2.1 i e.2.2.2.1 e.2.2.2.2 ≠ 0
  hard : ∃ q J i, PrivateCellHard.hard c a.val q J i (shape e.2.1) ≠ 0

private def complementProfile (i : Allowed (digits S m))
    (q : Shell a.val.hardCount × Occupation) : ℂ :=
  ((MovingHardGeometry.hardMeasure c a.val).halfDensity q.1 : ℂ) *
    MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i.1.1 q.2 *
    PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)

private def SupportData (z : Base) (e : Ordered a.val) : Prop :=
  a.val.fibreDomain S.first z.1 z.2 ∧ a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c ∧
    ∃ i : Allowed (digits S m), complementProfile S hm a i e.2 ≠ 0

private theorem measurable_complementProfile (i : Allowed (digits S m)) :
    Measurable (complementProfile S hm a i) :=
  ((Complex.continuous_ofReal.measurable.comp
    ((MovingHardGeometry.hardMeasure c a.val).measurableDensity.comp measurable_fst)).mul
      ((PrivateMovingCell.measurable S hm a i.1.1).comp measurable_snd)).mul
    ((PrivateCellHard.hard_measurable c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2).comp
      ((vacancyShape_measurable _).comp measurable_fst))

private theorem supportData_measurable :
    MeasurableSet {w : Base × Ordered a.val | SupportData S hm a w.1 w.2} := by
  refine ((measurable_domain a.val S.first).preimage measurable_fst).inter
    (((measurable_enlarged c a.val).preimage (measurable_fst.prodMk measurable_snd.fst)).inter ?_)
  change MeasurableSet {w : Base × Ordered a.val |
    ∃ i : Allowed (digits S m), complementProfile S hm a i w.2.2 ≠ 0}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_eq_fun ((measurable_complementProfile S hm a i).comp measurable_snd.snd)
      measurable_const).compl

private theorem frequency_separated {u : Cell} (hb : MovingFilling.Bands p u) {w : ℝ}
    (hw : w ∈ Body.filling u.scale ∪ primary u.scale ∪ secondary u.scale) :
    w ∉ Body.low u.scale ∪ Body.hardBand u.scale := by
  obtain ⟨hlf, hsf, hlp, _⟩ := boundaries p hb
  have hfh := (hb.fillingInterior.1.trans hb.fillingInterior.2).trans hb.fillingHard
  rcases hw with (hf | hp) | hs
  · rintro (hl | hh)
    · exact (hl.2.trans_lt (hlf.trans_le hf.1)).false
    · exact (hh.1.trans_le (hf.2.trans hb.fillingHard.le)).false
  · change w ∈ primary u.scale at hp
    rw [primary_eq hb.scale] at hp
    rintro (hl | hh)
    · exact (hl.2.trans_lt (hlp.trans hp.1)).false
    · exact (hh.1.trans (hp.2.trans (hb.primaryFilling.trans hfh))).false
  · obtain ⟨hsL, hsU⟩ := secondary_bounds.mp hs
    rintro (hl | hh)
    · exact (hl.2.trans_lt (hb.lowSecond.trans_le hsL)).false
    · exact (hh.1.trans_le (hsU.trans (hsf.trans hfh).le)).false

private theorem support_of_data {z : Base} {e : Ordered a.val}
    (h : SupportData S hm a z e) (hd : Body.energy c e.2.1 = z.1) :
    Support S hm a z e := by
  obtain ⟨hz, ht, i, hi⟩ := h
  let d : Fin (digits S m) := ⟨i.1.1, i.2.1⟩
  change (((MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 : ℂ) *
    PrivateMovingCell.fill S hm a e.2.2.1 d e.2.2.2.1 e.2.2.2.2 *
    PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape e.2.1)) ≠ 0 at hi
  have hD : (MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 ≠ 0 :=
    fun hD => left_ne_zero_of_mul (left_ne_zero_of_mul hi) (by rw [hD, Complex.ofReal_zero])
  have hf := right_ne_zero_of_mul (left_ne_zero_of_mul hi)
  have hh := right_ne_zero_of_mul hi
  obtain ⟨hshape, hratios, hrecoil⟩ := halfDensity_tests hD
  rw [hd] at hratios hrecoil
  have hlarge := PrivateMovingCell.large S hm a
  have hlegs (j : Fin a.val.hardCount) :=
    MovingCellGeometry.hardLeg_bands (S.large.trans hlarge) hz (hratios j)
  have hF (j : Fin e.2.2.1) : frequency c (e.2.2.2.1 j) ∉
      Body.low a.val.scale ∪ Body.hardBand a.val.scale := by
    have hr := (PrivateMovingCell.support S hm a hf).2.1
    exact frequency_separated (S.bands a.val hlarge) (hr.2.2.2.2.2.2.2 j)
  have ha := MovingBlockSymmetrization.admitted_append (band := movingBands c a.val.scale)
    e.1.2.1 e.2.1 e.2.2.2.1 (fun j => (ht.2.2.2.2.2.2 j).1) hlegs hF
  have hs := scalar_append (h := a.val.hardCount) e.1.2.2 e.2.2.2.2
  exact ⟨hz, ht, hratios, hlegs, hshape, hrecoil, hF, ha, hs, ⟨d, hf⟩, ⟨_, _, _, hh⟩⟩

private theorem localRead_supportData
    (v : MovingCellCoefficients.State a.val c S.first (digits S m)) :
    ∀ᵐ z : Base ∂volume,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        PrivateMovingCell.localRead S hm a z (MovingCellSections.curry x v z) e ≠ 0 →
          SupportData S hm a z e := by
  filter_upwards [MovingSectionSupport.curry_wave_support x v] with z htravel
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · let K := PrivateMovingCell.fibre S hm a hz
    let u := MovingCellSections.curry x v z
    have hr := MovingFibreSupport.read_support_of_basis x (positive S m) K u
      (travel := fun q => a.val.enlarged z.1 z.2 q.1 q.2.1 c)
      (profile := complementProfile S hm a)
      (fun i => by
        apply ae_occupation_iff.mpr
        intro q
        filter_upwards [htravel i q.1] with k hk hcut
        exact congrFun (hk fun h => hcut h.2.2) q.2)
      (fun i => PrivateCellHard.complementRead_raw (PrivateMovingCell.product S a) z.1 z.2
        (PrivateMovingCell.filling S hm a) (PrivateMovingCell.supported S hm a hz) i)
    have hs := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer u))
    filter_upwards [hr, hs] with e he hs hn
    rw [PrivateMovingCell.localRead, dite_eq_left hz] at hn
    change (a.val.phase b.b z.1 • K.read (K.transfer u)) e ≠ 0 at hn
    rw [hs, Pi.smul_apply] at hn
    exact ⟨hz, he (fun h => hn (by rw [h, smul_zero]))⟩
  · have hzero : PrivateMovingCell.localRead S hm a z (MovingCellSections.curry x v z) = 0 := by
      rw [PrivateMovingCell.localRead, dite_eq_right hz]
      rfl
    filter_upwards [Lp.coeFn_zero ℂ 2
      (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))]
      with e he hn
    rw [hzero] at hn
    exact (hn (by simpa only [Pi.zero_apply] using he)).elim

/-- The pulled-back graph read has the same support on the original ordered shell. -/
theorem graph_ordered_support (v : MovingCellCoefficients.State a.val c S.first (digits S m)) :
    ∀ᵐ e ∂shellMeasure a.val,
      (PrivateMovingBridge.bridge S hm a).read (MovingCellSections.curry x v) (physical c a.val e) ≠ 0 →
        Support S hm a (shellBase a c e) e := by
  let B := PrivateMovingBridge.bridge S hm a
  let u := MovingCellSections.curry x v
  have hg : ∀ᵐ ze ∂B.graphMeasure, B.read u ze ≠ 0 → SupportData S hm a ze.1 ze.2 := by
    apply B.ae_graph
    · refine ((measurableSet_eq_fun (Lp.stronglyMeasurable (B.read u)).measurable
          (measurable_const (a := (0 : ℂ)))).union
        (supportData_measurable S hm a)).congr ?_
      ext ze
      simp only [mem_union, mem_ofPred_eq]
      tauto
    · filter_upwards [B.slices u, localRead_supportData S hm a v] with z hz hsup
      filter_upwards [hz, hsup] with e he hs hn
      exact hs (he ▸ hn)
  filter_upwards [B.physicalLaw.quasiMeasurePreserving.ae hg] with e he hn
  exact support_of_data S hm a (he hn) rfl

/-- Reading a nonzero coefficient gives the original block layout and its
support, with the hard block in the scalar spin string. -/
theorem coefficient_support (v : MovingCellCoefficients.State a.val c S.first (digits S m))
    (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (PrivateMovingBridge.raw S hm a v n l) k σ ≠ 0 →
      ∃ (q : Shell n × Shell a.val.hardCount × Shell l) (t : Spins n) (f : Spins l),
        appendBlocks n a.val.hardCount l q = k ∧
        appendBlocks n a.val.hardCount l (t, (fun _ => sc), f) = σ ∧
        Support S hm a (shellBase a c (Pack a n l q t f)) (Pack a n l q t f) := by
  let ev := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map ev _ = volume at hmap
  rw [← hmap, ev.measurableEmbedding.ae_map_iff]
  have hs := ae_shell_iff.mp (graph_ordered_support S hm a v) n l
  filter_upwards [ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l => hs t f,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      PrivateMovingBridge.raw_ae S hm a v t f] with q hs he σ hne
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (PrivateMovingBridge.raw S hm a v n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) ≠ 0 at hne
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hne
  split at hne
  · rename_i hscalar
    exact ⟨q, s.1, s.2.2, rfl, by rw [← hscalar], hs s.1 s.2.2 (he s.1 s.2.2 ▸ hne)⟩
  · exact (hne rfl).elim

end QG.Scalar.Binding.PrivateMovingSupport
