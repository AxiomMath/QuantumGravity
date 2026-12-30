import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldGenerators
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellApart
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

/-! Ordered support of the canonical physical moving read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingPhysicalSupport

set_option maxHeartbeats 1000000

open MovingFillingFamilies MovingFieldGenerators
open MovingCellApart (SelectedSide)
open MovingBlockSymmetrization (Admitted HardScalar movingBands)
open MovingCellInternal (Allowed)

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

abbrev Momenta (e : Ordered a.val) : Shell (e.1.1 + (a.val.hardCount + e.2.2.1)) :=
  Fin.append e.1.2.1 (Fin.append e.2.1 e.2.2.2.1)

abbrev SpinString (e : Ordered a.val) : Spins (e.1.1 + (a.val.hardCount + e.2.2.1)) :=
  Fin.append e.1.2.2 (Fin.append (fun _ => sc) e.2.2.2.2)

/-- Support at a nonzero ordered read, including the digit and the signed cell
chart on the appended shell. -/
structure Support (c : Constants) (first : ℕ) (z : MovingFieldGenerators.Base) (e : Ordered a.val) : Prop where
  domain : a.val.fibreDomain first z.1 z.2
  enlarged : a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c
  hardRatios : ∀ j, frequency c (e.2.1 j) / z.1 ∈ Ioo (1/10 : ℝ) (15/100)
  hardBands : ∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
    frequency c (e.2.1 j) ∉ Body.low a.val.scale
  regularShape : hardShape (a := a.val) (shape e.2.1)
  recoil : ‖Body.momentum c e.2.1‖ < z.1 / 100
  fillingBand : ∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale
  fillingScalar : ∀ j, e.2.2.2.2 j = sc
  side : SelectedSide a.val (shape e.2.1)
  admitted : Admitted (n := e.1.1) (h := a.val.hardCount) (l := e.2.2.1)
    (movingBands c a.val.scale) (Momenta a e)
  hardScalar : HardScalar (n := e.1.1) (h := a.val.hardCount) (l := e.2.2.1) (SpinString a e)
  digit : ∃ i : Fin (N (rowCell a)),
    MovingMarkerFilling.fill F c a e.2.2.1 i e.2.2.2.1 e.2.2.2.2 ≠ 0 ∧
    (∃ h : e.2.2.1 = MovingFilling.size a.val,
      (h ▸ e.2.2.2.1) ∈ MovingFilling.event c a.val C τ (F.bin a i)) ∧
    Body.bandSum c e.2.2.2.1 (Body.filling a.val.scale) ∈ F.bin a i ∧
    (Momenta a e, SpinString a e) ∈ MovingCellApart.event F c a i _

theorem Support.cellEvent {first : ℕ} {z : MovingFieldGenerators.Base} {e : Ordered a.val}
    (h : Support F a c first z e) :
    (Momenta a e, SpinString a e) ∈ MovingCellApart.cellEvent F c a _ := by
  obtain ⟨i, _, _, _, hi⟩ := h.digit
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

private theorem sign_of_packed {r : ℕ} (hr : r + 2 = 8 ∨ r + 2 = 9) (h4 : 4 ≤ r + 2)
    {s : Bool} {q J i : ℕ} {y : Shell (r + 2)}
    (hy : (HardCellFamily.packed c hr (MovingHardQuotient.bands hr)).weights.signedBands.hard
      s q J i y ≠ 0) : MovingCellApart.HasSide h4 s y := by
  have hs := (HardCellFamily.packed c hr (MovingHardQuotient.bands hr)).weights.hard_mem_side hy
  cases s <;> exact hs.1.2

private theorem selectedSide_of_hard {u : Cell} {q J i : ℕ} {y : Shell u.hardCount}
    (hy : MovingComplement.hard c u q J i y ≠ 0) : SelectedSide u y := by
  rcases u with ⟨j, s, parity, k⟩
  cases parity
  · exact sign_of_packed (c := c) (r := 7) (s := s) (Or.inr rfl) (by decide) hy
  · exact sign_of_packed (c := c) (r := 6) (s := s) (Or.inl rfl) (by decide) hy

open private index label appendBlocks_at
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

private theorem scalar_append {n h l : ℕ} (t : Spins n) (f : Spins l) :
    HardScalar (n := n) (h := h) (l := l) (Fin.append t (Fin.append (fun _ => sc) f)) := by
  intro j hj
  obtain ⟨i, rfl⟩ := (index n h l).surjective j
  change label ((index n h l).symm (index n h l i)) = .hard at hj
  rw [Equiv.symm_apply_apply] at hj
  rcases i with i | (i | i)
  · cases hj
  · exact appendBlocks_at (t, (fun _ => sc : Spins h), f) (.inr (.inl i))
  · cases hj

private theorem support_of_profile {first : ℕ} {z : MovingFieldGenerators.Base} {e : Ordered a.val}
    (hz : a.val.fibreDomain first z.1 z.2)
    (h10 : 10 ≤ a.val.scaleIndex)
    (ht : a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c)
    (hshape : hardShape (a := a.val) (shape e.2.1))
    (hratios : ∀ j, frequency c (e.2.1 j) / z.1 ∈ Ioo (1/10 : ℝ) (15/100))
    (hrecoil : ‖Body.momentum c e.2.1‖ < z.1 / 100)
    {i : Allowed (N (rowCell a))}
    (hi : MovingFibreSupport.complementProfile F a c i e.2 ≠ 0) :
    Support F a c first z e := by
  rcases e with ⟨⟨n, t, σ⟩, k, ⟨l, f, ρ⟩⟩
  let d : Fin (N (rowCell a)) := ⟨i.1.1, i.2.1⟩
  change (((MovingHardGeometry.hardMeasure c a.val).halfDensity k : ℂ) *
    MovingMarkerFilling.fill F c a l d f ρ *
    MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape k)) ≠ 0 at hi
  have hf : MovingMarkerFilling.fill F c a l d f ρ ≠ 0 := fun he => hi (by rw [he, mul_zero, zero_mul])
  have hs : SelectedSide a.val (shape k) :=
    selectedSide_of_hard fun he => hi (by rw [he, mul_zero])
  obtain ⟨_, hl, _⟩ := F.read_bin c ((MovingMarkerFilling.fill_nonzero_iff F c a l d f ρ).mp hf)
  subst l
  obtain ⟨ho, hn, hbin⟩ := F.bin_spec a d
  have hvol := MovingFilling.event_volume p c (F.bands (rowCell a)) F.constant_pos ho hn hbin
  have hf' := hf
  rw [MovingMarkerFilling.fill_at_size F c] at hf'
  obtain ⟨hfill, hscalar⟩ := (MovingMarkerFilling.support ho hvol.1 hvol.2 f ρ).mp hf'
  obtain ⟨_, henergy, hfillBand⟩ := MovingFilling.event_reads p c (F.bands (rowCell a)) hbin hfill
  have hlegs := fun j => MovingCellGeometry.hardLeg_bands h10 hz (hratios j)
  have ha := MovingBlockSymmetrization.admitted_append (band := movingBands c a.val.scale)
    t k f (fun j => (ht.2.2.2.2.2.2 j).1) hlegs hfillBand
  have hsc := scalar_append (h := a.val.hardCount) σ ρ
  have hchart := MovingCellApart.chart_of_admitted (π := Equiv.refl _) ha hsc
  have hk : MovingCellApart.hardTuple (MovingCellApart.permutedPartition (Equiv.refl _))
      (Fin.append t (Fin.append k f)) = k := by
    rw [MovingCellApart.permutedPartition_hard]
    simp
  have hq : MovingCellApart.fillingTuple (MovingCellApart.permutedPartition (Equiv.refl _))
      (Fin.append t (Fin.append k f)) = f := by
    rw [MovingCellApart.permutedPartition_filling]
    simp
  refine ⟨hz, ht, hratios, hlegs, hshape, hrecoil, hfillBand, ?_, hs, ha, hsc, ?_⟩
  · simp [hscalar, vacancyScalarSpin]
  · refine ⟨d, hf, ⟨rfl, hfill⟩, henergy, ?_⟩
    apply MovingCellApart.event_of_filling_ne_zero F c
      (k := Fin.append t (Fin.append k f)) (σ := Fin.append σ (Fin.append (fun _ => sc) ρ))
      hchart (ρ := ρ)
    · simpa only [hq] using hf
    · simpa only [hk] using hs

/-- The travelling cut and one nonzero complementary profile form a
measurable condition on the full base and ordered occupation. -/
def SupportData (c : Constants) (first : ℕ) (z : MovingFieldGenerators.Base)
    (e : Ordered a.val) : Prop :=
  a.val.fibreDomain first z.1 z.2 ∧ a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c ∧
    ∃ i : Allowed (N (rowCell a)), MovingFibreSupport.complementProfile F a c i e.2 ≠ 0

private theorem measurable_occupation_energy (c : Constants) :
    Measurable fun q : Occupation => Body.energy c q.2.1 := by
  rw [measurable_iff_comap_le]
  change _ ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
  refine le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp ((measurable_fst.comp (vacancyTotals_measurable c n)).comp measurable_fst)

open private frequency_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

private theorem measurable_occupation_legCut (c : Constants) (a : Cell) :
    MeasurableSet {q : Occupation | (q.1 : ℝ) ≤ (r a.dyad)^3 ∧
      ∀ j, frequency c (q.2.1 j) ∈ Body.low a.scale ∧
        r a.dyad * frequency c (q.2.1 j) ∈ plateau (r a.dyad) 16} := by
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {q : Shell n × Spins n | (n : ℝ) ≤ (r a.dyad)^3 ∧
    ∀ j, frequency c (q.1 j) ∈ Body.low a.scale ∧
      r a.dyad * frequency c (q.1 j) ∈ plateau (r a.dyad) 16}
  by_cases hn : (n : ℝ) ≤ (r a.dyad)^3
  · simp only [hn, true_and, ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    have hget : Measurable (fun q : Shell n => q j) :=
      measurable_pi_apply (X := fun _ : Fin n => Space3) j
    have hf : Measurable (fun q : Shell n × Spins n => frequency c (q.1 j)) :=
      (frequency_continuous c).measurable.comp (hget.comp measurable_fst)
    have hlow : MeasurableSet (Body.low a.scale) := measurableSet_Ioc
    have hp : MeasurableSet (plateau (r a.dyad) 16) := measurableSet_Icc
    exact (hlow.preimage hf).inter (hp.preimage (hf.const_mul (r a.dyad)))
  · simp [hn]

private theorem measurable_enlarged (c : Constants) (a : Cell) :
    MeasurableSet {w : MovingFieldGenerators.Base × Occupation |
      a.enlarged w.1.1 w.1.2 w.2.1 w.2.2.1 c} := by
  have hd : Measurable (fun w : MovingFieldGenerators.Base × Occupation => w.1.1) :=
    measurable_fst.fst
  have hP : Measurable (fun w : MovingFieldGenerators.Base × Occupation => w.1.2) :=
    measurable_fst.snd
  have ht : Measurable (fun w : MovingFieldGenerators.Base × Occupation => Body.momentum c w.2.2.1) :=
    (HardFibreProduct.measurable_remainderMomentum c).comp measurable_snd
  exact (measurableSet_Ioo.preimage hd).inter
    ((measurableSet_le (hd.sub_const a.mid).abs measurable_const).inter
      ((measurableSet_le (hP.add ht).norm measurable_const).inter
        ((measurableSet_le ht.norm measurable_const).inter
          ((measurableSet_le ((measurable_occupation_energy c).comp measurable_snd) measurable_const).inter
            ((measurable_occupation_legCut c a).preimage measurable_snd)))))

open private measurable_fillingWave from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldGenerators

private theorem measurable_complementProfile (c : Constants) (i : Allowed (N (rowCell a))) :
    Measurable (MovingFibreSupport.complementProfile F a c i) :=
  (Complex.continuous_ofReal.measurable.comp
    ((MovingHardGeometry.hardMeasure c a.val).measurableDensity.comp measurable_fst)).mul
    ((measurable_fillingWave F a i.1.1).comp measurable_snd) |>.mul
      ((MovingComplement.hard_measurable c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2).comp
        ((vacancyShape_measurable _).comp measurable_fst))

theorem supportData_measurable (c : Constants) (first : ℕ) :
    MeasurableSet {w : MovingFieldGenerators.Base × Ordered a.val |
      SupportData F a c first w.1 w.2} := by
  refine ((measurable_domain a.val first).preimage measurable_fst).inter
    (((measurable_enlarged c a.val).preimage (measurable_fst.prodMk measurable_snd.fst)).inter ?_)
  change MeasurableSet {w : MovingFieldGenerators.Base × Ordered a.val |
    ∃ i : Allowed (N (rowCell a)), MovingFibreSupport.complementProfile F a c i w.2.2 ≠ 0}
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  exact (measurableSet_eq_fun ((measurable_complementProfile F a c i).comp measurable_snd.snd)
    measurable_const).compl

open private HardFibreDensity.Patch.hardCut from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

private theorem halfDensity_tests {u : Cell} {k : Shell u.hardCount}
    (h : (MovingHardGeometry.hardMeasure c u).halfDensity k ≠ 0) :
    hardShape (a := u) (shape k) ∧
      (∀ j, frequency c (k j) / Body.energy c k ∈ Ioo (1/10 : ℝ) (15/100)) ∧
      ‖Body.momentum c k‖ < Body.energy c k / 100 := by
  have tests {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9) {k : Shell (n + 1)}
      (h : (MovingHardGeometry.densityPatch c hn).halfDensity k ≠ 0) :
      shape k ∈ MovingHardGeometry.patch (n + 1) ∧
        (∀ j, frequency c (k j) / Body.energy c k ∈ Ioo (1/10 : ℝ) (15/100)) ∧
        ‖Body.momentum c k‖ < Body.energy c k / 100 := by
    let H := MovingHardGeometry.densityPatch c hn
    have hc : k ∈ HardFibreDensity.Patch.hardCut H := by
      by_contra hn
      exact h (indicator_of_notMem hn _)
    exact ⟨hc.1, H.legs k hc.1 hc.2, hc.2⟩
  rcases u with ⟨j, s, parity, f⟩
  cases parity
  · obtain ⟨hq, hl, hc⟩ := tests (n := 8) (Or.inr rfl) h
    exact ⟨MovingHardGeometry.patch_hardShape hq, hl, hc⟩
  · obtain ⟨hq, hl, hc⟩ := tests (n := 7) (Or.inl rfl) h
    exact ⟨MovingHardGeometry.patch_hardShape hq, hl, hc⟩

/-- The measurable condition gives the full support packet at the actual
hard energy. On the physical graph this equality holds by definition. -/
theorem SupportData.support {first : ℕ} {z : MovingFieldGenerators.Base} {e : Ordered a.val}
    (h : SupportData F a c first z e) (h10 : 10 ≤ a.val.scaleIndex)
    (hd : Body.energy c e.2.1 = z.1) : Support F a c first z e := by
  obtain ⟨hz, ht, i, hi⟩ := h
  have hD : (MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 ≠ 0 := by
    intro hD
    apply hi
    simp [MovingFibreSupport.complementProfile, hD]
  obtain ⟨hs, hr, hc⟩ := halfDensity_tests hD
  rw [hd] at hr hc
  exact support_of_profile F a hz h10 ht hs hr hc hi

variable (x : Realized c) {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

/-- The phase-weighted local read of the curried section has measurable
support data on almost every physical fibre. -/
theorem localRead_supportData
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    ∀ᵐ z : MovingFieldGenerators.Base ∂volume,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        localRead (first := first) x F a hN hmargin z (MovingCellSections.curry x v z) e ≠ 0 →
          SupportData F a c first z e := by
  filter_upwards [MovingFibreSupport.curry_read_support x F a hN hmargin v] with z hz₀
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
    have hs := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (MovingCellSections.curry x v z)))
    filter_upwards [hz₀ hz, hs] with e he₀ he₁ hn
    rw [localRead, dite_eq_left hz] at hn
    change (a.val.phase b.b z.1 • K.read (K.transfer (MovingCellSections.curry x v z))) e ≠ 0 at hn
    rw [he₁, Pi.smul_apply] at hn
    have hne : K.read (K.transfer (MovingCellSections.curry x v z)) e ≠ 0 :=
      fun he => hn (by rw [he, smul_zero])
    exact ⟨hz, he₀ hne⟩
  · have hzero : localRead (first := first) x F a hN hmargin z (MovingCellSections.curry x v z) = 0 := by
      rw [localRead, dite_eq_right hz]
      rfl
    filter_upwards [Lp.coeFn_zero ℂ 2
      (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))]
      with e he hn
    rw [hzero] at hn
    exact (hn (by simpa only [Pi.zero_apply] using he)).elim

open private recoiling_energy from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement

private theorem ae_hard_energy (c : Constants) (u : Cell) (d : ℝ) (P : Space3) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c u).recoiling d P, Body.energy c q.1 = d := by
  rcases u with ⟨j, s, parity, f⟩
  cases parity
  · exact recoiling_energy c (m := 7) (Or.inr rfl) d P
  · exact recoiling_energy c (m := 6) (Or.inl rfl) d P

/-- Almost-everywhere full support of the local read in the physical
recoiling fibre law. -/
theorem localRead_support (h10 : 10 ≤ a.val.scaleIndex)
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    ∀ᵐ z : MovingFieldGenerators.Base ∂volume,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        localRead (first := first) x F a hN hmargin z (MovingCellSections.curry x v z) e ≠ 0 →
          Support F a c first z e := by
  filter_upwards [localRead_supportData F a x hN hmargin v] with z hz
  filter_upwards [hz, Measure.quasiMeasurePreserving_snd.ae (ae_hard_energy c a.val z.1 z.2)]
    with e he hd hn
  exact (he hn).support F a h10 hd

end QG.Scalar.Binding.MovingPhysicalSupport
