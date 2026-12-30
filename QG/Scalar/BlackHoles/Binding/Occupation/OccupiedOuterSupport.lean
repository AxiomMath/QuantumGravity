import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport

/-! Ordered support of the physical read on the full outer travelling band. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedOuterSupport

open MovingFillingFamilies
open MovingFieldGenerators (Base Ordered localRead measurable_domain)
open MovingFieldBridge (bridge physical shellMeasure)
open MovingCellInternal (Allowed internal)
open MovingFibreSupport (complementProfile read_support_of_basis)
open MovingPhysicalSupport (Momenta SpinString)
open MovingCellApart (SelectedSide)
open MovingBlockSymmetrization (movingBands)
open private shellBase from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private halfDensity_tests selectedSide_of_hard scalar_append measurable_complementProfile
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private frequency_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

set_option maxHeartbeats 1800000

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

private theorem profile_support {first : ℕ} {e : Ordered a.val}
    (h10 : 10 ≤ a.val.scaleIndex)
    (hz : a.val.fibreDomain first (shellBase a c e).1 (shellBase a c e).2)
    {i : Allowed (N (rowCell a))} (hi : complementProfile F a c i e.2 ≠ 0) :
    (∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
      frequency c (e.2.1 j) ∉ Body.low a.val.scale) ∧
    (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
    e.2.2.1 = MovingFilling.size a.val ∧
    MovingMarkerFilling.fill F c a e.2.2.1 i.1.1 e.2.2.2.1 e.2.2.2.2 ≠ 0 ∧
    SelectedSide a.val (shape e.2.1) := by
  rcases e with ⟨⟨n,t,σ⟩,k,⟨l,f,ρ⟩⟩
  let d : Fin (N (rowCell a)) := ⟨i.1.1,i.2.1⟩
  change (((MovingHardGeometry.hardMeasure c a.val).halfDensity k : ℂ) *
    MovingMarkerFilling.fill F c a l d f ρ *
    MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape k)) ≠ 0 at hi
  have hD : (MovingHardGeometry.hardMeasure c a.val).halfDensity k ≠ 0 :=
    fun h => hi (by rw [h, Complex.ofReal_zero, zero_mul, zero_mul])
  obtain ⟨_, hratios, _⟩ := halfDensity_tests hD
  have hlegs (j : Fin a.val.hardCount) :=
    MovingCellGeometry.hardLeg_bands h10 hz (hratios j)
  have hf : MovingMarkerFilling.fill F c a l d f ρ ≠ 0 :=
    fun he => hi (by rw [he, mul_zero, zero_mul])
  have hs : SelectedSide a.val (shape k) :=
    selectedSide_of_hard fun he => hi (by rw [he, mul_zero])
  obtain ⟨_, hl, _⟩ := F.read_bin c ((MovingMarkerFilling.fill_nonzero_iff F c a l d f ρ).mp hf)
  refine ⟨hlegs, ?_, hl, hf, hs⟩
  subst l
  obtain ⟨ho, hn, hbin⟩ := F.bin_spec a d
  have hvol := MovingFilling.event_volume p c (F.bands (rowCell a)) F.constant_pos ho hn hbin
  rw [MovingMarkerFilling.fill_at_size F c] at hf
  obtain ⟨hfill, _⟩ := (MovingMarkerFilling.support ho hvol.1 hvol.2 f ρ).mp hf
  exact (MovingFilling.event_reads p c (F.bands (rowCell a)) hbin hfill).2.2

/-- At a physical base in the fibre domain, a nonzero complementary profile
has no low legs and has the prescribed filling count. -/
theorem complementProfile_support {first : ℕ} {e : Ordered a.val}
    (h10 : 10 ≤ a.val.scaleIndex)
    (hz : a.val.fibreDomain first (shellBase a c e).1 (shellBase a c e).2)
    (hprofile : ∃ i : Allowed (N (rowCell a)), complementProfile F a c i e.2 ≠ 0) :
    (∀ j, frequency c (e.2.1 j) ∉ Body.low a.val.scale) ∧
    (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale) ∧
    e.2.2.1 = MovingFilling.size a.val := by
  obtain ⟨i, hi⟩ := hprofile
  obtain ⟨hh, hf, hl, _, _⟩ := profile_support F a h10 hz hi
  exact ⟨fun j => (hh j).2, fun j hj => hf j (Or.inl hj), hl⟩

private def travel (c : Constants) (R : ℝ) (q : Occupation) : Prop :=
  ∀ j, outerBand R (frequency c (q.2.1 j))

private theorem travel_measurable (c : Constants) (R : ℝ) :
    MeasurableSet {q : Occupation | travel c R q} := by
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {q : Shell n × Spins n | ∀ j, outerBand R (frequency c (q.1 j))}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have hget : Measurable (fun k : Shell n => k j) :=
    measurable_pi_apply (X := fun _ : Fin n => Space3) j
  have hf : Measurable (fun q : Shell n × Spins n => frequency c (q.1 j)) :=
    (frequency_continuous c).measurable.comp (hget.comp measurable_fst)
  exact measurableSet_Icc.preimage hf

private def SupportData (c : Constants) (first : ℕ) (R : ℝ) (z : Base) (e : Ordered a.val) : Prop :=
  a.val.fibreDomain first z.1 z.2 ∧ travel c R e.1 ∧
    ∃ i : Allowed (N (rowCell a)), complementProfile F a c i e.2 ≠ 0

private theorem supportData_measurable (c : Constants) (first : ℕ) (R : ℝ) :
    MeasurableSet {ze : Base × Ordered a.val | SupportData F a c first R ze.1 ze.2} := by
  refine ((measurable_domain a.val first).preimage measurable_fst).inter
    (((travel_measurable c R).preimage measurable_snd.fst).inter ?_)
  change MeasurableSet {ze : Base × Ordered a.val |
    ∃ i : Allowed (N (rowCell a)), complementProfile F a c i ze.2.2 ≠ 0}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_eq_fun ((measurable_complementProfile F a c i).comp measurable_snd.snd)
      measurable_const).compl

private theorem cellEvent_of_profile {e : Ordered a.val}
    (ht : ∀ j, frequency c (e.1.2.1 j) ∈ Body.low a.val.scale)
    (hh : ∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
      frequency c (e.2.1 j) ∉ Body.low a.val.scale)
    (hf : ∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale)
    {i : Allowed (N (rowCell a))}
    (hi : MovingMarkerFilling.fill F c a e.2.2.1 i.1.1 e.2.2.2.1 e.2.2.2.2 ≠ 0)
    (hs : SelectedSide a.val (shape e.2.1)) :
    (Momenta a e, SpinString a e) ∈ MovingCellApart.cellEvent F c a _ := by
  rcases e with ⟨⟨n,t,σ⟩,k,⟨l,f,ρ⟩⟩
  let d : Fin (N (rowCell a)) := ⟨i.1.1,i.2.1⟩
  have ha := MovingBlockSymmetrization.admitted_append (band := movingBands c a.val.scale) t k f ht hh hf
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
  refine Set.mem_iUnion.mpr ⟨d, ?_⟩
  apply MovingCellApart.event_of_filling_ne_zero F c
    (k := Fin.append t (Fin.append k f)) (σ := Fin.append σ (Fin.append (fun _ => sc) ρ))
    hchart (ρ := ρ)
  · simpa only [hq] using hi
  · simpa only [hk] using hs

variable (x : Realized c) {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private theorem localRead_supportData {R : ℝ}
    (u : Lp (internal x.H (N (rowCell a))).E 2 (volume : Measure Base))
    (hu : ∀ᵐ z : Base ∂volume, ∀ i : Allowed (N (rowCell a)), ∀ n,
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) :
    ∀ᵐ z : Base ∂volume,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        localRead (first := first) x F a hN hmargin z (u z) e ≠ 0 →
          SupportData F a c first R z e := by
  filter_upwards [hu] with z hzu
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
    have ht (i : Allowed (N (rowCell a))) : ∀ᵐ q ∂occupationMeasure,
        ¬ travel c R q → x.F.wave q.1 (u z i) q.2.1 q.2.2 = 0 := by
      apply ae_occupation_iff.mpr
      intro q
      filter_upwards [hzu i q.1] with k hk hbad
      exact not_ne_iff.mp fun hn => hbad (hk q.2 hn)
    have hsup := read_support_of_basis x hN K (u z) ht
      (profile := complementProfile F a c)
      (fun i => MovingComplement.complementRead_raw (MovingCellSections.product x hN) z.1 z.2
        (MovingPhysicalFibre.filling x F a) (MovingPhysicalFibre.supported F a hz hmargin) i)
    have hs := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (u z)))
    filter_upwards [hsup, hs] with e he hm hn
    rw [localRead, dite_eq_left hz] at hn
    change (a.val.phase b.b z.1 • K.read (K.transfer (u z))) e ≠ 0 at hn
    rw [hm, Pi.smul_apply] at hn
    have hne : K.read (K.transfer (u z)) e ≠ 0 := fun he => hn (by rw [he, smul_zero])
    exact ⟨hz, he hne⟩
  · have hzero : localRead (first := first) x F a hN hmargin z (u z) = 0 := by
      rw [localRead, dite_eq_right hz]
      rfl
    filter_upwards [Lp.coeFn_zero ℂ 2
      (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))]
      with e he hn
    rw [hzero] at hn
    exact (hn (by simpa only [Pi.zero_apply] using he)).elim

/-- A nonzero ordered graph read of a wide travelling section retains the
physical hard and filling bands, the filling count, and the signed cell event. -/
theorem graph_ordered_support {R : ℝ} (h10 : 10 ≤ a.val.scaleIndex)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)
    (u : Lp (internal x.H (N (rowCell a))).E 2 (volume : Measure Base))
    (hu : ∀ᵐ z : Base ∂volume, ∀ i : Allowed (N (rowCell a)), ∀ n,
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) :
    ∀ᵐ e ∂shellMeasure a.val,
      (bridge (first := first) x F a hN hmargin).read u (physical c a.val e) ≠ 0 →
      (∀ j, outerBand R (frequency c (e.1.2.1 j))) ∧
      (∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
        frequency c (e.2.1 j) ∉ Body.low a.val.scale) ∧
      (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
      e.2.2.1 = MovingFilling.size a.val ∧
      (Momenta a e, SpinString a e) ∈ MovingCellApart.cellEvent F c a _ := by
  let B := bridge (first := first) x F a hN hmargin
  have hg : ∀ᵐ ze ∂B.graphMeasure, B.read u ze ≠ 0 → SupportData F a c first R ze.1 ze.2 := by
    apply B.ae_graph
    · refine ((measurableSet_eq_fun (Lp.stronglyMeasurable (B.read u)).measurable
          (measurable_const (a := (0 : ℂ)))).union
        (supportData_measurable F a c first R)).congr ?_
      ext ze
      simp only [mem_union, mem_ofPred_eq]
      tauto
    · filter_upwards [B.slices u, localRead_supportData F a x hN hmargin u hu] with z hz hsup
      filter_upwards [hz, hsup] with e he hs hn
      exact hs (he ▸ hn)
  filter_upwards [B.physicalLaw.quasiMeasurePreserving.ae hg] with e he hn
  obtain ⟨hz, ht, i, hi⟩ := he hn
  obtain ⟨hh, hf, hl, hi', hs⟩ := profile_support F a h10 hz hi
  exact ⟨ht, hh, hf, hl, cellEvent_of_profile F a (fun j => hlow _ (ht j)) hh hf hi' hs⟩

end QG.Scalar.Binding.OccupiedOuterSupport
