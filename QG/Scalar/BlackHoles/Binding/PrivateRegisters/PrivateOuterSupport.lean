import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterSupport
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBaseCutEvents

/-! Ordered outer-band support for arbitrary input sections of the variable-digit bridge. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateOuterSupport

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered measurable_domain)
open MovingFieldBridge (physical shellMeasure)
open MovingCellInternal (Allowed internal)
open PrivateSchedule (Schedule digits positive)
open private travel travel_measurable from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterSupport
open private complementProfile measurable_complementProfile frequency_separated
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private halfDensity_tests from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
open private primary secondary primary_eq secondary_bounds boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private scale_ge_one from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance

set_option maxHeartbeats 1800000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private def SupportData (R : ℝ) (z : Base) (e : Ordered a.val) : Prop :=
  a.val.fibreDomain S.first z.1 z.2 ∧ travel c R e.1 ∧
    ∃ i : Allowed (digits S m), complementProfile S hm a i e.2 ≠ 0

private theorem supportData_measurable (R : ℝ) :
    MeasurableSet {ze : Base × Ordered a.val | SupportData S hm a R ze.1 ze.2} := by
  refine ((measurable_domain a.val S.first).preimage measurable_fst).inter
    (((travel_measurable c R).preimage measurable_snd.fst).inter ?_)
  change MeasurableSet {ze : Base × Ordered a.val |
    ∃ i : Allowed (digits S m), complementProfile S hm a i ze.2.2 ≠ 0}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_eq_fun ((measurable_complementProfile S hm a i).comp measurable_snd.snd)
      measurable_const).compl

include hm in
private theorem filling_frequency_le_one
    {w : ℝ} (hw : w ∈ Body.filling a.val.scale ∪ primary a.val.scale ∪ secondary a.val.scale) :
    w ≤ 1 := by
  have hlarge := PrivateMovingCell.large S hm a
  have hindex := S.large.trans hlarge
  have hscale : 1 ≤ a.val.scale := scale_ge_one (by omega)
  have hb := S.bands a.val hlarge
  have hcap : a.val.scale ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  rcases hw with (hf | hp) | hs
  · exact hf.2.trans hcap
  · rw [primary_eq hb.scale] at hp
    exact hp.2.le.trans (hb.primaryFilling.le.trans (hb.fillingInterior.1.le.trans
      (hb.fillingInterior.2.le.trans hcap)))
  · exact (secondary_bounds.mp hs).2.trans ((boundaries p hb).2.1.le.trans
      (hb.fillingInterior.1.le.trans (hb.fillingInterior.2.le.trans hcap)))

private theorem localRead_supportData {R : ℝ}
    (u : Lp (internal x.H (digits S m)).E 2 (volume : Measure Base))
    (hu : ∀ᵐ z : Base ∂volume, ∀ i : Allowed (digits S m), ∀ n,
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) :
    ∀ᵐ z : Base ∂volume,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        PrivateMovingCell.localRead S hm a z (u z) e ≠ 0 → SupportData S hm a R z e := by
  filter_upwards [hu] with z hzu
  by_cases hz : a.val.fibreDomain S.first z.1 z.2
  · let K := PrivateMovingCell.fibre S hm a hz
    have ht (i : Allowed (digits S m)) : ∀ᵐ q ∂occupationMeasure,
        ¬ travel c R q → x.F.wave q.1 (u z i) q.2.1 q.2.2 = 0 := by
      apply ae_occupation_iff.mpr
      intro q
      filter_upwards [hzu i q.1] with k hk hbad
      exact not_ne_iff.mp fun hn => hbad (hk q.2 hn)
    have hsup := MovingFibreSupport.read_support_of_basis x (positive S m) K (u z) ht
      (profile := complementProfile S hm a)
      (fun i => PrivateCellHard.complementRead_raw (PrivateMovingCell.product S a) z.1 z.2
        (PrivateMovingCell.filling S hm a) (PrivateMovingCell.supported S hm a hz) i)
    have hs := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (u z)))
    filter_upwards [hsup, hs] with e he hm' hn
    rw [PrivateMovingCell.localRead, dite_eq_left hz] at hn
    change (a.val.phase b.b z.1 • K.read (K.transfer (u z))) e ≠ 0 at hn
    rw [hm', Pi.smul_apply] at hn
    exact ⟨hz, he (fun h => hn (by rw [h, smul_zero]))⟩
  · have hzero : PrivateMovingCell.localRead S hm a z (u z) = 0 := by
      rw [PrivateMovingCell.localRead, dite_eq_right hz]
      rfl
    filter_upwards [Lp.coeFn_zero ℂ 2
      (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))]
      with e he hn
    rw [hzero] at hn
    exact (hn (by simpa only [Pi.zero_apply] using he)).elim

/-- A nonzero ordered read of an outer-band input retains the travelling band,
keeps the hard and filling legs in their respective bands, and has a nonzero hard profile. -/
theorem graph_ordered_support {R : ℝ}
    (u : Lp (internal x.H (digits S m)).E 2 (volume : Measure Base))
    (hu : ∀ᵐ z : Base ∂volume, ∀ i : Allowed (digits S m), ∀ n,
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) :
    ∀ᵐ e ∂shellMeasure a.val,
      (PrivateMovingBridge.bridge S hm a).read u (physical c a.val e) ≠ 0 →
      (∀ j, outerBand R (frequency c (e.1.2.1 j))) ∧
      (∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale ∧
        frequency c (e.2.1 j) ∉ Body.low a.val.scale) ∧
      (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
      (∀ j, frequency c (e.2.2.2.1 j) ≤ 1) ∧
      (∃ q J i, PrivateCellHard.hard c a.val q J i (shape e.2.1) ≠ 0) := by
  let B := PrivateMovingBridge.bridge S hm a
  have hg : ∀ᵐ ze ∂B.graphMeasure, B.read u ze ≠ 0 → SupportData S hm a R ze.1 ze.2 := by
    apply B.ae_graph
    · refine ((measurableSet_eq_fun (Lp.stronglyMeasurable (B.read u)).measurable
          (measurable_const (a := (0 : ℂ)))).union
        (supportData_measurable S hm a R)).congr ?_
      ext ze
      simp only [mem_union, mem_ofPred_eq]
      tauto
    · filter_upwards [B.slices u, localRead_supportData S hm a u hu] with z hz hsup
      filter_upwards [hz, hsup] with e he hs hn
      exact hs (he ▸ hn)
  filter_upwards [B.physicalLaw.quasiMeasurePreserving.ae hg] with e he hn
  obtain ⟨hz, ht, i, hi⟩ := he hn
  let d : Fin (digits S m) := ⟨i.1.1, i.2.1⟩
  change (((MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 : ℂ) *
    PrivateMovingCell.fill S hm a e.2.2.1 d e.2.2.2.1 e.2.2.2.2 *
    PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape e.2.1)) ≠ 0 at hi
  have hD : (MovingHardGeometry.hardMeasure c a.val).halfDensity e.2.1 ≠ 0 :=
    fun hD => left_ne_zero_of_mul (left_ne_zero_of_mul hi) (by rw [hD, Complex.ofReal_zero])
  have hf := right_ne_zero_of_mul (left_ne_zero_of_mul hi)
  obtain ⟨_, hratios, _⟩ := halfDensity_tests hD
  have hlarge := PrivateMovingCell.large S hm a
  have hlegs (j : Fin a.val.hardCount) :=
    MovingCellGeometry.hardLeg_bands (S.large.trans hlarge) hz (hratios j)
  have hfilling := (PrivateMovingCell.support S hm a hf).2.1.2.2.2.2.2.2.2
  exact ⟨ht, hlegs, fun j => frequency_separated (S.bands a.val hlarge) (hfilling j),
    fun j => filling_frequency_le_one S hm a (hfilling j), ⟨_, _, _, right_ne_zero_of_mul hi⟩⟩

end QG.Scalar.Binding.PrivateOuterSupport
