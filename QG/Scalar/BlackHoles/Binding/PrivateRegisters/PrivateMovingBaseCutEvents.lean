import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBaseCut

/-! Energy and momentum events that read the base of a marked moving cell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.PrivateMovingBaseCut

open MovingCellCoefficients (State)
open MovingFieldGenerators (Base Ordered)
open MovingFillingFamilies (ActiveCell)
open MovingFieldBridge (physical)
open MovingPhysicalSupport (Momenta SpinString)
open MovingBlockSymmetrization (AdmissibleOccupations attachOccupations movingBands movingBands_disjoint)
open PrivateSchedule (Schedule digits)
open PrivateMovingSupport (Support)
open OccupiedBaseCut (input)
open private bandSum_perm primary_eq secondary_bounds boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private bandSum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow
open private bandSum_eq_energy bandSum_eq_zero from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private scale_ge_one from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance

set_option maxHeartbeats 1800000

private def hardBandObservable (c : Constants) (a : Cell) : QG.Boson.ShellObservable ℝ where
  value _ k := Body.bandSum c k (Body.hardBand a.scale)
  measurable _ := RowTablePrice.measurable_bandSum c measurableSet_Ioo
  perm _ π k := bandSum_perm c k _ π

/-- The spectral resolution of the sum of the leg energies in the actual hard band. -/
def hardBandSpectrum {c : Constants} (x : Realized c) (a : Cell) :=
  (hardBandObservable c a).spectral (RowTableSpectrum.sectors x)

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private theorem hardBand_eq_energy {e : Ordered a.val}
    (hs : Support S hm a (physical c a.val e).1 e) :
    Body.bandSum c (Momenta a e) (Body.hardBand a.val.scale) = Body.energy c e.2.1 := by
  let I := Body.hardBand a.val.scale
  have hsep := MovingCellGeometry.hardBand_disjoint_low (a := a.val)
    (S.large.trans (PrivateMovingCell.large S hm a))
  have ht (j : Fin e.1.1) : frequency c (e.1.2.1 j) ∉ I :=
    fun hj => Set.disjoint_left.mp hsep hj (hs.enlarged.2.2.2.2.2.2 j).1
  have hf (j : Fin e.2.2.1) : frequency c (e.2.2.2.1 j) ∉ I :=
    fun hj => hs.fillingBand j (Or.inr hj)
  change Body.bandSum c (Fin.append e.1.2.1 (Fin.append e.2.1 e.2.2.2.1)) I = _
  rw [bandSum_append, bandSum_append, bandSum_eq_zero _ _ ht,
    bandSum_eq_energy _ _ (fun j => (hs.hardBands j).1), bandSum_eq_zero _ _ hf,
    add_zero, zero_add]

/-- Cutting the base energy is the same as projecting onto that event for the
sum of the whole-shell energies in the hard band. -/
theorem hard_band_cut {U : Set ℝ} (hU : MeasurableSet U)
    (v : State a.val c S.first (digits S m))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale)
      (PrivateMovingBridge.raw S hm a (input (measurable_fst hU) v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      (hardBandSpectrum x a.val).P U (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  refine attach_cut S hm a (measurable_fst hU) ((hardBandSpectrum x a.val).P U)
    (fun _ k _ => Body.bandSum c k (Body.hardBand a.val.scale) ∈ U) ?_ ?_ ?_ v hg hg'
  · intro d k σ π
    rw [bandSum_perm]
  · intro w d
    filter_upwards [(hardBandObservable c a.val).spectral_event (RowTableSpectrum.sectors x) U hU d w]
      with k hk σ
    change x.F.wave d ((hardBandSpectrum x a.val).P U w) k =
      (if Body.bandSum c k (Body.hardBand a.val.scale) ∈ U then x.F.wave d w k else 0) at hk
    rw [hk]
    split_ifs <;> rfl
  · dsimp only [BranchLink]
    intro n l q t f hs
    let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
    change (Body.bandSum c (Momenta a e) (Body.hardBand a.val.scale) ∈ U ↔
      Body.energy c e.2.1 ∈ U)
    rw [hardBand_eq_energy S hm a hs]

private theorem filling_frequency_le_one {e : Ordered a.val}
    (hs : Support S hm a (physical c a.val e).1 e) (hscale : 1 ≤ a.val.scale) (j : Fin e.2.2.1) :
    frequency c (e.2.2.2.1 j) ≤ 1 := by
  obtain ⟨i, hi⟩ := hs.digit
  have h := (PrivateMovingCell.support S hm a hi).2.1.2.2.2.2.2.2.2 j
  have hb := S.bands a.val (PrivateMovingCell.large S hm a)
  have hcap : a.val.scale ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  rcases h with (hf | hp) | ht
  · exact hf.2.trans hcap
  · rw [primary_eq hb.scale] at hp
    exact hp.2.le.trans (hb.primaryFilling.le.trans (hb.fillingInterior.1.le.trans
      (hb.fillingInterior.2.le.trans hcap)))
  · exact (secondary_bounds.mp ht).2.trans ((boundaries p hb).2.1.le.trans
      (hb.fillingInterior.1.le.trans (hb.fillingInterior.2.le.trans hcap)))

theorem sectorCharge_eq_hard_energy {edge R : ℝ} {e : Ordered a.val}
    (hs : Support S hm a (physical c a.val e).1 e)
    (hr : OccupiedSeparation.Ready edge R) (hEdge : 1 ≤ edge) (hactive : active R a.val.dyad) :
    sectorCharge c 1 edge true _ (Momenta a e) (SpinString a e) = Body.energy c e.2.1 := by
  obtain ⟨_, _, hhardEdge, hindex⟩ := hr a.val hactive a.property.2
  have hscale : 1 ≤ a.val.scale := scale_ge_one (by omega)
  have hcap : a.val.scale ^ (-3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  have htravel (i : Fin e.1.1) : ¬ edge < frequency c (e.1.2.1 i) :=
    not_lt_of_ge ((hs.enlarged.2.2.2.2.2.2 i).1.2.trans (hcap.trans hEdge))
  have hhard (i : Fin a.val.hardCount) : edge < frequency c (e.2.1 i) :=
    lt_trans hhardEdge (hs.hardBands i).1.1
  have hfilling (i : Fin e.2.2.1) : ¬ edge < frequency c (e.2.2.2.1 i) :=
    not_lt_of_ge ((filling_frequency_le_one S hm a hs hscale i).trans hEdge)
  simp [sectorCharge, Body.energy, Fin.sum_univ_add, htravel, hhard, hfilling]

/-- Above the occupied edge, the scalar-charge projection intertwines the
energy cut on the supported marked row. -/
theorem hard_cut (X : Charges x) {R : ℝ} (hr : OccupiedSeparation.Ready X.edge R)
    (hactive : active R a.val.dyad) {U : Set ℝ} (hU : MeasurableSet U)
    (v : State a.val c S.first (digits S m))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale)
      (PrivateMovingBridge.raw S hm a (input (measurable_fst hU) v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      X.hard.P U (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  refine attach_cut S hm a (measurable_fst hU) (X.hard.P U)
    (fun d k σ => sectorCharge c 1 X.edge true d k σ ∈ U) ?_ (fun u d => X.H U hU d u) ?_ v hg hg'
  · intro d k σ π
    rw [OccupiedCharges.sectorCharge_perm]
  · dsimp only [BranchLink]
    intro n l q t f hs
    rw [sectorCharge_eq_hard_energy S hm a hs hr X.high.1.le hactive]
    rfl

theorem remaining_eq_hard_add_filling {edge R : ℝ} {e : Ordered a.val}
    (hs : Support S hm a (physical c a.val e).1 e)
    (hr : OccupiedSeparation.Ready edge R) (hactive : active R a.val.dyad) :
    OccupiedCharges.remaining c R (Momenta a e) =
      Body.momentum c e.2.1 + Body.momentum c e.2.2.2.1 := by
  obtain ⟨hplateau, hlow, _, _⟩ := hr a.val hactive a.property.2
  have htravel (i : Fin e.1.1) : outerBand R (frequency c (e.1.2.1 i)) :=
    hplateau _ (hs.enlarged.2.2.2.2.2.2 i).2
  have hhard (i : Fin a.val.hardCount) : ¬ outerBand R (frequency c (e.2.1 i)) :=
    fun hi => (hs.hardBands i).2 (hlow _ hi)
  have hfilling (i : Fin e.2.2.1) : ¬ outerBand R (frequency c (e.2.2.2.1 i)) :=
    fun hi => hs.fillingBand i (Or.inl (hlow _ hi))
  simp [OccupiedCharges.remaining, Body.momentum, Fin.sum_univ_add, Finset.smul_sum,
    htravel, hhard, hfilling]

/-- The occupied remaining-momentum projection intertwines the centre cut on
the supported marked row. -/
theorem momentum_cut {edge R : ℝ} (hr : OccupiedSeparation.Ready edge R)
    (hactive : active R a.val.dyad) {U : Set Space3} (hU : MeasurableSet U)
    (v : State a.val c S.first (digits S m))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale)
      (PrivateMovingBridge.raw S hm a (input (measurable_snd hU) v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      OccupiedCharges.cut x R U (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  refine attach_cut S hm a (measurable_snd hU) (OccupiedCharges.cut x R U)
    (fun _ k _ => OccupiedCharges.remaining c R k ∈ U) ?_
    (fun u d => OccupiedCharges.cut_wave x R hU d u) ?_ v hg hg'
  · intro d k σ π
    rw [OccupiedCharges.remaining_perm]
  · dsimp only [BranchLink]
    intro n l q t f hs
    rw [remaining_eq_hard_add_filling S hm a hs hr hactive]
    rfl

end QG.Scalar.Binding.PrivateMovingBaseCut
