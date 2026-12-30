import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryConversion
import QG.Scalar.Integration.Experiments.RegisteredNewtonPosition

/-! Exterior events for the actual registered species position lift. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Records QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private impulse_spin_left impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private impulseHardGroup_equiv from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
open private split from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

/-- The left read of an exterior event commutes with the actual right
tensor lift of any bounded position operator. -/
theorem sharp_position_band_event {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    (K : Op (bandSpace c V)) {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) (hA : A.ignoresActive V)
    {F : Set Y} (hF : MeasurableSet F) :
    Commute ((A.spectral completedSectors).P F) (bandLift c hV K) := by
  have hS := impulse_housing_eq (base c) completedSectors (by rfl)
  obtain ⟨P, hP⟩ := impulse_spin_left hV A hA hF (x := base c)
  change (A.spectral (housingSectors (base c))).P F = (split (x := base c) hV).left.pull P at hP
  have hE := congrArg (fun S : Sectors (base c).H => (A.spectral S).P F) hS
  have hP' : (A.spectral completedSectors).P F = (split (x := base c) hV).left.pull P := by
    exact hE.symm.trans hP
  rw [hP']
  exact split_commute (split (x := base c) hV) P K

private theorem speciesBand_ceiling {c : Constants} {first j : ℕ} (hj : first ≤ j)
    {T : ℝ} (hT : (r first)^(-(1/2) : ℝ) ≤ T) :
    speciesBand c j ⊆ {k | frequency c k ≤ T} := by
  intro k hk
  have hr : r first ≤ r j := pow_le_pow_right₀ (by norm_num) hj
  have h1 : 0 < r first := by unfold r; positivity
  exact hk.trans ((Real.rpow_le_rpow_of_nonpos h1 hr (by norm_num)).trans hT)

theorem sharp_position_species_hard_event {c : Constants} {first j : ℕ} (hj : first ≤ j)
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) {T : ℝ} (hT : (r first)^(-(1/2) : ℝ) ≤ T)
    {F : Set Prop} (hF : MeasurableSet F) :
    Commute (((impulseHardGroupObservable c T).spectral completedSectors).P F) (speciesLift c A j) := by
  apply sharp_position_band_event (speciesBand_measurable c j) (A j) _ _ hF
  intro n a b e k σ _ hActive
  have hv (l : Fin b) : frequency c (k (e (.inr l))) ≤ T :=
    speciesBand_ceiling hj hT (hActive l)
  exact propext (impulseHardGroup_equiv c T ((Function.Embedding.inl : Fin a ↪ Fin a ⊕ Fin b).trans e.toEmbedding) k σ
    (fun l hl => by
      cases h : e.symm l with
      | inl a => exact ⟨a, (congrArg e h).symm.trans (e.apply_symm_apply l)⟩
      | inr b =>
        have he : e (.inr b) = l := (congrArg e h).symm.trans (e.apply_symm_apply l)
        exact (not_le_of_gt hl (he ▸ hv b)).elim))

theorem sharp_position_species_tt_event {c : Constants} {first j : ℕ} (hj : first ≤ j)
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) {T : ℝ} (hT : (r first)^(-(1/2) : ℝ) ≤ T)
    {I : Set ℝ} (hI : MeasurableSet I) (hAbove : I ⊆ Ioi T)
    {F : Set Prop} (hF : MeasurableSet F) :
    Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) (speciesLift c A j) :=
  sharp_position_band_event (speciesBand_measurable c j) (A j) _
    (impulseMaxTT_ignoresActive hI (fun _ hk _ he => (speciesBand_ceiling hj hT hk).trans_lt (hAbove he))) hF

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

/-- Both signs of the installed conversion preserve both exterior events
at any threshold covering its active conversion and registered position bands. -/
theorem sharp_position_conversion_events
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (h : Installed D c s stage ha (speciesLift c A) B first V) (hB : 0 < B)
    {T : ℝ} (hT : c.length*(6*a) ≤ T) (hTPos : (r first)^(-(1/2) : ℝ) ≤ T)
    {I : Set ℝ} (hI : MeasurableSet I) (hAbove : I ⊆ Ioi T) :
    ∀ (F : Set Prop), MeasurableSet F →
      let P := ((impulseHardGroupObservable c T).spectral completedSectors).P F
      let Q := ((impulseMaxTTObservable c I hI).spectral completedSectors).P F
      (Function.Commute P V ∧ Function.Commute Q V) ∧
        (Function.Commute P V.symm ∧ Function.Commute Q V.symm) :=
  sharp_conversion_exterior_events h hB (speciesLift_self A hA) hT hI (fun _ he => hAbove he)
    (fun _ hj _ hF => ⟨sharp_position_species_hard_event hj A hTPos hF,
      sharp_position_species_tt_event hj A hTPos hI hAbove hF⟩)

/-- The same factor and its inverse have the retained TT and ordinary
power suppliers without a separate position-event premise. -/
theorem sharp_position_retained_conversion
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (h : Installed D c s stage ha (speciesLift c A) B first V) (hB : 0 < B)
    (hBands : OuterBands c B 3 V)
    {T : ℝ} (hT : c.length*(6*a) ≤ T) (hTPos : (r first)^(-(1/2) : ℝ) ≤ T)
    {m : ℝ} (hm : 0 ≤ m) :
    RetainedTTTransport (x := base c) T V ∧ RetainedTTTransport (x := base c) T V.symm ∧
      PowerOrderOn (base c).F.energy V univ m m ∧ PowerOrderOn (base c).F.energy V.symm univ m m :=
  sharp_retained_conversion h hB (speciesLift_self A hA) hBands hT
    (fun _ hI hAbove _ hj _ hF => sharp_position_species_tt_event hj A hTPos hI hAbove hF) hm

end QG.Scalar.Dynamics.Radiation
