import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryPower
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionShell
import QG.Scalar.Integration.Placement.RegisteredLatePowers

/-! Both installed conversion signs on the same retained carrier. -/

noncomputable section

open MeasureTheory Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private conversion_maxTT_ignores from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionShell
open private OuterBands.growth from QG.Scalar.Integration.Splitting.RegisteredOuterBands

/-- The two signs of the installed conversion preserve exterior maximum-TT
support and the ordinary graph of any nonnegative real order. The position
multipliers use the same exterior commutation premise as the installed shell. -/
theorem sharp_retained_conversion {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) (hBands : OuterBands c B 3 V)
    {T : ℝ} (hT : c.length*(6*a) ≤ T)
    (hPos : ∀ (I : Set ℝ) (hI : MeasurableSet I), I ⊆ Ioi T →
      ∀ j ≥ first, ∀ (F : Set Prop), MeasurableSet F →
        Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) (L j))
    {m : ℝ} (hm : 0 ≤ m) :
    RetainedTTTransport (x := base c) T V ∧ RetainedTTTransport (x := base c) T V.symm ∧
      PowerOrderOn (base c).F.energy V univ m m ∧ PowerOrderOn (base c).F.energy V.symm univ m m := by
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  have hE : (base c).F.energy.nonnegative := by rw [hF]; exact (completedSectors.energyScale c.quantum).nonnegative
  have hBoth (I : Set ℝ) (hI : MeasurableSet I) (hAbove : I ⊆ Ioi T)
      (F : Set Prop) (hF' : MeasurableSet F) :=
    sharp_conversion_installed_spin_commutes h hB hL (impulseMaxTTObservable c I hI) hF'
      (fun j hj => hPos I hI hAbove j hj F hF')
      (fun j _ => sharp_conversion_stage_commutes D ha hT (r j) _
        (conversion_maxTT_ignores c hI (fun _ he => hAbove he)) hF')
  refine ⟨sharp_retained_tt_transport_of_commutes (x := base c) completedSectors hF V
      (fun I hI hAbove F hF' => (hBoth I hI hAbove F hF').1),
    sharp_retained_tt_transport_of_commutes (x := base c) completedSectors hF V.symm
      (fun I hI hAbove F hF' => (hBoth I hI hAbove F hF').2), ?_, ?_⟩
  · exact (OuterBands.growth (c := c) (V := V) hBands.positive (fun d hd v hv => (hBands.transfer d hd v hv).1)).same hE hm
  · exact (OuterBands.growth (c := c) (V := V.symm) hBands.positive (fun d hd v hv => (hBands.transfer d hd v hv).2)).same hE hm

end QG.Scalar.Dynamics.Radiation
