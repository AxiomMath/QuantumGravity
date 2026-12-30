import QG.Scalar.Dynamics.Einstein.MarkedWords.WordTail
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeShell

/-! Ordered response insertions on the registered cut. The small
laboratory interval uses the ordinary estimate, the rest uses both
signed placements of each wait and the placed Schwartz probes. -/

noncomputable section

open MeasureTheory Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants}

/-- The Volume I impulse import on the principal before binding,
restricted to a single Schwartz letter. -/
def SchwartzImpulses (c : Constants) (J : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ z : Label, OrdinaryBeforeBinding c completedSectors (fun L t =>
    (J.symm.trans ((lateShear c).W completedSectors whiteBasis
      (dilate L ((L*t) • amplitude c.hbar z)))).trans J)

namespace ShiftRows

variable {R : ShiftRows c} {F : FactorFamily (elementaryBoundary c)}
  {axes : WeightedAxes} {m : ℕ → ℕ}
  {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}

/-- The two insertions need one uniform power estimate for each
Schwartz probe on the placed space. -/
theorem registered_core_pairs_of_orders (w : Field (finalCut F p o)) (hr : R.Enclosed)
    (hV : R.KickPlacement F)
    (hMarked : ∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      let Y : Unitary completedHilbert completedHilbert :=
        (F.placement.map.symm.trans X).trans F.placement.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1))
    (hRegular : R.PricedBlock (fun _ => F.regular.map) ∧
      R.PricedBlock (fun _ => F.regular.map.symm))
    (hOrder : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.regular.map univ q q ∧
      PowerOrderOn (base c).F.energy F.regular.map.symm univ q q)
    (hParticle : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.particle.map univ q q ∧
      PowerOrderOn (base c).F.energy F.particle.map.symm univ q q)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (rad : QG.Canonical.RadialProduct.Data pack collision (registeredFactors F p o))
    (hWait : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.radial.map univ q q ∧
      PowerOrderOn (base c).F.energy F.radial.map.symm univ q q)
    (order : ∀ (z : Label) (q : ℝ), 0 < q → UniformOrder (base c).F.energy (fun L =>
      (F.placement.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans F.placement.map) q) :
    ∀ s, FixedList s → ResponseCorePairs w s := by
  have ha : Assigned (finalCut F p o) (registeredFactors F p o) :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  have hb : QG.Canonical.FactorBounds (registeredFactors F p o) :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  obtain ⟨outward,inward⟩ := PriceWord.placement F p o hMarked hRegular hOrder
  have letters : R.ResponseLetters w := by
    refine ⟨fun T => PriceWord.physical_wait ha outward inward (PriceWord.wait hr F p o rad hWait T),
      fun z => ?_,fun z => hr.probe_family w z hV.fixes (bareProbe_shell c z) (bareProbe_caps c z)⟩
    refine ⟨_,PriceWord.probe_of_order hr F.placement.map
      (lateShear c) whiteBasis z hV.fixes (bareProbe_shell c z) (bareProbe_caps c z)
      (order z),?_⟩
    intro L hL
    exact (priceFrame_probe (registeredFactors F p o) w (lateShear c) completedSectors whiteBasis rfl
      (line_valid (dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum z)) L⁻¹)).symm
  intro s hs
  exact response_core_pairs_of_tail w (lateShear c) completedSectors whiteBasis rfl rfl ha hb s hs
    fun _ hδ => letters.tail hr hV inward (fun q hq => (hParticle q hq).2) s hδ

theorem registered_core_pairs (w : Field (finalCut F p o)) (hr : R.Enclosed)
    (hV : R.KickPlacement F)
    (hMarked : ∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      let Y : Unitary completedHilbert completedHilbert :=
        (F.placement.map.symm.trans X).trans F.placement.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1))
    (hRegular : R.PricedBlock (fun _ => F.regular.map) ∧
      R.PricedBlock (fun _ => F.regular.map.symm))
    (hOrder : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.regular.map univ q q ∧
      PowerOrderOn (base c).F.energy F.regular.map.symm univ q q)
    (hParticle : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.particle.map univ q q ∧
      PowerOrderOn (base c).F.energy F.particle.map.symm univ q q)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (rad : QG.Canonical.RadialProduct.Data pack collision (registeredFactors F p o))
    (hWait : ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy F.radial.map univ q q ∧
      PowerOrderOn (base c).F.energy F.radial.map.symm univ q q)
    (hI : SchwartzImpulses c ((F.placement.map.trans F.regular.map).trans F.particle.map)) :
    ∀ s, FixedList s → ResponseCorePairs w s := by
  apply registered_core_pairs_of_orders w hr hV hMarked hRegular hOrder hParticle rad hWait
  intro z q hq
  exact placed_probe_order (lateShear c) whiteBasis z F.placement.map F.regular.map
    F.particle.map (hI z) hq (hOrder q hq) (hParticle q hq)

end ShiftRows
end QG.Scalar.Dynamics.Radiation
