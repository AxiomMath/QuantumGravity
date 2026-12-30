import QG.Scalar.Dynamics.Einstein.MarkedWords.PricePlacement
import QG.Scalar.Dynamics.Einstein.MarkedWords.WordReturn
import QG.Scalar.Dynamics.Einstein.MarkedWords.WordEntry

/-! `sp:II:price-conditions`. The last placement in the principal precedes the regular and
particle factors. Evaluate the physical word in these coordinates, using the very same
placement at its two ends. -/

noncomputable section
open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private placedExit_wait from QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- From placed cut coordinates to the registered physical field. -/
def priceFrame (f : Factors x) : Unitary x.H x.H := f.placement.symm.trans x.J

def priceParticle (f : Factors x) : Unitary x.H x.H :=
  (f.placement.symm.trans (pulsePrefix f)).trans f.regular

theorem priceFrame_eq (h : Assigned x f) :
    priceFrame f = (priceParticle f).trans f.particle := by
  unfold priceFrame
  rw [h.2.1]
  exact LinearIsometryEquiv.ext fun _ => rfl

theorem priceFrame_wait (h : Assigned x f) (t : ℝ) :
    ((priceFrame f).trans (x.wait t)).trans (priceFrame f).symm =
      ((priceParticle f).trans (pulseRadialWait f t)).trans (priceParticle f).symm := by
  rw [priceFrame_eq h]
  apply LinearIsometryEquiv.ext
  intro v
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,
    placedExit_wait h,LinearIsometryEquiv.symm_apply_apply]

private theorem mixed_at_placement (x : Realized c) (S : Sectors x.H) (u : x.H.E) (M : ℝ) :
    ResponseCutMixedBound x S (x.J u) M ↔
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) u z ∧
        ResponseMomentGraph S 2 u m ∧ ‖z‖ + ‖m‖ ≤ M := by
  unfold ResponseCutMixedBound
  rw [x.J.symm_apply_apply]

namespace ShiftRows

variable {R : ShiftRows c} {F : FactorFamily (elementaryBoundary c)}
    {axes : WeightedAxes} {m : ℕ → ℕ} {p : CutPlan F.finalLaws axes m}
    {o : OperatingData completedHilbert}

theorem PriceWord.physical_wait (h : Assigned (finalCut F p o) (registeredFactors F p o))
    (hOut : R.PriceWord (fun _ => priceParticle (registeredFactors F p o)))
    (hIn : R.PriceWord (fun _ => (priceParticle (registeredFactors F p o)).symm))
    {T : ℝ}
    (hWait : R.PriceWord (fun L => pulseRadialWait (registeredFactors F p o) (L*T))) :
    let Γ := priceFrame (registeredFactors F p o)
    R.PriceWord (fun L => (Γ.trans ((finalCut F p o).wait (L*T))).trans Γ.symm) := by
  exact (congrArg R.PriceWord (funext fun L => priceFrame_wait h (L*T))).mpr
    ((hOut.trans hWait).trans hIn)

theorem Ready.physical_mixed {ι : Type} {s : WordScale ι} {η : ℝ}
    {v : ι → completedHilbert.E}
    (hv : R.Ready s (23/15) η v) (hr : R.Enclosed)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v)
    (hV : PowerOrderOn (base c).F.energy F.placement.map.symm univ (23/15) 1) :
    ∃ C ≥ (1:ℝ), ∀ i, ResponseCutMixedBound (finalCut F p o) completedSectors
      (priceFrame (registeredFactors F p o) (v i)) (C*s.P i) := by
  obtain ⟨C,hC,bound⟩ := hv.mixed hr hFix hV
  refine ⟨C,hC,fun i => ?_⟩
  exact (mixed_at_placement (finalCut F p o) completedSectors (F.placement.map.symm (v i)) _).mpr
    ((mixed_at_placement (base c) completedSectors _ _).mp (bound i))

end ShiftRows
end QG.Scalar.Dynamics.Radiation
