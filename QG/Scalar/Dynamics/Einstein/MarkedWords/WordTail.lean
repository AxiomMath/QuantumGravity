import QG.Scalar.Dynamics.Einstein.MarkedWords.WordPairs

/-! Take the length and the incoming laboratory graph together as
the index. This gives one pair constant before choosing the finite
band, without summing absolute prices over incident dyads. -/

noncomputable section

open MeasureTheory Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {R : ShiftRows c}
  {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
  {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}

private structure LaboratoryTail (c : Constants) (δ : ℝ) where
  L : ℝ
  hL : 1 ≤ L
  v : completedHilbert.E
  y : completedHilbert.E
  tail : ∀ᵐ r ∂(base c).F.energy.law v, L^δ ≤ r
  power : Graph ((base c).F.energy.power (46/15)) v y

theorem ResponseLetters.tail {w : Field (finalCut F p o)}
    (letters : R.ResponseLetters w) (hr : R.Enclosed) (hV : R.KickPlacement F)
    (inward : R.PriceWord (fun _ => (priceParticle (registeredFactors F p o)).symm))
    (particle : ∀ t : ℝ, 0 < t → PowerOrderOn (base c).F.energy F.particle.map.symm univ t t)
    (marks : TestsAtMarks) {δ : ℝ} (hδ : 0 < δ) :
    ResponseTailPairs w marks δ := by
  let ι := LaboratoryTail c δ
  let s : WordScale ι := ⟨fun i => i.L,fun i => ‖i.y‖,fun i => i.hL,fun _ => norm_nonneg _⟩
  let v (i : ι) := i.v
  have incident := Incident.tail (v := v) R s (V := F.particle.map) particle hδ
    (fun i => i.tail) (fun i => ⟨i.y,i.power,le_rfl⟩)
  have gain : 0 < δ*(46/15) := by positivity
  have entering := incident.enter.follow hr (by norm_num) gain inward
  have ha : Assigned (finalCut F p o) (registeredFactors F p o) :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  have hv : R.Entering s (46/15) (δ*(46/15))
      (fun i => (priceFrame (registeredFactors F p o)).symm (v i)) := by
    rw [priceFrame_eq ha]
    exact entering
  obtain ⟨C,hC,price⟩ := letters.pairs hr hV gain marks v hv
  exact ⟨C,zero_le_one.trans hC,fun L hL u _ ht y hy => price ⟨L,hL,u,y,ht,hy⟩⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
