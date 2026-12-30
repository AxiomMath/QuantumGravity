import QG.Scalar.Dynamics.Radiation.Shifts.ShiftCompletion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftBinding
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftHeads

/-! Both directions of the three completed maps in the price table. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open QG.Canonical.BindingRanges
open QG.Scalar.Microscopic.RadialEmissionBank (physicalLevels)

variable {c : Constants} {R : ShiftRows c}

/-- Both orientations enter at the same price on a fixed placement. -/
def Both (R : ShiftRows c) (P X : Unitary completedHilbert completedHilbert) : Prop :=
  R.Letter (fun _ _ => (P.symm.trans X).trans P) ∧
  R.Letter (fun _ _ => (P.symm.trans X.symm).trans P)

theorem Enclosed.binding (hr : R.Enclosed) {b : Radius} {p : Body.Calibration b}
    {j : ℕ} {G : QG.Scalar.Binding.FixedCompression.Inputs p (elementaryInputs c).witness j}
    (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G) (P : Unitary completedHilbert completedHilbert)
    (idx : ℕ → ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ d m v, Supported (base c) (P (A.first.level d m v)) (R.Window K (idx m)))
    (ha : ∀ d m i v, Supported (base c) (P (A.assigned.level d (m,i) v)) (R.Window K (idx m))) :
    R.Both P (QG.Scalar.Binding.BindingChainAssembly.unitary A) := by
  have hV := R.binding_series A P idx hK (hf 0) (ha 0)
  have hF := R.chain_series A.first P idx hK hf
  have hG := R.chain_series A.assigned P (fun z => idx z.1) hK (fun d z => ha d z.1 z.2)
  exact hr.completion (QG.Scalar.Binding.BindingChainAssembly.completionData A) P hV hF hG

theorem Enclosed.moving (hr : R.Enclosed) (D : QG.Scalar.Binding.MovingCompletion.Data completedHilbert)
    (P : Unitary completedHilbert completedHilbert) {K : ℝ} (hK : 1 ≤ K)
    (ho : ∀ d j v, Supported (base c) (P (D.old.level d j v)) (R.Window K j))
    (hl : ∀ d j v, Supported (base c) (P (D.late.level d j v)) (R.Window K j)) :
    R.Both P (QG.Scalar.Binding.MovingCompletion.unitary D) :=
  hr.completion (QG.Scalar.Binding.MovingCompletion.completion D) P
    (R.moving_series D P hK (ho 0) (hl 0))
    (R.chain_series D.old P id hK ho) (R.chain_series D.late P id hK hl)

theorem Enclosed.emission (hr : R.Enclosed)
    {S : QG.Scalar.Microscopic.RadialEmissionBank.PhysicalSources (elementaryInputs c).witness}
    (E : QG.Scalar.Microscopic.RadialEmissionBank.FactorInputs S) (P : Unitary completedHilbert completedHilbert)
    {K : ℝ} (hK : 1 ≤ K)
    (hBlock : ∀ j, (physicalLevels S true).level 0 j * E.head =
      E.head * QG.Scalar.Microscopic.PhysicalSecondColumns.dyad E j)
    (hs : ∀ d j side v, Supported (base c) (P (E.source.level d (j,side) v)) (R.Window K j))
    (ht : ∀ d j v, Supported (base c) (P ((physicalLevels S true).level d j v)) (R.Window K j)) :
    R.Both P (QG.Scalar.Microscopic.RadialEmissionBank.factorUnitary E) :=
  hr.completion (QG.Scalar.Microscopic.RadialEmissionBank.completion E) P
    (R.emission_series E P hK hBlock (hs 0) (ht 0))
    (R.chain_series E.source P Prod.fst hK (fun d z => hs d z.1 z.2))
    (R.chain_series (physicalLevels S true) P id hK ht)

end QG.Scalar.Dynamics.Radiation.ShiftRows
