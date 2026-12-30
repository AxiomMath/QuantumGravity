import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFreeShift
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLineActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

/-! The spatial shift of the actual positive stopped line and its Fourier read. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (CompletedInput Placement ReleaseIndex JointIndex atAge travelChart)
open QG.Canonical.SpatialInput (translate)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedStoppedShift

open MovingOldAnalysis (blockRead)
open OccupiedFourier (JointMeasure signedTransform signedTransform_full)
open OccupiedLineActions (liftStopped rowGuard)
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput)
open private positiveLine_ae raw_of_guard raw_of_not_guard from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLineActions
open private pullCentre pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)

local notation "P" => (I.released.placement (r j))
local notation "labels" => (Placement.labelMeasure P)
local notation "ν" => (Measure.prod labels (volume : Measure (ℝ × Space3)))
local notation "completedRead" =>
  (fun v => CompletedInput.coefficient (I.released.completed j hj) (blockRead B.clock j v))

private abbrev rightTranslation (Y : Space3) : Op x.H :=
  (P).residual.right.pull (translate x Y)

/-- The stopped-modulation field of `WorkingRelease`, restricted to this dyad. -/
abbrev StoppedModulation : Prop :=
  ∀ q X (hl : QG.Canonical.BH.valid B.clock.s (atAge q 0 0 X)),
    (atAge q 0 0 X).1 = j → ∀ u,
    let G := rows j hr q X hl
    let ports := I.released.incident.toPorts X
    ((P).travel j).modulates (G.free u) (G.stoppedBeforeModulation ports u) (G.stopped ports u)

/-- Equality of the actual premodulation columns under the centre shift,
tested only where the installed row is used. -/
abbrev BeforeModulationShift (v : x.H.E) (Y : Space3) : Prop :=
  ∀ᵐ p : ReleaseIndex ∂ν,
    let q : ReleaseIndex := (p.1, p.2.1, p.2.2 - Y)
    ∀ (hp : rowGuard B.clock.s j p) (hq : rowGuard B.clock.s j q),
      let G := rows j hr p.1 p.2.2 hp.2.1
      let G' := rows j hr q.1 q.2.2 hq.2.1
      (P).residual.right.pull (G.stoppedBeforeModulation (I.released.incident.toPorts p.2.2) p.2.1)
          (completedRead (translate x Y v) p) =
        (P).residual.right.pull (G'.stoppedBeforeModulation (I.released.incident.toPorts q.2.2) q.2.1)
          (completedRead v q)

/-- Transport the actual positive line, including its common age trim. -/
theorem lineInput_shift (hm : CoefficientsMeasurable I rows j hj hr true)
    (hmod : StoppedModulation I rows j hr)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k))
    (v : x.H.E) (Y : Space3) (hbefore : BeforeModulationShift I rows j hj hr v Y) :
    ∀ᵐ p : ReleaseIndex ∂ν,
      lineInput I rows j hj hr true hm (blockRead B.clock j (translate x Y v)) p =
        rightTranslation I j Y (lineInput I rows j hj hr true hm (blockRead B.clock j v)
          (p.1, p.2.1, p.2.2 - Y)) := by
  have hPres := (pullCentre_preserving labels Y).quasiMeasurePreserving
  filter_upwards [positiveLine_ae I rows j hj hr hm (translate x Y v),
    hPres.ae (positiveLine_ae I rows j hj hr hm v), hbefore] with p hpLine hqLine hpBefore
  let q := pullCentre Y p
  have hGuard : rowGuard B.clock.s j q ↔ rowGuard B.clock.s j p := Iff.rfl
  have hLift :
      liftStopped I j (OccupiedMeasurable.raw I rows j hr p) (completedRead (translate x Y v) p) =
        rightTranslation I j Y (liftStopped I j (OccupiedMeasurable.raw I rows j hr q) (completedRead v q)) := by
    by_cases hp : rowGuard B.clock.s j p
    · have hq := hGuard.mpr hp
      rw [raw_of_guard I rows j hr p hp, raw_of_guard I rows j hr q hq]
      let G := rows j hr p.1 p.2.2 hp.2.1
      let G' := rows j hr q.1 q.2.2 hq.2.1
      have hfree : ∀ z, freePhase x (r j) p.2.1 p.2.2 z (G.free p.2.1 z) :=
        G.physicalFree p.2.1
      have hfree' : ∀ z, freePhase x (r j) p.2.1 (p.2.2 - Y) z (G'.free p.2.1 z) :=
        G'.physicalFree p.2.1
      exact OccupiedFreeShift.regroup_shift ((P).travel j) hchart hfree hfree'
        (hmod p.1 p.2.2 hp.2.1 hp.1 p.2.1) (hmod q.1 q.2.2 hq.2.1 hq.1 q.2.1)
        (hpBefore hp hq)
    · have hq := mt hGuard.mp hp
      rw [raw_of_not_guard I rows j hr p hp, raw_of_not_guard I rows j hr q hq]
      simp
  change lineInput I rows j hj hr true hm (blockRead B.clock j (translate x Y v)) p =
    rightTranslation I j Y (lineInput I rows j hj hr true hm (blockRead B.clock j v) q)
  rw [hpLine, hqLine, hLift]
  change OccupiedTrim.w B.clock.s j p.2.1 • rightTranslation I j Y _ =
    rightTranslation I j Y (OccupiedTrim.w B.clock.s j p.2.1 • _)
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, q]

/-- On the positive clock branch, the centre character exp(−i Y·P)
multiplies the physical right-factor translation on the original joint measure. -/
theorem signedTransform_shift (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)
    (hmod : StoppedModulation I rows j hr)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k))
    (v : x.H.E) (Y : Space3) (hbefore : BeforeModulationShift I rows j hj hr v Y) :
    ∀ᵐ p : JointIndex ∂JointMeasure I j,
      signedTransform I j rows hj hr hm true (blockRead B.clock j (translate x Y v)) p =
        cis (-⟪Y, p.2.2.2⟫_ℝ) •
          rightTranslation I j Y (signedTransform I j rows hj hr hm true (blockRead B.clock j v) p) := by
  simpa only [signedTransform_full] using
    OccupiedFourierShift.fourier_covariance I (r j) Y (rightTranslation I j Y)
      (lineInput I rows j hj hr true (hm true) (blockRead B.clock j v))
      (lineInput I rows j hj hr true (hm true) (blockRead B.clock j (translate x Y v)))
      (lineInput_shift I rows j hj hr (hm true) hmod hchart v Y hbefore)

end QG.Scalar.Binding.OccupiedStoppedShift
