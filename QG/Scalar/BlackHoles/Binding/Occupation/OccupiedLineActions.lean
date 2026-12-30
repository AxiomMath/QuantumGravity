import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMeasurable

/-! Covariance of the positive stopped line from the completed read and the
installed stopped operators. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (CompletedInput Placement ReleaseIndex atAge)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedLineActions

open MovingAttachmentRotation (restLift)
open MovingOldAnalysis (blockRead)
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput)
open private fibre from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
open private fibre_eq from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMeasurable
open private release_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The coordinate changes used here preserve the age and the original mass label. -/
abbrev pull (T : Front.Fine → Front.Fine) (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : ReleaseIndex) : ReleaseIndex :=
  (T p.1, p.2.1, D p.2.2)

/-- The guard in the actual stopped formula. -/
abbrev rowGuard (s : Schedule) (j : ℕ) (p : ReleaseIndex) : Prop :=
  let l := atAge p.1 0 0 p.2.2
  l.1 = j ∧ QG.Canonical.BH.valid s l ∧
    total l ∈ Icc (r j / 4) (4 * r j) ∧ M l ∈ Icc (r j / 4) (4 * r j)

theorem valid_pull (s : Schedule) (T : Front.Fine → Front.Fine)
    (hT : ∀ q, (T q).1 = q.1) (D : Space3 ≃ₗᵢ[ℝ] Space3) (p : ReleaseIndex) :
    QG.Canonical.BH.valid s (atAge (pull T D p).1 0 0 (pull T D p).2.2) ↔
      QG.Canonical.BH.valid s (atAge p.1 0 0 p.2.2) := by
  simp only [QG.Canonical.BH.valid, atAge, BH.total, hT]

theorem rowGuard_pull (s : Schedule) (j : ℕ) (T : Front.Fine → Front.Fine)
    (hT : ∀ q, (T q).1 = q.1) (D : Space3 ≃ₗᵢ[ℝ] Space3) (p : ReleaseIndex) :
    rowGuard s j (pull T D p) ↔ rowGuard s j p := by
  simp only [rowGuard, QG.Canonical.BH.valid, atAge, M, prompt, BH.total, hT]

variable (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : CoefficientsMeasurable I rows j hj hr true)

local notation "P" => (I.released.placement (r j))
local notation "labels" => (Placement.labelMeasure P)
local notation "ν" => (Measure.prod labels (volume : Measure (ℝ × Space3)))
local notation "positiveLine" =>
  (fun v => lineInput I rows j hj hr true hm (blockRead B.clock j v))
local notation "completedRead" =>
  (fun v => CompletedInput.coefficient (I.released.completed j hj) (blockRead B.clock j v))
local notation "sign" => x.θ.boundary.symmetry.sign

/-- The installed row on a valid label, before the residual right pull. -/
abbrev stoppedAt (p : ReleaseIndex)
    (h : QG.Canonical.BH.valid B.clock.s (atAge p.1 0 0 p.2.2)) : Op x.H :=
  (rows j hr p.1 p.2.2 h).stopped (I.released.incident.toPorts p.2.2) p.2.1

/-- Pull the stopped operator to the residual right factor and apply the
installed travelling regrouping. -/
abbrev liftStopped (W : Op x.H) : Op x.H :=
  ((P).travel j).regroup.toContinuousLinearMap.comp ((P).residual.right.pull W)

private theorem raw_of_guard (p : ReleaseIndex) (hp : rowGuard B.clock.s j p) :
    OccupiedMeasurable.raw I rows j hr p = stoppedAt I rows j hr p hp.2.1 := by
  exact dite_eq_left hp

private theorem raw_of_not_guard (p : ReleaseIndex) (hp : ¬ rowGuard B.clock.s j p) :
    OccupiedMeasurable.raw I rows j hr p = 0 := by
  exact dite_eq_right hp

/-- The valid stopped rows intertwine in the actual residual and travelling
coordinates, tested on every input vector on the same conull set. -/
abbrev StoppedAction (U : Unitary x.H x.H) (T : Front.Fine → Front.Fine)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) : Prop :=
  ∀ᵐ p : ReleaseIndex ∂ν, ∀ (hp : rowGuard B.clock.s j p)
    (hq : rowGuard B.clock.s j (pull T D p)) (z : x.H.E),
    liftStopped I j (stoppedAt I rows j hr p hp.2.1) (U z) =
      U (liftStopped I j (stoppedAt I rows j hr (pull T D p) hq.2.1) z)

/-- Factor the stopped intertwining through the split and regrouping when
the supplied row identity is on the travelling leg. -/
theorem liftStopped_intertwines (U : Unitary x.H x.H)
    (hPair : ∀ a b, U ((P).residual.pair a b) = (P).residual.pair (U a) (U b))
    (hRegroup : ∀ v, ((P).travel j).regroup (U v) = U (((P).travel j).regroup v))
    (W V : Op x.H) (hRaw : ∀ z, W (U z) = U (V z)) (z : x.H.E) :
    liftStopped I j W (U z) = U (liftStopped I j V z) := by
  let U₀ := U.toLinearIsometry.toContinuousLinearMap
  have hPull : ((P).residual.right.pull W).comp U₀ = U₀.comp ((P).residual.right.pull V) := by
    apply ContinuousLinearMap.ext_on (P).residual.full
    rintro _ ⟨a, b, rfl⟩
    change (P).residual.right.pull W (U ((P).residual.pair a b)) =
      U ((P).residual.right.pull V ((P).residual.pair a b))
    rw [hPair, (P).residual.second, (P).residual.second, hRaw, hPair]
  have h := DFunLike.congr_fun hPull z
  change (P).residual.right.pull W (U z) = U ((P).residual.right.pull V z) at h
  change ((P).travel j).regroup ((P).residual.right.pull W (U z)) =
    U (((P).travel j).regroup ((P).residual.right.pull V z))
  rw [h]
  exact hRegroup _

private theorem positiveLine_ae (v : x.H.E) :
    positiveLine v =ᵐ[ν] fun p => OccupiedTrim.w B.clock.s j p.2.1 •
      liftStopped I j (OccupiedMeasurable.raw I rows j hr p) (completedRead v p) := by
  filter_upwards [OccupiedStopped.lineInput_ae I rows j hj hr true hm
    (blockRead B.clock j v)] with p hp
  rw [hp]
  change OccupiedTrim.w B.clock.s j p.2.1 • fibre I rows j hr p (completedRead v p) = _
  rw [fibre_eq]
  rfl

private theorem raw_action (U : Unitary x.H x.H) (T : Front.Fine → Front.Fine)
    (hT : ∀ q, (T q).1 = q.1) (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (hStopped : StoppedAction I rows j hr U T D) :
    ∀ᵐ p : ReleaseIndex ∂ν, ∀ z : x.H.E,
      liftStopped I j (OccupiedMeasurable.raw I rows j hr p) (U z) =
        U (liftStopped I j (OccupiedMeasurable.raw I rows j hr (pull T D p)) z) := by
  filter_upwards [hStopped] with p hp z
  have hg := rowGuard_pull B.clock.s j T hT D p
  by_cases h : rowGuard B.clock.s j p
  · rw [raw_of_guard I rows j hr p h, raw_of_guard I rows j hr _ (hg.mpr h)]
    exact hp h (hg.mpr h) z
  · rw [raw_of_not_guard I rows j hr p h, raw_of_not_guard I rows j hr _ (mt hg.mp h)]
    simp

/-- Transport the positive line through a label and centre action. -/
theorem line_of_action (U : Unitary x.H x.H) (T : Front.Fine → Front.Fine)
    (hT : ∀ q, (T q).1 = q.1) (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (hMeasure : MeasurePreserving T labels labels)
    (hCompleted : ∀ v : x.H.E, ∀ᵐ p : ReleaseIndex ∂ν,
      completedRead (U v) p = U (completedRead v (pull T D p)))
    (hStopped : StoppedAction I rows j hr U T D) (v : x.H.E) :
    ∀ᵐ p : ReleaseIndex ∂ν, positiveLine (U v) p = U (positiveLine v (pull T D p)) := by
  have hPres : MeasurePreserving (pull T D) ν ν := release_preserving hMeasure D
  filter_upwards [positiveLine_ae I rows j hj hr hm (U v),
    hPres.quasiMeasurePreserving.ae (positiveLine_ae I rows j hj hr hm v),
    hCompleted v, raw_action I rows j hr U T hT D hStopped] with p hl hR hComp hRaw
  change positiveLine v (pull T D p) = OccupiedTrim.w B.clock.s j p.2.1 •
    liftStopped I j (OccupiedMeasurable.raw I rows j hr (pull T D p))
      (completedRead v (pull T D p)) at hR
  rw [hl, hR, hComp, hRaw]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

/-- The common reversal measure supplies the reversal at every placement. -/
theorem labelReverse
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    (hrev : MeasurePreserving Front.reverse (I.released.placement (r 0)).labelMeasure
      (I.released.placement (r 0)).labelMeasure) : MeasurePreserving Front.reverse labels labels := by
  simpa only [common (r j)] using hrev

/-- The positive line premise of OccupiedFieldActions.fieldSign. -/
theorem lineInput_sign
    (hrev : MeasurePreserving Front.reverse labels labels)
    (hCompleted : ∀ v : x.H.E, ∀ᵐ p : ReleaseIndex ∂ν,
      completedRead (sign v) p = sign (completedRead v (Front.reverse p.1, p.2)))
    (hStopped : StoppedAction I rows j hr sign Front.reverse (LinearIsometryEquiv.refl ℝ Space3))
    (v : x.H.E) :
    ∀ᵐ p : ReleaseIndex ∂ν, positiveLine (sign v) p = sign (positiveLine v (Front.reverse p.1, p.2)) :=
  line_of_action I rows j hj hr hm sign Front.reverse (fun _ => rfl)
    (LinearIsometryEquiv.refl ℝ Space3) hrev hCompleted hStopped v

/-- The positive line premise of OccupiedFieldActions.fieldRotate. -/
theorem lineInput_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hCompleted : ∀ v : x.H.E, ∀ᵐ p : ReleaseIndex ∂ν,
      completedRead (x.F.boost A v) p =
        x.F.boost A (completedRead v (p.1, p.2.1, (restLift A hA).momentum.symm p.2.2)))
    (hStopped : StoppedAction I rows j hr (x.F.boost A) id (restLift A hA).momentum.symm)
    (v : x.H.E) :
    ∀ᵐ p : ReleaseIndex ∂ν, positiveLine (x.F.boost A v) p =
      x.F.boost A (positiveLine v (p.1, p.2.1, (restLift A hA).momentum.symm p.2.2)) :=
  line_of_action I rows j hj hr hm (x.F.boost A) id (fun _ => rfl)
    (restLift A hA).momentum.symm (MeasurePreserving.id labels) hCompleted hStopped v

end QG.Scalar.Binding.OccupiedLineActions
