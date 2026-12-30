import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink

/-! Legal-slot placement using the original body axes and momentum cuts. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private drop_norm from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalBodyPacking

set_option autoImplicit false

variable {c : Constants} (x : Realized c) {s : QG.ScalarModel.BH.IdleLaw.Setting}

private def rawPlaceAxis (C : ℝ) (m : ℕ) (u : x.H.E) : Op x.H :=
  (PhysicalBodyPacking.withBody x (BodyPlacement.occupiedBands s (mass s m) C)
    (PhysicalPostCut.occupiedBands_measurable _ _ _) u).comp
    (PhysicalPostCut.beforeCut x s C m)

private theorem rawPlaceAxis_norm_le (C : ℝ) (m : ℕ) {u : x.H.E} (hu : ‖u‖ ≤ 1) :
    ‖rawPlaceAxis x (s := s) C m u‖ ≤ 1 :=
  drop_norm _ _ (PhysicalBodyPacking.withBody_norm_le x _ _ u hu)
    (PhysicalPostCut.beforeCut_norm x s C m)

variable {ι : Type} (d : Mesh s) (C : ℝ)
  (axis : ∀ m, Fin (dimension d m) → x.H.E)
  (partner : ∀ m, Fin (dimension d m) → ι → x.H.E)

private def rawBasePlacement (z : QG.ScalarModel.BH.IdleLaw.Slot) : Op x.H :=
  match z with
  | .resident _ m k =>
      if h : k < dimension d m then
        if 0 < m then rawPlaceAxis x (s := s) C m (axis m ⟨k, h⟩)
        else PhysicalPostCut.beforeCut x s C z.amount
      else 0
  | .departed _ _ => PhysicalPostCut.beforeCut x s C z.amount

/-- Place the base or stored body for an allowed slot and carried label. -/
def rawPlace (z : QG.ScalarModel.BH.IdleLaw.Slot) (l : Option ι) : Op x.H :=
  if PartnerWalk.legal s z.amount l then
    match l with
    | none => (PhysicalPostCut.afterCut x s z.amount).comp (rawBasePlacement x d C axis z)
    | some a =>
        match z with
        | .resident _ m k =>
            if h : 0 < m ∧ threshold s < mass s m ∧ k < dimension d m then
              rawPlaceAxis x (s := s) C m (partner m ⟨k, h.2.2⟩ a)
            else 0
        | .departed _ _ => 0
  else 0

/-- The original cuts and each selected body axis give a contraction. -/
theorem rawPlace_norm_le
    (haxis : ∀ m, 0 < m → ∀ j, ‖axis m j‖ ≤ 1)
    (hpartner : ∀ m, 0 < m → threshold s < mass s m → ∀ j a, ‖partner m j a‖ ≤ 1)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (l : Option ι) : ‖rawPlace x d C axis partner z l‖ ≤ 1 := by
  by_cases hlegal : PartnerWalk.legal s z.amount l
  · cases l with
    | none =>
        simp only [rawPlace, ite_eq_left hlegal]
        refine drop_norm _ _ (PhysicalPostCut.afterCut_norm x s _) ?_
        cases z with
        | resident i m k =>
            by_cases hk : k < dimension d m
            · by_cases hm : 0 < m
              · simpa only [rawBasePlacement, dite_eq_left hk, ite_eq_left hm] using
                  rawPlaceAxis_norm_le x (s := s) C m (haxis m hm ⟨k, hk⟩)
              · simpa only [rawBasePlacement, dite_eq_left hk, ite_eq_right hm] using
                  PhysicalPostCut.beforeCut_norm x s C (QG.ScalarModel.BH.IdleLaw.Slot.resident i m k).amount
            · simp [rawBasePlacement, hk]
        | departed i outcome => exact PhysicalPostCut.beforeCut_norm x s C _
    | some a =>
        simp only [rawPlace, ite_eq_left hlegal]
        cases z with
        | resident i m k =>
            by_cases h : 0 < m ∧ threshold s < mass s m ∧ k < dimension d m
            · simpa only [dite_eq_left h] using
                rawPlaceAxis_norm_le x (s := s) C m (hpartner m h.1 h.2.1 ⟨k, h.2.2⟩ a)
            · simp [h]
        | departed i outcome => simp
  · simp [rawPlace, hlegal]

variable {x} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {sys : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs sys}
  {b : Radius} {p : Body.Calibration b} {calibration : IncidentCalibration.OnInputs a}
  {A : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family sys}
  [∀ k : Live sys, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
  [∀ k : Live sys, SFinite (a.released.placement (r k.val.1)).labelMeasure]

/-- The installed stationary feed uses these same guarded placement operators. -/
theorem rawPlace_installed
    (reads : ∀ j (hj : sys.clock.s.floor ≤ j), ReleasedRead a hj)
    (inputs : ∀ k : Live sys, QG.Scalar.Microscopic.PhysicalStationaryLink.FeedInputs (p := p) calibration A k)
    (k : Live sys) (z : QG.ScalarModel.BH.IdleLaw.Slot) (l : Option (A.table.atKey k).partnerFrame.Index) :
    rawPlace x (A.table.atKey k).d (inputs k).bodies.C (inputs k).bodies.axis
        (inputs k).partner.axis z l =
      (QG.Scalar.Microscopic.PhysicalStationaryLink.source reads inputs k).place z l := by
  cases l <;> cases z <;> rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
