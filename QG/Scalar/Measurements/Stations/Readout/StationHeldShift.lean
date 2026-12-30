import QG.Scalar.Measurements.Stations.Readout.StationHeldLines
import QG.Boson.LegActions

/-! The initial slot symplectic form gives the marked frame on the same axes. -/

noncomputable section

open QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.MarkRead

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N} {L C : ℝ}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics} {C₅ : Encoder}
  {E : Code k C₅} {S : History → Tangent} {P : Prior e χ b H}

/-- Apply the same tangent and positive dilation to both members
of the canonical frame at any marked date. -/
theorem station_held_shift (A : Slots P k) (θ : P.box) (hL : 0 < L) (t : ℝ)
    (initial : Shift (fun i => (P.right θ.val θ.property).f (A.sample θ i false))
      (fun i => (P.right θ.val θ.property).f (A.sample θ i true))) :
    Shift (fun i => held S P θ L t (A.sample θ i false))
      (fun i => held S P θ L t (A.sample θ i true)) := by
  let f := fun i s => (P.right θ.val θ.property).f (A.sample θ i s)
  let T := S [(P.z θ.val,t)]
  have hf (i : k.Ports) (s : Bool) : Amplitude (f i s) := by
    cases s
    · exact (initial.1 i).1
    · exact (initial.1 i).2
  obtain ⟨_, hT⟩ := T.continuous.1
  have hPair (i j : k.Ports) (s u : Bool) :
      (pairAmp (held S P θ L t (A.sample θ i s)) (held S P θ L t (A.sample θ j u))).im =
        (pairAmp (f i s) (f j u)).im := by
    change (pairAmp (dilate L (T.direct (f i s))) (dilate L (T.direct (f j u)))).im = _
    rw [dilate_pair hL, T.symplectic _ _ (hf i s) (hf j u)]
  refine ⟨fun i => ⟨dilate_valid hL (hT _ (hf i false)).1,
    dilate_valid hL (hT _ (hf i true)).1⟩, fun i j => ?_⟩
  rw [hPair i j false false, hPair i j true true, hPair i j false true]
  exact initial.2 i j

/-- The initial axes of the installation supply the held shift at every date. -/
theorem installation_held_shift (U : Installation w S P k E L C)
    (θ : P.box) (hL : 0 < L) (t : ℝ) :
    Shift (fun i => held S P θ L t (U.ports.sample θ i false))
      (fun i => held S P θ L t (U.ports.sample θ i true)) :=
  station_held_shift U.ports θ hL t (U.axes θ).1

/-- Use the initial shift and retain the supplied calibrated centre. -/
theorem installation_markFrame_exists (U : Installation w S P k E L C)
    (θ : P.box) (t : ℝ) (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (centre : Amp) (hCentre : Amplitude centre)
    (hPair : ∀ i s, (pairAmp (L • dilate L centre) (held S P θ L t (U.ports.sample θ i s))).im = 0) :
    ∃ F : Frame w k L (fun i s => held S P θ L t (U.ports.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t), F.centre = centre :=
  writer_markFrame_exists_of_slots U.ports θ t a sectors basis hBoundary hL
    (installation_held_shift U θ hL t) centre hCentre hPair

/-- The zero-centre frame on the installed axes needs no displacement-pairing premise. -/
theorem installation_markFrame_exists_zero (U : Installation w S P k E L C)
    (θ : P.box) (t : ℝ) (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L) :
    ∃ F : Frame w k L (fun i s => held S P θ L t (U.ports.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t), F.centre = 0 := by
  refine installation_markFrame_exists U θ t a sectors basis hBoundary hL 0 zero_amplitude ?_
  intro i s
  have hZero : (L • dilate L (0 : Amp)) = 0 := by
    funext p j
    simp [dilate, Pi.smul_apply]
  rw [hZero]
  simp [pairAmp]

end QG.Scalar.Measurements.Stations
