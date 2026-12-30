import QG.Scalar.Measurements.Stations.Readout.StationMarkUnits
import QG.Scalar.Fields.Operators.Ladders
import QG.Canonical.Stations

/-! A literal marked frame with the supplied centre and localized canonical axes. -/

noncomputable section
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.MarkRead QG.Boson
open QG.Canonical.InstalledSupply QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open private mark_pair_smul_im_zero from QG.Scalar.Measurements.Stations.Readout.StationMarkUnits

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N} {L : ℝ}

/-- The provided disk Weyl lines supply bounded displaced matrix units
for the exact canonical axes and the same supplied centre. -/
theorem station_markFrame_exists (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S basis) (hL : 0 < L)
    (axis : k.Ports → Bool → Amp) (patch : Fin 5 → Algebra x.H)
    (hShift : Shift (fun i => axis i false) (fun i => axis i true))
    (hPatch : ∀ d, ∃ M : Algebra x.H, patch d = generated M)
    (hLines : ∀ (i : k.Ports) (s : Bool) (r : ℝ), unitaryOp (w.W (r • axis i s)) ∈ patch i.2.2)
    (centre : Amp) (hCentre : Amplitude centre)
    (hPair : ∀ i s, (pairAmp (L • dilate L centre) (axis i s)).im = 0) :
    ∃ F : Frame w k L axis patch, F.centre = centre := by
  obtain ⟨T, hq, hp⟩ := QG.Scalar.Fields.oscillatorFrame a S basis hBoundary w hShift
  let u := L • dilate L centre
  have hu : Amplitude u := QG.Scalar.Fields.line_valid (dilate_valid hL hCentre) L
  have hAxes (i : k.Ports) : T.q i = axis i false ∧ T.p i = axis i true :=
    ⟨congrFun hq i, congrFun hp i⟩
  have hCal (i : k.Ports) : (pairAmp u (T.q i)).im = 0 ∧ (pairAmp u (T.p i)).im = 0 := by
    rw [(hAxes i).1, (hAxes i).2]
    exact ⟨hPair i false, hPair i true⟩
  refine ⟨{
    osc := T
    ideal := hAxes
    centre := centre
    validCentre := hCentre
    calibrated := hCal
    phaseLaw := ?_
    matrixUnits := ?_ }, rfl⟩
  · intro i r s
    let f := r • T.q i + s • T.p i
    have hqValid := QG.Scalar.Fields.line_valid (T.skew.1 i).1 r
    have hpValid := QG.Scalar.Fields.line_valid (T.skew.1 i).2 s
    have hZero : (pairAmp u f).im = 0 := by
      simp only [f, pair_add_right hqValid hpValid hu, Complex.add_im,
        mark_pair_smul_im_zero (hCal i).1 r, mark_pair_smul_im_zero (hCal i).2 s, add_zero]
    have hComm := fixed_mark_commute w hu (amplitude_add hqValid hpValid) hZero
    change pullOp (w.W u) (cis (-2 * (pairAmp u f).im) • unitaryOp (w.W f)) = _
    apply ContinuousLinearMap.ext
    intro v
    change (w.W u).symm (cis (-2 * (pairAmp u f).im) • w.W f (w.W u v)) = w.W f v
    rw [hZero, mul_zero, show cis 0 = 1 by simp [cis], one_smul]
    have hEq : w.W u (w.W f v) = w.W f (w.W u v) := DFunLike.congr_fun hComm.eq v
    rw [← hEq, LinearIsometryEquiv.symm_apply_apply]
  · intro d j l
    apply station_mark_units_exists T d (patch d) (hPatch d) ?_ hu (fun i => hCal i.val) j l
    intro i r
    rw [(hAxes i.val).1, (hAxes i.val).2]
    have hqLine := hLines i.val false r
    have hpLine := hLines i.val true r
    rw [i.property] at hqLine hpLine
    exact ⟨hqLine, hpLine⟩

open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.Stations

/-- Specialize the frame construction to the actual held slots and marked disk algebras. -/
theorem writer_markFrame_exists
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {S : History → Tangent} {P : Prior e χ b H} (A : Slots P k) (θ : P.box) (t : ℝ)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (hShift : Shift (fun i => held S P θ L t (A.sample θ i false))
      (fun i => held S P θ L t (A.sample θ i true)))
    (hLines : ∀ (i : k.Ports) (s : Bool) (r : ℝ),
      unitaryOp (w.W (r • held S P θ L t (A.sample θ i s))) ∈
        atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t i.2.2)
    (centre : Amp) (hCentre : Amplitude centre)
    (hPair : ∀ i s, (pairAmp (L • dilate L centre) (held S P θ L t (A.sample θ i s))).im = 0) :
    ∃ F : Frame w k L (fun i s => held S P θ L t (A.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t), F.centre = centre := by
  exact station_markFrame_exists a sectors basis hBoundary hL
    (fun i s => held S P θ L t (A.sample θ i s))
    (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t) hShift
    (fun d => ⟨observed w (P.right θ.val θ.property) S L t ''
      QG.Canonical.Null.patch H (P.D θ.val) P.layer.range (P.disks d), rfl⟩)
    hLines centre hCentre hPair

end QG.Scalar.Measurements.Stations
