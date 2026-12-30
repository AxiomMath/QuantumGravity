import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerEnds
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

/-! The exact two additions separated by an inner-colour flight. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c}

/-- Comoving ideal word. Each shear impulse is conjugated by the same
two-colour rotation. The signed flight in between is free. -/
def innerPulse (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) (T : ℝ) (f : Amp) (L b : ℝ) (v : x.H.E) : x.H.E :=
  let V := x.F.scaling L
  let first := A.W S B ((L*b) • dilate L f)
  let last := rareReturnOutgoingClosingLast A S B T f L b
  V.symm (Z (last (Z.symm (x.F.free (L*T) (Z (first (Z.symm (V v))))))))

/-- The final change of coordinates for an ideal word, in the comoving
outgoing representation, with the energy map optional at the caller. -/
def innerIdentification (x : Realized c) (Z U : Unitary x.H x.H) (L : ℝ) : Unitary x.H x.H :=
  ((x.F.scaling L).trans Z.symm).trans (U.trans (x.F.scaling L).symm)

private theorem pulse_cut_exact (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    let f := amplitude c.hbar z
    let u := rareReturnOutgoingClosingInput A S B f L b v
    let last := rareReturnOutgoingClosingLast A S B T f L b
    exitRun w (closingPulse c T z hz) L b (x.F.scaling L v) =
      x.J (last (rareReturnOutgoingClosingWait S T L u)) := by
  intro f u last
  let entry := x.J.symm (x.F.scaling L v)
  let a := (L*b) • dilate L f
  let t := L*T
  let F := (S.fock c.hbar).free t
  have ha : Amplitude a := line_valid (dilate_valid hL hz.1) _
  have h := rareReturn_closing_installed_wait_defect w A S B hx z hz T hL b entry
  have hEntry : x.J entry = x.F.scaling L v := x.J.apply_symm_apply _
  have hFree := A.closing_free_wait S B t ha entry
  change last (F u) = _ at hFree
  change exitRun w (closingPulse c T z hz) L b (x.J entry) =
    x.J ((A.twist S B (shift (freeFlight t a))).symm (F (A.twist S B (shift a) entry)) +
      last (rareReturnOutgoingClosingWait S T L u - F u)) at h
  rwa [hEntry, ← hFree, ← map_add, add_sub_cancel] at h

/-- Only the initial inverse identification and the exact first wait
enter this estimate. All maps to the left are applied as isometries. -/
theorem innerPulse_distance (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (Z : Unitary x.H x.H) {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    let f := amplitude c.hbar z
    let u := rareReturnOutgoingClosingInput A S B f L b v
    let U := exitRun w (closingPulse c T z hz) L b
    let Y := innerPulse x A S B Z T f L b v
    let V := x.F.scaling L
    ‖V.symm (U (V v)) - innerIdentification x Z x.J L Y‖ ≤
      ‖rareReturnOutgoingClosingWait S T L u - Z.symm (x.F.free (L*T) (Z u))‖ +
        ‖x.J.symm (V v)-Z.symm (V v)‖ := by
  intro f u U Y V
  let last := rareReturnOutgoingClosingLast A S B T f L b
  let first := A.W S B ((L*b) • dilate L f)
  let q (a : x.H.E) := Z.symm (x.F.free (L*T) (Z a))
  let p := first (Z.symm (V v))
  have hId : innerIdentification x Z x.J L Y = V.symm (x.J (last (q p))) := by
    simp only [Y,innerPulse,innerIdentification,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hCut : U (V v) = x.J (last (rareReturnOutgoingClosingWait S T L u)) :=
    pulse_cut_exact w A S B hx T z hz hL b v
  rw [hId,hCut,← map_sub,V.symm.norm_map,← map_sub,x.J.norm_map,← map_sub,last.norm_map]
  refine (show ‖rareReturnOutgoingClosingWait S T L u - q p‖ ≤
    ‖rareReturnOutgoingClosingWait S T L u - q u‖ + ‖q u - q p‖ by
      simpa only [dist_eq_norm] using
        dist_triangle (rareReturnOutgoingClosingWait S T L u) (q u) (q p)).trans ?_
  refine add_le_add le_rfl (le_of_eq ?_)
  dsimp only [q]
  rw [← map_sub,Z.symm.norm_map,← map_sub,Scattering.free_norm,← map_sub,Z.norm_map]
  change ‖first (x.J.symm (V v))-first (Z.symm (V v))‖ = _
  rw [← map_sub, first.norm_map]

/-- Move the inverse comparison to the desired model output before
taking a norm. The outgoing column need only have a second graph. -/
theorem innerIdentification_difference (Z U : Unitary x.H x.H) (L : ℝ) (v : x.H.E) :
    let V := x.F.scaling L
    ‖innerIdentification x Z U L v - v‖ = ‖U.symm (V v)-Z.symm (V v)‖ := by
  intro V
  rw [← V.norm_map, map_sub]
  change ‖V (V.symm (U (Z.symm (V v)))) - _‖ = _
  rw [V.apply_symm_apply, ← U.symm.norm_map, map_sub, U.symm_apply_apply, norm_sub_rev]

end QG.Scalar.Dynamics.Radiation
