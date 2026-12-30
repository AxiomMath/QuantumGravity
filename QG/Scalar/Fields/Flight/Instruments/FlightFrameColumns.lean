import QG.Scalar.Fields.Operators.Reindex
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotColumnGauge
import QG.Scalar.Measurements.Stations.Readout.StationReturn
import QG.Scalar.Fields.Operators.Extension

/-! Match complete physical occupation frames and lift a partial return
while keeping the laboratory equipment fixed. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Approximation
open Canonical.StationFlags Canonical.Stations
open QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory.NativePilotAdmission (pilotColumns_of_stone)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- One unitary matches every Weyl line, and its action on each number
column uses the same unitary on the spectator. -/
theorem flight_frame_columns {c : Constants} {x : Realized c} {w : Field x}
    (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {ι : Type} [Fintype ι] (T T' : OscFrame w ι) :
    ∃ U : Unitary x.H x.H,
      (∀ j (t : ℝ) v, w.W (t • axis T' j) (U v) = U (w.W (t • axis T j) v)) ∧
      ∃ V : Unitary T.rem T'.rem, ∀ n v, U (T.V n v) = T'.V n (V v) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : Fin (Fintype.card ι) → Amp := T.q ∘ e.symm
  let p : Fin (Fintype.card ι) → Amp := T.p ∘ e.symm
  let q' : Fin (Fintype.card ι) → Amp := T'.q ∘ e.symm
  let p' : Fin (Fintype.card ι) → Amp := T'.p ∘ e.symm
  have hT : Shift q p := shift_reindex e.symm T.skew
  have hT' : Shift q' p' := shift_reindex e.symm T'.skew
  obtain ⟨U, hU⟩ := stationPlane_match_infinite
    (physicalPlane a S basis hx w hT) (physicalPlane a S basis hx w hT')
    (stationPlane_physical_infinite a S basis hx w hT)
    (stationPlane_physical_infinite a S basis hx w hT')
  have hAxes (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
      w.W (t • axis T' j) (U v) = U (w.W (t • axis T j) v) := by
    rcases j with ⟨i, s⟩
    cases s
    · have h := hU (WithLp.toLp 2 (EuclideanSpace.single (e i) t, 0)) v
      change w.W (planeAmp q' p' _) (U v) = U (w.W (planeAmp q p _) v) at h
      rw [planeAmp_q_axis, planeAmp_q_axis] at h
      simpa only [Canonical.StationFlags.axis, q, q', Function.comp_apply, e.symm_apply_apply,
        Bool.false_eq_true, ite_false] using h
    · have h := hU (WithLp.toLp 2 (0, EuclideanSpace.single (e i) t)) v
      change w.W (planeAmp q' p' _) (U v) = U (w.W (planeAmp q p _) v) at h
      rw [planeAmp_p_axis, planeAmp_p_axis] at h
      simpa only [Canonical.StationFlags.axis, p, p', Function.comp_apply, e.symm_apply_apply, ite_true] using h
  refine ⟨U, hAxes, pilotColumns_of_stone T T'.toColumns U
    (fun i => w.Φ (T'.q i)) (fun i => w.Φ (T'.p i)) ?_ ?_ T'.numbers⟩
  · intro i
    exact stone_law (w.physical _ (T.skew.1 i).1) (w.physical _ (T'.skew.1 i).1) U
      (hAxes (i, false))
  · intro i
    exact stone_law (w.physical _ (T.skew.1 i).2) (w.physical _ (T'.skew.1 i).2) U
      (hAxes (i, true))

/-- Match any prescribed canonical shift on the selected axes and lift
the intertwiner by the identity on the apparatus equipment. -/
theorem flight_partial_return {c : Constants} {x : Realized c} {w : Field x}
    (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {ι : Type} [Fintype ι] (lab : Apparatus x) (T : OscFrame w ι)
    (I : Finset ι) (g : AxisIndex ↥I → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true))) :
    Nonempty (Return lab T I (fun _ => g)) := by
  let e : ↥I ≃ Fin (Fintype.card ↥I) := Fintype.equivFin ↥I
  let q : Fin (Fintype.card ↥I) → Amp := fun i => T.q (e.symm i).val
  let p : Fin (Fintype.card ↥I) → Amp := fun i => T.p (e.symm i).val
  let q' : Fin (Fintype.card ↥I) → Amp := fun i => g (e.symm i, false)
  let p' : Fin (Fintype.card ↥I) → Amp := fun i => g (e.symm i, true)
  have hRestricted : Shift (fun i : ↥I => T.q i.val) (fun i : ↥I => T.p i.val) := by
    refine ⟨fun i => T.skew.1 i.val, fun i j => ?_⟩
    simpa only [Subtype.ext_iff] using T.skew.2 i.val j.val
  have hT : Shift q p := shift_reindex e.symm hRestricted
  have hg' : Shift q' p' := shift_reindex e.symm hg
  obtain ⟨U, hU⟩ := stationPlane_match_infinite
    (ordinaryPlane S hg') (physicalPlane a S basis hx w hT)
    (stationPlane_ordinary_infinite S basis hg')
    (stationPlane_physical_infinite a S basis hx w hT)
  have hF : x.F.D = S.displacement := by
    unfold Realized.F
    rw [hx]
    rfl
  apply stationReturn_lift lab T I (fun _ => g) U
  rintro ⟨i, s⟩ t v
  rw [hF]
  cases s
  · have h := hU (WithLp.toLp 2 (EuclideanSpace.single (e i) t, 0)) v
    change w.W (planeAmp q p _) (U v) = U (S.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_q_axis, planeAmp_q_axis] at h
    simpa only [Canonical.StationFlags.axis, q, q', e.symm_apply_apply, Bool.false_eq_true, ite_false] using h
  · have h := hU (WithLp.toLp 2 (0, EuclideanSpace.single (e i) t)) v
    change w.W (planeAmp q p _) (U v) = U (S.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_p_axis, planeAmp_p_axis] at h
    simpa only [Canonical.StationFlags.axis, p, p', e.symm_apply_apply, ite_true] using h

end QG.Scalar.Fields
