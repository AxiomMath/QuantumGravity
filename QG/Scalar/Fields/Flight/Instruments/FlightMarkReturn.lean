import QG.Scalar.Fields.Flight.Instruments.FlightFrameColumns
import QG.Scalar.Fields.Flight.Instruments.FlightLines
import QG.Scalar.Fields.Flight.Instruments.FlightReturnedLine

/-! Return the full finite mark frame and identify its ordinary Weyl lines. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Approximation Witness Canonical.StationFlags Canonical.Stations
open QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open private physicalSectors physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem flight_mark_return {c : Constants} {x : Realized c} {w : Field x}
    (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (g : AxisIndex ι → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true))) :
    ∃ U : Unitary x.H x.H, ∀ j (t : ℝ) v,
      w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q := T.q ∘ e.symm
  let p := T.p ∘ e.symm
  let q' := fun i => g (e.symm i, false)
  let p' := fun i => g (e.symm i, true)
  have hT : Shift q p := shift_reindex e.symm T.skew
  have hg' : Shift q' p' := shift_reindex e.symm hg
  obtain ⟨U, hU⟩ := stationPlane_match_infinite
    (ordinaryPlane S hg') (physicalPlane a S basis hx w hT)
    (stationPlane_ordinary_infinite S basis hg')
    (stationPlane_physical_infinite a S basis hx w hT)
  have hF : x.F.D = S.displacement := by
    unfold Realized.F
    rw [hx]
    rfl
  refine ⟨U, ?_⟩
  rintro ⟨i, s⟩ t v
  rw [hF]
  cases s
  · have h := hU (WithLp.toLp 2 (EuclideanSpace.single (e i) t, 0)) v
    change w.W (planeAmp q p _) (U v) = U (S.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_q_axis, planeAmp_q_axis] at h
    simpa only [Canonical.StationFlags.axis, q, q', Function.comp_apply, e.symm_apply_apply, Bool.false_eq_true,
      ite_false] using h
  · have h := hU (WithLp.toLp 2 (0, EuclideanSpace.single (e i) t)) v
    change w.W (planeAmp q p _) (U v) = U (S.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_p_axis, planeAmp_p_axis] at h
    simpa only [Canonical.StationFlags.axis, p, p', Function.comp_apply, e.symm_apply_apply, ite_true] using h

theorem flight_mark_line {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f) (t : ℝ) (v : x.H.E) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ θ ∈ Metric.closedBall p B.r, ∀ s ∈ Icc (-τ) τ, ∀ g : Amp, Amplitude g →
        let f := (S [(B.z θ,s)]).direct g
        f ∈ K → FlightZeroMean f →
        ‖(QG.Scalar.Laboratory.faceFlight w (B.z θ) l s).pull (unitaryOp (w.W (t • dilate l f))) v -
          x.F.D (t • g) v‖ ≤ ε := by
  intro ε hε
  filter_upwards [h.2 t {v} isCompact_singleton ε hε] with l hAt
  intro θ hθ s hs g hg f hf hz
  let T := S [(B.z θ,s)]
  have hfValid := hv f hf
  obtain ⟨hPhysical, hOrdinary⟩ := flight_inverse_line w T l hfValid t
  have hReturn : x.F.D (t • T.inverse f) = x.F.D (t • g) := by
    have hInv := line_valid (mapValid T.continuous.2 hfValid) t
    have hg' := line_valid hg t
    rw [physicalWeyl_eq x.F hInv, physicalWeyl_eq x.F hg']
    apply (physicalSectors x.F).displacement_congr hInv hg'
    have hEq : T.inverse f =ᵐ[volume] g := (T.onto g hg).2
    exact hEq.fun_comp (t • ·)
  have hBound := (hAt (⟨θ,hθ⟩,⟨s,hs⟩) f hf hz v (mem_singleton _)).1
  change ‖(QG.Scalar.Laboratory.faceFlight w (B.z θ) l s).pull (unitaryOp (w.W (dilate l (t • f)))) v -
    x.F.D (T.inverse (t • f)) v‖ ≤ ε at hBound
  simpa only [hPhysical, hOrdinary, hReturn] using hBound

end QG.Scalar.Fields
