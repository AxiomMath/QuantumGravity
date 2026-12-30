import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRead
import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered

/-! The physical lapse and first conformal derivatives vary smoothly
in the mark as well as the signed quotient coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint}

open QG.Scalar.Laboratory.PilotGrazingNewtonMargin Canonical.BH.FractionSymbol
open private singletonPsi singletonConformal singletonLapse singleton_margins
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedIncoming_auxiliarySlot_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered

theorem flight_frame_time_fiber {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H → ℝ} {p : E × H}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContDiffAt ℝ ∞ (fun q : E × H => fderiv ℝ (f q.1) q.2) p := by
  have h' : ContDiffAt ℝ ∞ (Function.uncurry (fun q : E × H => f q.1)) (p,p.2) :=
    h.comp (f := fun q : (E × H) × H => (q.1.1,q.2))
      (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (f := fun q : E × H => f q.1) (g := Prod.snd) h' contDiffAt_snd (by simp)

def flightFrameTimeCoefficients (e : Canonical.Background x) (z : Label)
    (p : QuotientPoint) : ℝ × ℝ × ℝ :=
  let ψ := singletonPsi e z
  let N := singletonLapse e z p
  ((p.2 + 4*p.2^2 * fderiv ℝ ψ p (0,1) / ψ p) / N,
    (4*p.2^2 * fderiv ℝ ψ p (1,0) / ψ p) / N, p.2^2 / N)

theorem flight_frame_time_profiles (B : SeedBox e hχ b τ center)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {p : QuotientPoint} (ht : p.1 ∈ Ioo (-τ) τ) :
    ContDiffAt ℝ ∞ (fun q : Param × QuotientPoint =>
      flightFrameTimeCoefficients e (B.z q.1) q.2) (θ,p) := by
  let V := (B.V ∩ {v : Param | 0 < v.1}) ×ˢ Ioo (-τ) τ
  let y := fun q : Param × ℝ => e.flow (energyData c (B.z q.1)) q.2
  have hV : IsOpen V := (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_Ioo
  have hq : (θ,p.1) ∈ V := ⟨⟨B.covers hθ,B.pilot_positive hθ⟩,ht⟩
  obtain ⟨data,regular⟩ := flight_frame_regular B
  have hB (q) (hq : q ∈ V) : inBall E.radius (y q) :=
    ⟨(data q hq).1.1,(data q hq).1.2.trans_le hRadius⟩
  let S := fun q : Param × QuotientPoint => ((q.1,q.2.1),q.2.2)
  have hS : ContDiff ℝ ∞ S := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have slot (i : AuxiliarySlot) :
      ContDiffAt ℝ ∞ (fun q : Param × QuotientPoint =>
        auxiliarySlot (e.lift (Canonical.segment e [(B.z q.1,0)] 0 q.2.1)) i
          (radialPoint q.2.2)) (θ,p) := by
    have h := seedIncoming_auxiliarySlot_smooth E y V hB
      (fun q hq => (data q hq).2) regular i
    have hs := (h.contDiffAt ((hV.prod isOpen_univ).mem_nhds
      (show S (θ,p) ∈ V ×ˢ (univ : Set ℝ) from ⟨hq,mem_univ _⟩))).comp (θ,p) hS.contDiffAt
    simpa [Function.comp_def,S,y,Canonical.segment,Canonical.restart,Canonical.follow,hLift] using hs
  obtain ⟨A,_⟩ := B.spherical θ
  have ht' : p.1 ∈ (B.D θ).slab := by rw [B.slab]; exact ht
  obtain ⟨hP,hN⟩ := singleton_margins A p ⟨ht',mem_univ _⟩
  let ψ := fun q : Param × QuotientPoint => singletonPsi e (B.z q.1) q.2
  let N := fun q : Param × QuotientPoint => singletonLapse e (B.z q.1) q.2
  have hConf : ContDiffAt ℝ ∞ (fun q : Param × QuotientPoint =>
      singletonConformal e (B.z q.1) q.2) (θ,p) :=
    contDiffAt_const.add (slot (false,none))
  have hψ : ContDiffAt ℝ ∞ ψ (θ,p) := hConf.rpow_const_of_ne hP.ne'
  have hψ₀ : 0 < ψ (θ,p) := Real.rpow_pos_of_pos hP _
  have hlapse : ContDiffAt ℝ ∞ N (θ,p) := contDiffAt_const.add (slot (true,none))
  have hDer : ContDiffAt ℝ ∞ (fun q : Param × QuotientPoint =>
      fderiv ℝ (singletonPsi e (B.z q.1)) q.2) (θ,p) := by
    exact flight_frame_time_fiber (f := fun v => singletonPsi e (B.z v)) hψ
  have hTerm (v : QuotientPoint) :
      ContDiffAt ℝ ∞ (fun q : Param × QuotientPoint =>
        4*q.2.2^2 * fderiv ℝ (singletonPsi e (B.z q.1)) q.2 v / ψ q) (θ,p) :=
    ((contDiffAt_const.mul (contDiffAt_snd.snd.pow 2)).mul
      (hDer.clm_apply contDiffAt_const)).div hψ hψ₀.ne'
  exact ((contDiffAt_snd.snd.add (hTerm (0,1))).div hlapse hN.ne').prodMk
    (((hTerm (1,0)).div hlapse hN.ne').prodMk ((contDiffAt_snd.snd.pow 2).div hlapse hN.ne'))

end QG.Scalar.Fields
