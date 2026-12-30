import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAdjoint
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDual
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

/-! The actual signed March load gives the complex adjoint equation
at every differentiable choice of the test column and date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)


set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {K T s r l : ℝ} {x v : Amp} {t : ℝ → ℝ} {A : Cut}
  {V : In} {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor} {θ : Param}

def flightFrameTimeUndo (p : Time → Function3) (a : Param → List (ℝ → Factor))
    (θ : Param) (t : ℝ) : FrameOp :=
  flightFrameInverse (pilotGrazingLogOp (p (θ,t))) ((a θ).map fun f => f t)

def flightFrameTimeTest (F : EinsteinFlow c) (x v : Amp) (A : Cut)
    (V : In) (W : ℝ → FrameOp) (t : ℝ) : (Slots) →L[ℂ] ℂ :=
  StrongDual.extendRCLike (flightFrameTimeRow F x v A V W t)

private theorem time_generator_phase (l : ℝ) (H : Symbol)
    (D : Component → Component → Fin (N+1) → Symbol) (a : ℂ) (u : Slots) :
    flightFrameGeneratorOp l H D (a • u) = a • flightFrameGeneratorOp l H D u := by
  funext i
  simp only [flightFrameGeneratorOp,Pi.smul_apply,map_smul,smul_add,Finset.smul_sum]
  rw [smul_comm ((l:ℂ)^2) a]

theorem flight_frame_time_transport (hF : F.TangentInterval K x T) (hv : AmpCore c v)
    (hb : CoreOperator c K (fun v => F.tangent x v (t s)))
    (ht : |t s| < T) (ht' : HasDerivAt t r s) (hl : 1 ≤ l)
    (hA : ∀ u, let f := toAmp c (flightFrameRestore c l u)
      Amplitude f ∧ A u = ampLp f)
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    (G : Component → Component → Fin (N+1) → Time → Symbol) (htI : (θ,t s) ∈ I)
    {z : ℝ → Slots} {z' : Slots} (hz : HasDerivAt z z' s)
    {D : ℝ} (herr : ∀ a : ℂ, ‖a‖ = 1 →
      let w := pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p (θ,t s) l (a • z s)
      let d := flightFrameRestore c l w.2 -
        vectorField (F.gradient.linearization (F.flow x (t s)) (flightFrameRestore c l w.1))
      Amplitude (toAmp c d) ∧ normAmp (toAmp c d) ≤ D) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g) θ
    let Z := flightFrameTimeTest F x v A V W
    let H := flightFrameGeneratorOp l (flightFrameFrequency F χ (θ,t s))
      (fun i j k => G i j k (θ,t s)) (z s)
    ∃ e : ℂ, ‖e‖ ≤ 2 * (K * normAmp (toAmp c v) * D) ∧
      HasDerivAt (fun b => Z (t b) (z b))
        (Z (t s) (z' + r • (Complex.I • H)) + (r : ℂ) * e) s := by
  intro W Z H
  refine flight_frame_time_dual
    (f := fun b => flightFrameTimeRow F x v A V W (t b))
    (u := z) (w := z' + r • (Complex.I • H)) ?_
  intro a ha
  obtain ⟨hW,_,col⟩ := flight_frame_time_column F χ hI hp hg V G htI
  obtain ⟨hd,hD⟩ := herr a ha
  obtain ⟨e,he,h⟩ := flight_frame_time_adjoint hF hv hb ht ht' hl hA hW
    (hz.const_smul a) (col l (a • z s)) hd
  have hK : 0 ≤ K * normAmp (toAmp c v) :=
    (norm_nonneg (ampLp (toAmp c (F.tangent x v (t s))))).trans
      ((ampLp_norm (hb.maps _ hv).2).trans_le (hb.bound _ hv))
  refine ⟨e,he.trans (mul_le_mul_of_nonneg_left hD hK),?_⟩
  rw [time_generator_phase,smul_comm Complex.I a,smul_comm r a,← smul_add] at h
  exact h

end QG.Scalar.Fields
