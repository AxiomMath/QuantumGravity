import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTransport
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSymplectic
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOperator
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTail

/-! Uniform, fixed-band adjoint comparisons for the two temporal
windows, including the uncut physical endpoint at every signed date. -/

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

open scoped InnerProductSpace
open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

/-- A single spectral cutoff at each scale. -/
def flightFrameTimeCut (c : Constants) (l : ℝ) : Cut :=
  (flight_frame_time_band c l).choose

theorem flight_frame_time_cut (c : Constants) (l : ℝ) :
    ‖flightFrameTimeCut c l‖ ≤ 1 ∧
      ∀ u, let f := toAmp c (flightFrameRestore c l u)
        Amplitude f ∧ flightFrameTimeCut c l u = ampLp f :=
  (flight_frame_time_band c l).choose_spec

theorem flight_frame_time_frame (hI : IsOpen I)
    (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {K : Set (Time)} (hK : IsCompact K) (hKI : K ⊆ I) :
    let a := pilotGrazingCorrections g
    let W := flightFrameTimeUndo p a
    ∃ D ≥ (1:ℝ), ∀ θ t, (θ,t) ∈ K →
      ‖W θ t‖ ≤ D ∧
      (∀ u, W θ t u = stationWaveUndo (pilotGrazingLogOp (p (θ,t)))
        ((a θ).map fun f => f t) u) ∧
      (∀ u v, (⟪W θ t u,W θ t v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
        Function.Surjective (W θ t) := by
  intro a W
  obtain ⟨D,hD,hWd⟩ := (flight_frame_time_operator hI hp hg).2 K hK hKI
  choose C hC hBound using fun i =>
    pilotGrazingQuantizedShift hI hK hKI (b := 1) zero_le_one (Nat.succ_pos _) (hg i)
  refine ⟨D,hD,?_⟩
  intro θ t ht
  have hf : ∀ d ∈ (a θ).map (fun f => f t), FlightFrameFactor 1 (∑ i, C i) d := by
    simp only [a,pilotGrazingCorrections,List.map_map]
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    have hi : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (fun j _ => zero_le_one.trans (hC j)) (Finset.mem_univ i)
    exact ((hBound i θ t ht).1.mono hi).1
  exact ⟨hWd _ ht,fun u => frame_inverse_apply _ _ u,
    flight_frame_time_symplectic hI hp (hKI ht) hf⟩

/-- Fixed generator, ordered frame and physical tangent. The derivative
cost controls both signs of the test, including at the endpoints of
the compact interval. -/
def FlightFrameTimeFlow (F : EinsteinFlow c) (χ : Test) (x : Amp)
    (V : In) (W : ℝ → FrameOp) (G : Component → Component → Fin (N+1) → Time → Symbol)
    (θ : Param) (σ D : ℝ) (m M : ℕ) : Prop :=
  ∀ t, |t| ≤ σ → ∀ {l : ℝ}, 2 ≤ l →
    let A := flightFrameTimeCut c l
    (∀ v, AmpCore c v →
      ‖flightFrameTimeTest F x v A V W t‖ ≤ D * normAmp (toAmp c v)) ∧
    ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 → ∀ {L : ℝ}, 0 ≤ L →
      (∀ u : Slots, (∀ i, FlightFrameMoment l k M (u i) L) →
        ‖A (W t (V u)) - (W t (V u)).val‖ ≤ D*L*(l⁻¹)^m) ∧
      ∀ v, AmpCore c v → ∀ {s r : ℝ} {T : ℝ → ℝ}, T s = t → HasDerivAt T r s →
      ∀ {z : ℝ → Slots} {z' : Slots}, HasDerivAt z z' s →
        (∀ i, FlightFrameMoment l k M (z s i) L) →
        let Z := flightFrameTimeTest F x v A V W
        let H := flightFrameGeneratorOp l (flightFrameFrequency F χ (θ,t))
          (fun i j a => G i j a (θ,t)) (z s)
        ∃ e : ℂ, ‖e‖ ≤ D * normAmp (toAmp c v) * L * (l⁻¹)^m ∧
          HasDerivAt (fun b => Z (T b) (z b))
            (Z t (z' + r • (Complex.I • H)) + (r : ℂ) * e) s

end QG.Scalar.Fields
