import QG.Scalar.Fields.Flight.Grazing.FlightGrazingCongr
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingOn
import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Fields.Flight.Instruments.FlightShiftCompact
import QG.Scalar.Measurements.Stations.Writing.StationGrazingLimit
import QG.Scalar.Measurements.Stations.Writing.StationGrazingReturn

/-! Strong precompactness of all returned endpoint quadratures of
bounded coefficient size, even with changing physical frames. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition QG.Approximation Canonical.StationFlags
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private literalGrazing_linearCut from QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} (w : Field x)

def flightGrazingOperators (n : ℕ) (cap B : ℝ) (K : Set Amp) : Set (Op x.H) :=
  {A | ∃ (T : OscFrame w (Fin n)) (P : Op x.H) (g : AxisIndex (Fin n) → Amp)
    (U : Unitary x.H x.H) (d : Fin n → Bool → ℝ),
    Shift (fun i => g (i,false)) (fun i => g (i,true)) ∧ (∀ j, g j ∈ K) ∧
    (∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v)) ∧
    (∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ cap then T.V a z else 0) ∧
    ‖grazingQuadratureVector d‖ ≤ B ∧ A = pullOp U (grazingCompression T P cap d)}

private theorem boundedQuadrature {n : ℕ} {B : ℝ} (d : Fin n → Bool → ℝ)
    (h : ‖grazingQuadratureVector d‖ ≤ B) (i : Fin n) (b : Bool) :
    d i b ∈ Icc (-(2*B)) (2*B) := by
  have hb := (norm_nonneg _).trans h
  have hSum := Finset.single_le_sum (f := fun k => (d k false)^2 + (d k true)^2)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  have hNorm := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [grazingQuadratureVector_norm_sq] at hNorm
  apply abs_le.mp
  have hd : (d i b)^2 ≤ 2 * B^2 := by
    cases b <;> linarith [sq_nonneg (d i false),sq_nonneg (d i true)]
  nlinarith [sq_abs (d i b),abs_nonneg (d i b)]

/-- Identify the whole sequence on one physical number frame, then
apply the moving-axis theorem on that frame. -/
theorem flight_grazing_compact
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (n : ℕ) {cap B : ℝ} (hc : 0 ≤ cap) (hb : 0 ≤ B) {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hv : ∀ f ∈ K, Amplitude f) :
    FlightCompactOperators (flightGrazingOperators w n cap B K) := by
  classical
  constructor
  · refine ⟨2 * B * Real.sqrt cap,by positivity,?_⟩
    rintro _ ⟨T,P,g,U,d,_,_,_,hP,hD,rfl⟩
    refine (stationPullNorm _ _).trans ((grazingCompression_sharp_norm T P cap hc hP d).trans ?_)
    gcongr
  intro f hf
  choose T P g U d hShift hMem hU hP hd hEq using hf
  obtain ⟨q,hq,σ,hσ,hLim⟩ := flight_shift_compact g hShift hK hv hMem
  let D : Set (Fin n → Bool → ℝ) := {z | ∀ i b, z i b ∈ Icc (-(2*B)) (2*B)}
  have hD : IsCompact D :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨u,_,τ,hτ,hCoeffs⟩ := hD.tendsto_subseq (x := d ∘ σ)
    (fun k => boundedQuadrature _ (hd (σ k)))
  let ρ := σ ∘ τ
  obtain ⟨R,hR⟩ := stationGrazingReturn a F basis hx (T 0) q hq
  choose V hV using fun k => stationGrazingReturn a F basis hx (T 0) (g (ρ k)) (hShift (ρ k))
  let X := grazingCompression (T 0) (P 0) cap
  have hFixed := literalGrazing_linearCut (T 0) (P 0) cap
  have hMatch (k : ℕ) : pullOp (V k) (X (d (ρ k))) = f (ρ k) := by
    rw [hEq (ρ k)]
    exact flight_grazing_congr (hV k) (hU (ρ k)) (hP 0) (hP (ρ k))
      (hFixed _) (literalGrazing_linearCut _ _ _ _)
  refine ⟨pullOp R (X u),ρ,hσ.comp hτ,fun v => ?_⟩
  have hAxis (j : AxisIndex (Fin n)) :
      Tendsto (fun k => normAmp (g (ρ k) j - q j)) atTop (𝓝 0) :=
    (hLim j).comp hτ.tendsto_atTop
  have h := stationGrazingLimit hq (Eventually.of_forall (fun k => hShift (ρ k))) hAxis hR
    (Eventually.of_forall hV) (hP 0) (hFixed u)
    (Eventually.of_forall (fun k => hFixed (d (ρ k)))) hCoeffs v
  exact h.congr fun k => DFunLike.congr_fun (hMatch k) v

end QG.Scalar.Fields
