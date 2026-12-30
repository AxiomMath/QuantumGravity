import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDirect
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeStep
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLowerRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDriftRate

/-! At each step one power is gained simultaneously on every fixed
polynomial. The constants may depend on that polynomial. There is no
need to differentiate any of the errors in the generator equation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Z₀" => (Complex.I • (1 : Matrix Axis Axis ℂ))
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

local notation "Readout" => (Slots) →L[ℂ] ℂ

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set (Param × ℝ)} {L : (Param × ℝ) → Symbol} {c : Space3 → ℂ}
    {K : Set E} {q : Ξ → E} {l d : Ξ → ℝ} {b : ℝ} {m N : ℕ}
    {G : Component → Component → Fin (N+1) → (Param × ℝ) → Symbol}
    {J : E × ℝ → (Param × ℝ) × Phase} {v : E × ℝ → ℝ × Space3}

theorem flight_frame_time_iteration_ne
    (hK : IsCompact K) (hq : ∀ x, q x ∈ K) (hb : 0 < b)
    (hl : ∀ x, 1 ≤ l x) (hd : ∀ x, (l x)^2 ≤ d x)
    (hI : IsOpen I) (hL : FlightFrameSeparable I L c)
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (hJ : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ J t)
    (hJI : ∀ t ∈ K ×ˢ Icc 0 b, (J t).1 ∈ I)
    (hv : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ v t)
    {H : E × ℝ → ℝ} (hH : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H t)
    (hne : ∀ t ∈ K ×ˢ Icc 0 b, H t ≠ 0)
    (Z : Ξ → ℝ → Readout)
    (h : ∀ (P : Poly) (a : Component), ∃ C ≥ (0:ℝ), ∀ x, ∀ s ∈ Icc 0 b,
      let u := fun r => Z x r (Pi.single a
        (flightFrameTimeCarrier (l x) (J (q x,r)).2.1 (J (q x,r)).2.2 P))
      let w := flightFrameTimeForcing L G m (l x) P a (J (q x,s)) (v (q x,s))
      ‖u s‖ ≤ C ∧ ∃ e : ℂ, ‖e‖ ≤ C * ((l x)⁻¹)^m ∧ HasDerivAt u
        (Complex.I * ((d x * H (q x,s):ℝ):ℂ) * u s + (l x:ℂ) * Z x s w + e) s) :
    ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l b m (fun x s =>
      Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P))) := by
  let u (P : Poly) (a : Component) (x : Ξ) (s : ℝ) :=
    Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P))
  suffices ∀ n ≤ m, ∀ P a, FlightFrameTimeRate K q l b n (u P a) from this m le_rfl
  intro n
  induction n with
  | zero =>
    intro _ P a
    obtain ⟨C,hC,point⟩ := h P a
    refine FlightFrameTimeRate.of_bound hK hq hb ?_ hC ?_
    · intro x s hs
      obtain ⟨_,_,der⟩ := (point x s hs).2
      exact der.continuousAt.continuousWithinAt
    · intro x s hs
      rw [pow_zero,mul_one]
      exact (point x s hs).1
  | succ n ih =>
    intro hn P a
    have hPrev := ih (Nat.le_of_succ_le hn)
    have drift := FlightFrameTimeRate.drift hq hb J hv Z hPrev P a
    have lower := FlightFrameTimeRate.lower hq hb hl hI hL hG hJ hJI Z hPrev (m+1) P a
    have scale (p) (hp : p ∈ K ×ˢ Icc 0 b) :
        ContDiffAt ℝ ∞ (fun t => ((v t).1:ℂ) * Complex.I) p :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hv p hp).fst).mul contDiffAt_const
    let w := fun x s => Z x s (flightFrameTimeForcing L G m (l x) P a (J (q x,s)) (v (q x,s)))
    have forcing : FlightFrameTimeRate K q l b n w := by
      simpa only [w,flightFrameTimeForcing,map_add,map_smul,smul_eq_mul,mul_assoc] using
        drift.add (lower.mul hq scale) hq hb
    obtain ⟨C,hC,point⟩ := h P a
    exact (hPrev P a).step_ne forcing hK hq hb hl hd hH hne hC
      (Nat.le_of_succ_le hn) (fun x s hs => (point x s hs).2)

theorem flight_frame_time_iteration
    (hK : IsCompact K) (hq : ∀ x, q x ∈ K) (hb : 0 < b)
    (hl : ∀ x, 1 ≤ l x) (hd : ∀ x, (l x)^2 ≤ d x)
    (hI : IsOpen I) (hL : FlightFrameSeparable I L c)
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (hJ : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ J t)
    (hJI : ∀ t ∈ K ×ˢ Icc 0 b, (J t).1 ∈ I)
    (hv : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ v t)
    {H : E × ℝ → ℝ} (hH : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H t)
    (hpos : ∀ t ∈ K ×ˢ Icc 0 b, 0 < H t)
    (Z : Ξ → ℝ → Readout)
    (h : ∀ (P : Poly) (a : Component), ∃ C ≥ (0:ℝ), ∀ x, ∀ s ∈ Icc 0 b,
      let u := fun r => Z x r (Pi.single a
        (flightFrameTimeCarrier (l x) (J (q x,r)).2.1 (J (q x,r)).2.2 P))
      let w := flightFrameTimeForcing L G m (l x) P a (J (q x,s)) (v (q x,s))
      ‖u s‖ ≤ C ∧ ∃ e : ℂ, ‖e‖ ≤ C * ((l x)⁻¹)^m ∧ HasDerivAt u
        (Complex.I * ((d x * H (q x,s):ℝ):ℂ) * u s + (l x:ℂ) * Z x s w + e) s) :
    ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l b m (fun x s =>
      Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P))) := by
  exact flight_frame_time_iteration_ne hK hq hb hl hd hI hL hG hJ hJI hv hH
    (fun t ht => (hpos t ht).ne') Z h

end QG.Scalar.Fields
