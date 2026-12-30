import QG.Scalar.Fields.Flight.Instruments.FlightPilotOperators
import QG.Scalar.Fields.Flight.Instruments.FlightRimIdle

/-! Both powers of every active physical pilot insertion on an arbitrary
compact input set. The ordinary images are enclosed before choosing the
accuracy or a physical realization. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record prefixRecord probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}

theorem flight_pilot_insertions
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (D : Canonical.PilotSettings.Design) (m N : ℕ)
    {C₀ M : ℝ} (hC : 0 ≤ C₀) (hM : 0 ≤ M)
    {J Y : Hilbert} (Q : Split x.H J Y) {V : Set Y.E} (hV : IsCompact V) :
    let P := B.prior hτ A I hI
    ∃ L ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ (T : PilotPlan w P N l C₀)
      (β : P.box) (i : Fin 6) (r : Record),
      T.design = D → (T.arms i r).P ≤ m → FlightPilotAxes T K i r →
      FlightPilotCoefficients T M i r →
      ∀ X, FlightPilotReference S T β i r X → ∀ s ∈ tsupport (T.arms i r).h,
        let Y₀ := flightPilotCut (P.z β.val) (T.arms i r) Q s
        let Z := Q.left.pull (X s)
        ‖Y₀‖ ≤ L ∧ ∀ v ∈ V, ‖Y₀ v - Z v‖ ≤ ε ∧ ‖(Y₀^2) v - (Z^2) v‖ ≤ ε := by
  intro P
  have hc := (flight_pilot_operators h hv a F basis hx D m N hC hM).idle Q
  obtain ⟨Z₁,hZ₁,h₁⟩ := hc.image hV
  obtain ⟨Z₂,hZ₂,h₂⟩ := hc.image hZ₁
  obtain ⟨L₀,hL₀,hRim⟩ := flight_rim_idle h hv hτ A I hI D m Q hV
  let L₁ := 2 * M * Real.sqrt (C₀ * m)
  have hGrazing := flight_grazing_active h hv hτ A I hI Q N C₀ L₁ hV (hZ₁.union hZ₂)
  refine ⟨max L₀ L₁,hL₀.trans (le_max_left _ _),?_⟩
  intro ε hε
  filter_upwards [hRim ε hε,hGrazing ε hε,eventually_gt_atTop (0:ℝ)] with
    l hR hG hl T β i r hD hm hAxes hCoeff X hX s hs
  have hMem := flight_pilot_mem S B hv hτ A I hI Q hl T β i r hD hm hAxes hCoeff X hX s hs
  let Z := Q.left.pull (X s)
  have hZ : Z ∈ Q.left.pull '' flightPilotOperators w D m N C₀ M (flightReturnedAxes S B K) :=
    ⟨_,hMem,rfl⟩
  unfold FlightPilotReference at hX
  cases hSite : T.sites i r with
  | rim f y p =>
    rw [hSite] at hX
    obtain ⟨hB,hError⟩ := hR T β i r hD hm hSite s hs (hAxes.rim hSite s)
    refine ⟨hB.trans (le_max_left _ _),?_⟩
    rw [hX,hD]
    exact hError
  | grazing y p u date E =>
    rw [hSite] at hX
    obtain ⟨R,hR',hX⟩ := hX
    let side := decide (s ∉ bumpDates u (date false))
    have ht : s ∈ bumpDates u (date side) := flight_pilot_side T i r hSite hs
    let G := E side
    let cap := C₀ * (T.arms i r).P
    let O := grazingCompression G.frame G.cut cap (G.coefficients s)
    have hBound : 2 * ‖grazingQuadratureVector (G.coefficients s)‖ * Real.sqrt cap ≤ L₁ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCoeff hSite side s ht) (by norm_num))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hC))
        (Real.sqrt_nonneg _) (by positivity)
    obtain ⟨_,hEq,hAll⟩ := hG T β i r hSite side s ht (hAxes.2 hSite side) (R side s) (hR' side s)
    obtain ⟨hO,hErr⟩ := hAll (G.coefficients s) hBound
    have hZeq : Z = Q.left.pull (pullOp (R side s) O) := by
      dsimp only [Z]
      rw [hX]
      exact congrArg Q.left.pull (congrArg (pullOp (R side s)) hEq)
    have hYeq : flightPilotCut (P.z β.val) (T.arms i r) Q s =
        Q.left.pull (pullOp ((entrance w (P.z β.val) l).trans (x.wait (l*s))) O) :=
      congrArg Q.left.pull (congrArg (pullOp _) hEq)
    rw [hYeq]
    refine ⟨(pullNorm Q.left.toOperation _).trans
      ((stationPullNorm _ _).trans (hO.trans (le_max_right _ _))),?_⟩
    intro v hIn
    have hOne : Z v ∈ Z₁ := h₁ _ hZ _ hIn
    have hTwo : (Z^2) v ∈ Z₂ := by
      rw [pow_two,mul_apply_eq_comp]
      exact h₂ _ hZ _ hOne
    rw [hZeq] at hOne hTwo
    dsimp only [Z] at hZeq
    rw [hZeq]
    exact ⟨(hErr v hIn).1 (Or.inl hOne),(hErr v hIn).2 (Or.inr hTwo)⟩

end QG.Scalar.Fields
