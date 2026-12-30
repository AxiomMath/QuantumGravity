import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightTick

/-! Use the physical periodic derivative in the mounted flight comparison. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private flightPhase flightStay flightCross from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation

/-- The full-space clock derivative of a column on the actual period.
Only the ordinary function is continuous across the calendar joins. The
derivative is read separately on each open piece. -/
structure PeriodicClockColumn {K : Hilbert} (T : ℝ) (φ momentum : (ClockL2 K).E) where
  value : ℝ → K.E
  deriv : ℝ → K.E
  representsValue : (φ : ℝ → K.E) =ᵐ[volume.restrict (Ioc 0 T)] value
  representsMomentum : (momentum : ℝ → K.E) =ᵐ[volume.restrict (Ioc 0 T)]
    fun q => (-Complex.I) • deriv q
  dates : ℕ → ℝ
  pieces : ℕ
  start : dates 0 = 0
  endDate : dates pieces = T
  continuous : Continuous value
  closes : value T = value 0
  equation : ∀ k < pieces, ∀ q ∈ Ioo (min (dates k) (dates (k + 1))) (max (dates k) (dates (k + 1))),
    HasDerivAt value (deriv q) q
  integrable : ∀ k < pieces, IntervalIntegrable deriv volume (dates k) (dates (k + 1))

section Pulse

variable {K : Hilbert}

/-- Differentiate the literal guarded partial rotation in the clock
coordinate. Both ordinary paths may have different momentum profiles. -/
def flightBlendClockDerivative (g : Pulse K) (v w dv dw : ℝ → K.E) (q : ℝ) : K.E :=
  let θ := flightPulseProgress g q
  flightBlend θ (dv q) (dw q) +
    ((-Complex.I) * (↑(Real.pi / 2 * g.shape q) : ℂ) * flightPhase θ) • (v q - w q)

/-- The guarded comparison has a periodic clock derivative when both ordinary
profiles close to zero at the period seam. The angle may start at zero and
finish at one, as it does in the literal launch and read. -/
def periodicClockColumn_flightBlend (g : Pulse K) {T : ℝ}
    {φ p : (ClockL2 K).E} {v w dv dw : ℝ → K.E}
    (hφ : (φ : ℝ → K.E) =ᵐ[volume.restrict (Ioc 0 T)]
      fun q => flightBlend (flightPulseProgress g q) (v q) (w q))
    (hp : (p : ℝ → K.E) =ᵐ[volume.restrict (Ioc 0 T)]
      fun q => (-Complex.I) • flightBlendClockDerivative g v w dv dw q)
    (dates : ℕ → ℝ) (N : ℕ) (h₀ : dates 0 = 0) (hT : dates N = T)
    (hc : Continuous v) (hd : Continuous w)
    (hv₀ : v 0 = 0) (hw₀ : w 0 = 0) (hvT : v T = 0) (hwT : w T = 0)
    (hv : ∀ k < N, ∀ q ∈ Ioo (min (dates k) (dates (k + 1))) (max (dates k) (dates (k + 1))),
      HasDerivAt v (dv q) q)
    (hw : ∀ k < N, ∀ q ∈ Ioo (min (dates k) (dates (k + 1))) (max (dates k) (dates (k + 1))),
      HasDerivAt w (dw q) q)
    (hvi : ∀ k < N, IntervalIntegrable dv volume (dates k) (dates (k + 1)))
    (hwi : ∀ k < N, IntervalIntegrable dw volume (dates k) (dates (k + 1))) :
    PeriodicClockColumn T φ p := by
  let θ := flightPulseProgress g
  have hθ : Continuous θ :=
    continuous_iff_continuousAt.mpr fun q => (flightPulseProgress_hasDerivAt g q).continuousAt
  have hshape := (g.envelope.1 0).continuous
  have hphase : Continuous (fun q => flightPhase (θ q)) := by
    unfold flightPhase cis
    fun_prop
  have hs : Continuous (fun q => flightStay (θ q)) := by
    unfold flightStay
    fun_prop
  have ht : Continuous (fun q => flightCross (θ q)) := by
    unfold flightCross
    fun_prop
  have hcoeff : Continuous (fun q => (-Complex.I) * (↑(Real.pi / 2 * g.shape q) : ℂ) *
      flightPhase (θ q)) := by fun_prop
  refine ⟨_, _, hφ, hp, dates, N, h₀, hT, (hs.smul hc).add (ht.smul hd), ?_, ?_, ?_⟩
  · rw [hvT, hwT, hv₀, hw₀]
    simp only [flightBlend, smul_zero, add_zero]
  · intro k hk q hq
    exact flightBlend_hasDerivAt (flightPulseProgress_hasDerivAt g q) (hv k hk q hq) (hw k hk q hq)
  · intro k hk
    exact ((hvi k hk).continuousOn_smul hs.continuousOn).add
      (((hwi k hk).continuousOn_smul ht.continuousOn)) |>.add
      ((hcoeff.smul (hc.sub hd)).intervalIntegrable (dates k) (dates (k + 1)))

end Pulse

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- This is the tick identity on the physical clock compression, for a
clock column supplied by the reached ordinary profiles. -/
theorem PeriodicClockColumn.project_tick (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    {φ p : (ClockL2 E.kit.H).E} (A : PeriodicClockColumn Y.dial.T φ p) :
    U.toContinuousLinearMap.adjoint p =
      clockTick Y (U.toContinuousLinearMap.adjoint φ) :=
  autonomous_projected_tick_of_periodic_pieces Y U hU φ p A.value A.deriv
    A.representsValue A.representsMomentum A.dates A.pieces A.start A.endDate A.continuous
    A.closes A.equation A.integrable

/-- Exact autonomous propagation at a reached cut with the tick hypothesis
discharged by the periodic ordinary clock profiles. -/
theorem autonomous_periodic_residual_between (Y : Engine E)
    {C a b : ℝ} (hab : a ≤ b) (hC : ∀ q, ‖Y.schedule q‖ ≤ C)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (hU : Y.control = sandwich U.toContinuousLinearMap
      (clockMultiply Y.schedule Y.positive.2.1 hC))
    (input : Y.H.E) {φ φ' bare tick residual : ℝ → (ClockL2 E.kit.H).E}
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s)
    (hb : ∀ s ∈ Icc a b, Graph Y.base.operator (U.toContinuousLinearMap.adjoint (φ s))
      (U.toContinuousLinearMap.adjoint (bare s)))
    (hp : ∀ s ∈ Icc a b, PeriodicClockColumn Y.dial.T (φ s) (tick s))
    (hr : ∀ s ∈ Icc a b, residual s = Complex.I • φ' s - bare s - tick s -
      clockMultiply Y.schedule Y.positive.2.1 hC (φ s))
    (hi : IntervalIntegrable residual volume a b) :
    let A := U.toContinuousLinearMap.adjoint
    let budget := ‖input - A (φ a)‖ +
      ∫ s in a..b, ‖residual s‖ + C * ‖(1 - projector U) (φ s)‖
    ‖Y.evolution (b - a) input - A (φ b)‖ ≤ budget ∧
      ‖U (Y.evolution (b - a) input) - φ b‖ ≤
        budget + ‖(1 - projector U) (φ b)‖ :=
  autonomous_projected_residual_between Y hab hC U hU input hd hb
    (fun s hs => (hp s hs).project_tick Y U hF) hr hi

end Engine

end QG.Scalar.Records
