import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
import QG.Scalar.BlackHoles.Records.OpticalTransport.PulseOrbit
import QG.Scalar.BlackHoles.Records.OpticalTransport.CarriedFlightPulses
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! The ordinary occupation comparison through a partial physical swap. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.RelayBank QG.Canonical.AppliedControls QG.Canonical.BH.Driven
open QG.Scalar.Barriers (hasDerivAt_cis norm_cis)

variable {K : Hilbert}

private def flightPhase (τ : ℝ) : ℂ := cis (-Real.pi * τ)
private def flightStay (τ : ℝ) : ℂ := (1 + flightPhase τ) / 2
private def flightCross (τ : ℝ) : ℂ := (1 - flightPhase τ) / 2

/-- The partial two-cycle on the common ordinary input and output columns. -/
def flightBlend (τ : ℝ) (v w : K.E) : K.E :=
  flightStay τ • v + flightCross τ • w

private theorem flightStay_norm (τ : ℝ) : ‖flightStay τ‖ ≤ 1 := by
  rw [flightStay, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  have hs := norm_add_le (1 : ℂ) (flightPhase τ)
  simpa only [norm_one, flightPhase, norm_cis, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using hs

private theorem flightCross_norm (τ : ℝ) : ‖flightCross τ‖ ≤ 1 := by
  rw [flightCross, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  have hs := norm_sub_le (1 : ℂ) (flightPhase τ)
  simpa only [norm_one, flightPhase, norm_cis, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using hs

theorem flightBlend_norm_le (τ : ℝ) (v w : K.E) : ‖flightBlend τ v w‖ ≤ ‖v‖ + ‖w‖ := by
  unfold flightBlend
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (flightStay_norm τ) (norm_nonneg v)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right (flightCross_norm τ) (norm_nonneg w)).trans_eq (one_mul _))

theorem flightBlend_zero (v w : K.E) : flightBlend 0 v w = v := by
  simp [flightBlend, flightStay, flightCross, flightPhase, cis]

theorem flightBlend_one (v w : K.E) : flightBlend 1 v w = w := by
  have h : flightPhase 1 = -1 := by
    rw [flightPhase, mul_one, cis, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg_pi_mul_I]
  unfold flightBlend flightStay flightCross
  rw [h]
  have h₀ : ((1 + (-1)) / 2 : ℂ) = 0 := by norm_num
  have h₁ : ((1 - (-1)) / 2 : ℂ) = 1 := by norm_num
  rw [h₀, h₁, zero_smul, one_smul, zero_add]

/-- The same fraction of the original calendar envelope used by the
positive pulse orbit. -/
def flightPulseProgress (g : Pulse K) (q : ℝ) : ℝ :=
  ∫ s in g.first..q, g.shape s

theorem flightPulseProgress_hasDerivAt (g : Pulse K) (q : ℝ) :
    HasDerivAt (flightPulseProgress g) (g.shape q) q := by
  have h := (g.envelope.1 0).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable g.first q)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem flightPulseProgress_first (g : Pulse K) : flightPulseProgress g g.first = 0 :=
  intervalIntegral.integral_same

theorem flightPulseProgress_last (g : Pulse K) : flightPulseProgress g g.last = 1 := by
  have h := (subset_tsupport g.shape).trans (g.envelope.2.2.2.trans Ioo_subset_Ioc_self)
  rw [flightPulseProgress, intervalIntegral.integral_eq_integral_of_support_subset h, g.envelope.2.2.1]

/-- Momentum phase and spectator evolution are allowed in both occupied
columns. Differentiating the blend adds precisely the interchange term. -/
theorem flightBlend_hasDerivAt {θ : ℝ → ℝ} {τ q : ℝ} {v w : ℝ → K.E} {dv dw : K.E}
    (hθ : HasDerivAt θ τ q) (hv : HasDerivAt v dv q) (hw : HasDerivAt w dw q) :
    HasDerivAt (fun s => flightBlend (θ s) (v s) (w s))
      (flightBlend (θ q) dv dw +
        ((-Complex.I) * (↑(Real.pi / 2 * τ) : ℂ) * flightPhase (θ q)) • (v q - w q)) q := by
  let ζ := flightPhase (θ q)
  let k : ℂ := (-Complex.I) * ↑(Real.pi / 2 * τ)
  have hz : HasDerivAt (fun s => flightPhase (θ s)) (2 * k * ζ) q := by
    have he := (hasDerivAt_cis (-Real.pi) (θ q)).scomp q hθ
    convert he using 1
    · rfl
    · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      dsimp [k, ζ, flightPhase]
      push_cast
      ring
  have ha : HasDerivAt (fun s => flightStay (θ s)) (k * ζ) q := by
    convert (hz.const_add (1 : ℂ)).div_const 2 using 1
    · funext s
      unfold flightStay
      ring
    · ring
  have hb : HasDerivAt (fun s => flightCross (θ s)) (-(k * ζ)) q := by
    convert (hz.const_sub (1 : ℂ)).div_const 2 using 1
    · funext s
      unfold flightCross
      ring
    · ring
  convert (ha.smul hv).add (hb.smul hw) using 1
  · rfl
  · change flightBlend (θ q) dv dw + (k * ζ) • (v q - w q) = _
    simp only [flightBlend, smul_sub, neg_smul]
    abel

/-- The explicit error on the two ordinary columns, including the actual
applied exchange and the original switch multiplier. -/
def flightBlendDefect (envelope τ : ℝ) (S : Op K) (v w ev ew : K.E) : K.E :=
  flightBlend τ ev ew + ((-Complex.I) * (↑(Real.pi / 2 * envelope) : ℂ)) •
    flightBlend τ (S v - w) (S w - v)

/-- The instantaneous Schrödinger residual through the actual installed
positive logarithm. The two ordinary graph values may come from an
unbounded common bare Hamiltonian plus the other mounted controls.
The ordinary exchange defect is multiplied by the literal envelope. -/
theorem flightBlend_residual (A S : Op K) {envelope : ℝ} (henvelope : 0 ≤ envelope)
    (hA : A = (Real.pi / 2 * envelope) • (1 - S))
    {θ : ℝ → ℝ} {v w : ℝ → K.E} {q : ℝ} {Hv Hw ev ew : K.E}
    (hθ : HasDerivAt θ (envelope) q)
    (hv : HasDerivAt v ((-Complex.I) • Hv + ev) q)
    (hw : HasDerivAt w ((-Complex.I) • Hw + ew) q) :
    let ψ := fun s => flightBlend (θ s) (v s) (w s)
    let E := flightBlendDefect envelope (θ q) S (v q) (w q) ev ew
    HasDerivAt ψ ((-Complex.I) • (flightBlend (θ q) Hv Hw + A (ψ q)) + E) q ∧
    ‖E‖ ≤ ‖ev‖ + ‖ew‖ + Real.pi / 2 * envelope *
      (‖S (v q) - w q‖ + ‖S (w q) - v q‖) := by
  let a := flightStay (θ q)
  let b := flightCross (θ q)
  let k : ℂ := (-Complex.I) * ↑(Real.pi / 2 * envelope)
  let e := flightBlend (θ q) (S (v q) - w q) (S (w q) - v q)
  have hAB : a - b = flightPhase (θ q) := by unfold a b flightStay flightCross; ring
  have hscale : 0 ≤ Real.pi / 2 * envelope :=
    mul_nonneg (by positivity) henvelope
  dsimp only [flightBlendDefect]
  constructor
  · have hd := flightBlend_hasDerivAt hθ hv hw
    convert hd using 1
    rw [hA]
    change (-Complex.I) •
      (flightBlend (θ q) Hv Hw +
        (Real.pi / 2 * envelope) • ((1 - S) (flightBlend (θ q) (v q) (w q)))) +
      (flightBlend (θ q) ev ew + k • e) =
      flightBlend (θ q) ((-Complex.I) • Hv + ev) ((-Complex.I) • Hw + ew) +
        (k * flightPhase (θ q)) • (v q - w q)
    rw [← hAB]
    simp only [flightBlend, a, b, e, ← Complex.coe_smul, sub_apply, one_apply_eq_self,
      map_add, map_smul, k]
    module
  · change ‖flightBlend (θ q) ev ew + k • e‖ ≤ _
    have hk : ‖k‖ = Real.pi / 2 * envelope := by
      simp only [k, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hscale]
    refine (norm_add_le _ _).trans (add_le_add (flightBlend_norm_le _ _ _) ?_)
    rw [norm_smul, hk]
    exact mul_le_mul_of_nonneg_left (flightBlend_norm_le _ _ _) hscale

theorem positiveSwap_flightBlend_residual (g : Pulse K) (hg : positiveSwap g)
    {θ : ℝ → ℝ} {v w : ℝ → K.E} {q : ℝ} {Hv Hw ev ew : K.E}
    (hθ : HasDerivAt θ (g.shape q) q)
    (hv : HasDerivAt v ((-Complex.I) • Hv + ev) q)
    (hw : HasDerivAt w ((-Complex.I) • Hw + ew) q) :
    let ψ := fun s => flightBlend (θ s) (v s) (w s)
    let E := flightBlendDefect (g.shape q) (θ q) (g.applied q) (v q) (w q) ev ew
    HasDerivAt ψ ((-Complex.I) • (flightBlend (θ q) Hv Hw + g.op q (ψ q)) + E) q ∧
    ‖E‖ ≤ ‖ev‖ + ‖ew‖ + Real.pi / 2 * g.shape q *
      (‖g.applied q (v q) - w q‖ + ‖g.applied q (w q) - v q‖) :=
  flightBlend_residual _ _ (g.envelope.2.1 q) (hg q) hθ hv hw

theorem flightBlend_graph {A : PartialOp K} {v w Hv Hw : K.E}
    (hv : Graph A v Hv) (hw : Graph A w Hw) (τ : ℝ) :
    Graph A (flightBlend τ v w) (flightBlend τ Hv Hw) := by
  apply Recognition.graphMem.mpr
  exact A.graph.add_mem (A.graph.smul_mem (flightStay τ) (Recognition.graphMem.mp hv))
    (A.graph.smul_mem (flightCross τ) (Recognition.graphMem.mp hw))

theorem flightBlend_map {K' : Hilbert} (A : K.E →L[ℂ] K'.E)
    (τ : ℝ) (v w : K.E) : A (flightBlend τ v w) = flightBlend τ (A v) (A w) := by
  simp only [flightBlend, map_add, map_smul]

theorem flightBlend_add (τ : ℝ) (v w v' w' : K.E) :
    flightBlend τ (v + v') (w + w') = flightBlend τ v w + flightBlend τ v' w' := by
  simp only [flightBlend, smul_add]
  abel

open private flightWindowGate_involutive from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightPulses

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The two ordinary comparison errors coincide because the actual
placed exchange is an isometric involution, including the overflow. -/
theorem flightWindowPulse_reverse_error (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h)) (q : ℝ) (v w : E.kit.H.E) :
    ‖(flightWindowPulse pose hab U).applied q w - v‖ =
      ‖(flightWindowPulse pose hab U).applied q v - w‖ := by
  let V := placeFlightGate pose (flightWindowGate U q)
  have hV : Function.Involutive V := placeFlightGate_involutive pose _ (flightWindowGate_involutive U hU q)
  rw [flightWindowPulse_applied]
  change ‖V w - v‖ = ‖V v - w‖
  rw [← V.norm_map (V w - v), map_sub, hV w, norm_sub_rev]

/-- During the actual guarded contact, one ordinary applied comparison
controls the full partial rotation. The reverse direction carries the
same defect, even though the two physical columns are distinct. -/
theorem flightWindowPulse_ordinary_residual (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h))
    {v w : ℝ → E.kit.H.E} {q ε : ℝ} {Hv Hw ev ew : E.kit.H.E}
    (hv : HasDerivAt v ((-Complex.I) • Hv + ev) q)
    (hw : HasDerivAt w ((-Complex.I) • Hw + ew) q)
    (hε : ‖(flightWindowPulse pose hab U).applied q (v q) - w q‖ ≤ ε) :
    let pulse := flightWindowPulse pose hab U
    let θ := flightPulseProgress pulse
    let ψ := fun s => flightBlend (θ s) (v s) (w s)
    let e := flightBlendDefect (pulse.shape q) (θ q) (pulse.applied q) (v q) (w q) ev ew
    HasDerivAt ψ ((-Complex.I) • (flightBlend (θ q) Hv Hw + pulse.op q (ψ q)) + e) q ∧
      ‖e‖ ≤ ‖ev‖ + ‖ew‖ + Real.pi * pulse.shape q * ε := by
  let pulse := flightWindowPulse pose hab U
  have h := positiveSwap_flightBlend_residual pulse (flightWindowPulse_positiveSwap pose hab U hU)
    (flightPulseProgress_hasDerivAt pulse q) hv hw
  refine ⟨h.1, h.2.trans ?_⟩
  have hr : ‖pulse.applied q (w q) - v q‖ ≤ ε :=
    (flightWindowPulse_reverse_error pose hab U hU q (v q) (w q)).le.trans hε
  calc
    _ ≤ ‖ev‖ + ‖ew‖ + Real.pi / 2 * pulse.shape q * (ε + ε) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hε hr)
        (mul_nonneg (by positivity) (pulse.envelope.2.1 q)))
    _ = _ := by ring

end QG.Scalar.Records
