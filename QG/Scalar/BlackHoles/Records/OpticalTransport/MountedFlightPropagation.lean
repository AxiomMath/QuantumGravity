import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightOptical
import QG.Scalar.BlackHoles.Records.Outgoing.ClockForcing

/-! Comparison on successive intervals of the same mounted engine. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Canonical.RelayBank

open private autonomous_rotated_hasDerivAt autonomous_evolution_intervalIntegrable
  autonomous_evolution_zero autonomous_evolution_add
  from QG.Scalar.BlackHoles.Records.Outgoing.ClockForcing

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- A shifted segment of the same autonomous evolution has the same
coefficient-one residual bound as a segment starting at zero. -/
theorem autonomous_residual_between (Y : Engine E) {a b : ℝ} (hab : a ≤ b) (v : Y.H.E)
    {φ φ' Hφ r : ℝ → Y.H.E}
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s)
    (hg : ∀ s ∈ Icc a b, Graph Y.total.operator (φ s) (Hφ s))
    (he : ∀ s ∈ Icc a b, r s = Complex.I • φ' s - Hφ s)
    (hr : IntervalIntegrable r volume a b) :
    ‖Y.evolution (b - a) v - φ b‖ ≤ ‖v - φ a‖ + ∫ s in a..b, ‖r s‖ := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => Y.evolution (b - s) (φ s))
    (f' := fun s => -Complex.I • Y.evolution (b - s) (r s))
    (fun s hs => by
      rw [uIcc_of_le hab] at hs
      exact autonomous_rotated_hasDerivAt Y (hd s hs) (hg s hs) (he s hs))
    ((autonomous_evolution_intervalIntegrable Y hr).smul (-Complex.I))
  rw [intervalIntegral.integral_smul, sub_self, autonomous_evolution_zero] at hi
  have hI := congrArg Neg.neg hi
  simp only [neg_neg, neg_sub, neg_smul] at hI
  have h : Y.evolution (b - a) v - φ b =
      Y.evolution (b - a) (v - φ a) + Complex.I • (∫ s in a..b, Y.evolution (b - s) (r s)) := by
    rw [map_sub]
    have h' : Y.evolution (b - a) (φ a) - φ b =
        Complex.I • (∫ s in a..b, Y.evolution (b - s) (r s)) := hI.symm
    rw [← h']
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul]
  have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun s => Y.evolution (b - s) (r s)) hab
  simp only [LinearIsometryEquiv.norm_map] at hb
  exact add_le_add le_rfl hb

/-- On any reached subinterval of one pulse, use the actual engine graph for both ordinary occupied paths.
The graph values include the mounted exchange; the derivative of each
ordinary path uses the other mounted controls and its own residual.
The partial rotation then supplies the exchange derivative. -/
theorem autonomous_mountedPulse_between (Y : Engine E) (g : Pulse E.kit.H) (hg : positiveSwap g)
    {a b : ℝ} (hab : a ≤ b)
    (input : Y.H.E) {v w Hv Hw ev ew : ℝ → Y.H.E}
    (hv : ∀ q ∈ Icc a b, HasDerivAt v ((-Complex.I) • Hv q + ev q) q)
    (hw : ∀ q ∈ Icc a b, HasDerivAt w ((-Complex.I) • Hw q + ew q) q)
    (hV : ∀ q ∈ Icc a b, Graph Y.total.operator (v q)
      (Hv q + Y.parts.left.pull (g.op q) (v q)))
    (hW : ∀ q ∈ Icc a b, Graph Y.total.operator (w q)
      (Hw q + Y.parts.left.pull (g.op q) (w q)))
    (hint : IntervalIntegrable (fun q => flightBlendDefect (g.shape q) (flightPulseProgress g q)
      (Y.parts.left.pull (g.applied q)) (v q) (w q) (ev q) (ew q)) volume a b)
    (hbudget : IntervalIntegrable (fun q => ‖ev q‖ + ‖ew q‖ + Real.pi / 2 * g.shape q *
      (‖Y.parts.left.pull (g.applied q) (v q) - w q‖ +
        ‖Y.parts.left.pull (g.applied q) (w q) - v q‖)) volume a b) :
    ‖Y.evolution (b - a) input - flightBlend (flightPulseProgress g b) (v b) (w b)‖ ≤
      ‖input - flightBlend (flightPulseProgress g a) (v a) (w a)‖ +
      ∫ q in a..b, ‖ev q‖ + ‖ew q‖ + Real.pi / 2 * g.shape q *
        (‖Y.parts.left.pull (g.applied q) (v q) - w q‖ +
          ‖Y.parts.left.pull (g.applied q) (w q) - v q‖) := by
  let A := fun q => Y.parts.left.pull (g.op q)
  let S := fun q => Y.parts.left.pull (g.applied q)
  let θ := flightPulseProgress g
  let ψ := fun q => flightBlend (θ q) (v q) (w q)
  let Hψ := fun q => flightBlend (θ q) (Hv q) (Hw q) + A q (ψ q)
  let e := fun q => flightBlendDefect (g.shape q) (θ q) (S q) (v q) (w q) (ev q) (ew q)
  let ψ' := fun q => (-Complex.I) • Hψ q + e q
  have hA (q : ℝ) : A q = (Real.pi / 2 * g.shape q) • (1 - S q) := by
    dsimp only [A, S]
    rw [hg q]
    change (Y.parts.left.pull.restrictScalars ℝ) ((Real.pi / 2 * g.shape q) • (1 - g.applied q)) = _
    rw [map_smul]
    change (Real.pi / 2 * g.shape q) • Y.parts.left.pull (1 - g.applied q) = _
    rw [map_sub, Y.parts.left.total]
  have hψ (q : ℝ) (hq : q ∈ Icc a b) := flightBlend_residual (A q) (S q)
    (g.envelope.2.1 q) (hA q) (flightPulseProgress_hasDerivAt g q) (hv q hq) (hw q hq)
  have hgraph (q : ℝ) (hq : q ∈ Icc a b) : Graph Y.total.operator (ψ q) (Hψ q) := by
    have h := flightBlend_graph (hV q hq) (hW q hq) (θ q)
    dsimp only [Hψ]
    rw [show A q (ψ q) = flightBlend (θ q) (A q (v q)) (A q (w q)) from flightBlend_map _ _ _ _,
      ← flightBlend_add]
    exact h
  have hsign (q : ℝ) (_hq : q ∈ Icc a b) : Complex.I • e q = Complex.I • ψ' q - Hψ q := by
    dsimp only [ψ']
    rw [smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    abel
  have he := autonomous_residual_between Y hab input (fun q hq => (hψ q hq).1) hgraph hsign
    (hint.smul Complex.I)
  refine he.trans (add_le_add le_rfl ?_)
  apply intervalIntegral.integral_mono_on hab (hint.smul Complex.I).norm hbudget
  intro q hq
  change ‖Complex.I • e q‖ ≤ _
  rw [norm_smul, Complex.norm_I, one_mul]
  exact (hψ q hq).2

/-- At the two ends of the pulse the continuously rotated path gives the
incoming and outgoing occupied columns. -/
theorem autonomous_mountedPulse_comparison (Y : Engine E) (g : Pulse E.kit.H) (hg : positiveSwap g)
    (input : Y.H.E) {v w Hv Hw ev ew : ℝ → Y.H.E}
    (hv : ∀ q ∈ Icc g.first g.last, HasDerivAt v ((-Complex.I) • Hv q + ev q) q)
    (hw : ∀ q ∈ Icc g.first g.last, HasDerivAt w ((-Complex.I) • Hw q + ew q) q)
    (hV : ∀ q ∈ Icc g.first g.last, Graph Y.total.operator (v q)
      (Hv q + Y.parts.left.pull (g.op q) (v q)))
    (hW : ∀ q ∈ Icc g.first g.last, Graph Y.total.operator (w q)
      (Hw q + Y.parts.left.pull (g.op q) (w q)))
    (hint : IntervalIntegrable (fun q => flightBlendDefect (g.shape q) (flightPulseProgress g q)
      (Y.parts.left.pull (g.applied q)) (v q) (w q) (ev q) (ew q)) volume g.first g.last)
    (hbudget : IntervalIntegrable (fun q => ‖ev q‖ + ‖ew q‖ + Real.pi / 2 * g.shape q *
      (‖Y.parts.left.pull (g.applied q) (v q) - w q‖ +
        ‖Y.parts.left.pull (g.applied q) (w q) - v q‖)) volume g.first g.last) :
    ‖Y.evolution (g.last - g.first) input - w g.last‖ ≤ ‖input - v g.first‖ +
      ∫ q in g.first..g.last, ‖ev q‖ + ‖ew q‖ + Real.pi / 2 * g.shape q *
        (‖Y.parts.left.pull (g.applied q) (v q) - w q‖ +
          ‖Y.parts.left.pull (g.applied q) (w q) - v q‖) := by
  simpa only [flightPulseProgress_first, flightPulseProgress_last, flightBlend_zero,
    flightBlend_one] using
    autonomous_mountedPulse_between Y g hg g.inside.le input hv hw hV hW hint hbudget

/-- Chain the explicitly compared segments on one mounted engine.
Intermediate approximations only add their own signed-time endpoint
errors; the intervening exact evolution is isometric. -/
theorem autonomous_mountedChain_comparison (Y : Engine E) (N : ℕ) (dates : ℕ → ℝ)
    (ordinary : ℕ → Y.H.E) (budget : ℕ → ℝ) (input : Y.H.E)
    (h : ∀ n < N, ‖Y.evolution (dates (n + 1) - dates n) (ordinary n) - ordinary (n + 1)‖ ≤ budget n) :
    ‖Y.evolution (dates N - dates 0) input - ordinary N‖ ≤
      ‖input - ordinary 0‖ + ∑ n ∈ Finset.range N, budget n := by
  induction N with
  | zero => simp [autonomous_evolution_zero Y input]
  | succ n ih =>
    have hi := ih (fun k hk => h k (hk.trans (Nat.lt_succ_self n)))
    have hstep := h n (Nat.lt_succ_self n)
    let V := Y.evolution (dates (n + 1) - dates n)
    have hgroup : Y.evolution (dates (n + 1) - dates 0) input =
        V (Y.evolution (dates n - dates 0) input) := by
      dsimp only [V]
      rw [autonomous_evolution_add, show dates (n + 1) - dates n + (dates n - dates 0) = dates (n + 1) - dates 0 by ring]
    rw [hgroup, Finset.sum_range_succ, ← add_assoc]
    calc
      _ ≤ ‖V (Y.evolution (dates n - dates 0) input) - V (ordinary n)‖ +
          ‖V (ordinary n) - ordinary (n + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [← V.map_sub, V.norm_map]; exact add_le_add hi hstep

/-- Append any reached intermediate time to an exact prefix of the
calendar, using the partial comparison column at that time. -/
theorem autonomous_mountedChain_interrupted (Y : Engine E) (N : ℕ)
    (dates : ℕ → ℝ) (ordinary : ℕ → Y.H.E) (budget : ℕ → ℝ)
    (input target : Y.H.E) (b extra : ℝ)
    (h : ∀ n < N, ‖Y.evolution (dates (n + 1) - dates n) (ordinary n) -
      ordinary (n + 1)‖ ≤ budget n)
    (hb : ‖Y.evolution (b - dates N) (ordinary N) - target‖ ≤ extra) :
    ‖Y.evolution (b - dates 0) input - target‖ ≤
      ‖input - ordinary 0‖ + (∑ n ∈ Finset.range N, budget n) + extra := by
  let U := Y.evolution (b - dates N)
  have hs := autonomous_mountedChain_comparison Y N dates ordinary budget input h
  have hgroup : Y.evolution (b - dates 0) input =
      U (Y.evolution (dates N - dates 0) input) := by
    dsimp only [U]
    rw [autonomous_evolution_add, show b - dates N + (dates N - dates 0) = b - dates 0 by ring]
  rw [hgroup]
  calc
    _ ≤ ‖U (Y.evolution (dates N - dates 0) input) - U (ordinary N)‖ +
        ‖U (ordinary N) - target‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← U.map_sub, U.norm_map]
      exact add_le_add hs hb

end QG.Scalar.Records
