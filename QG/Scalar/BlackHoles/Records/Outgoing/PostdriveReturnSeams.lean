import QG.Scalar.BlackHoles.Records.Outgoing.ReturnGridPrice
import QG.Scalar.BlackHoles.Records.Outgoing.ExactBodyBank
import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockTransport

/-! The ordinary prepared return column on the literal reset pulse,
including the two endpoint windows and the empty-body branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

open private contactBump from QG.Scalar.BlackHoles.Records.Outgoing.ExactBodyBank
open private flightStay flightCross flightPhase from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation

variable {K : Hilbert}

theorem flightPulseProgress_contDiff_one (g : Pulse K) :
    ContDiff ℝ 1 (flightPulseProgress g) := by
  have h (q : ℝ) := flightPulseProgress_hasDerivAt g q
  refine contDiff_one_iff_deriv.mpr ⟨fun q => (h q).differentiableAt, ?_⟩
  rw [show deriv (flightPulseProgress g) = g.shape from funext (fun q => (h q).deriv)]
  exact (g.envelope.1 0).continuous

private theorem flightPulseProgress_zero_of_support (g : Pulse K) {l : ℝ}
    (hfirst : g.first ≤ l) (hshape : Function.support g.shape ⊆ Ioi l) {q : ℝ}
    (hq : q ≤ l) : flightPulseProgress g q = 0 := by
  unfold flightPulseProgress
  calc
    (∫ t in g.first..q, g.shape t) = ∫ t in g.first..q, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply Function.notMem_support.mp
      intro h
      exact (not_lt_of_ge ((uIcc_subset_Icc
        (show g.first ∈ Icc (min g.first q) l from ⟨min_le_left _ _, hfirst⟩)
        (show q ∈ Icc (min g.first q) l from ⟨min_le_right _ _, hq⟩) ht).2)) (hshape h)
    _ = 0 := by simp

private theorem flightPulseProgress_one_of_support (g : Pulse K) {r : ℝ}
    (hshape : Function.support g.shape ⊆ Iio r) {q : ℝ} (hq : r ≤ q) :
    flightPulseProgress g q = 1 := by
  have hlo := (subset_tsupport g.shape).trans g.envelope.2.2.2
  have hs : Function.support g.shape ⊆ Ioc g.first q :=
    fun t ht => ⟨(hlo ht).1, (hshape ht).le.trans hq⟩
  rw [flightPulseProgress, intervalIntegral.integral_eq_integral_of_support_subset hs,
    g.envelope.2.2.1]

private theorem contactEnvelope_inner_support {a b : ℝ} (hab : a < b) :
    Function.support (contactEnvelope hab) ⊆
      Ioo (a + (b - a) / 8) (b - (b - a) / 8) := by
  intro q hq
  have h := subset_tsupport (contactEnvelope hab) hq
  rw [contactEnvelope, (contactBump hab).tsupport_normed_eq, Metric.mem_closedBall,
    Real.dist_eq, abs_le] at h
  change -((b - a) / 4) ≤ q - (a + b) / 2 ∧ q - (a + b) / 2 ≤ (b - a) / 4 at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private def preparedReturnPulse {l r : ℝ} (hlr : l < r) : Pulse E.kit.H :=
  positivePulse (returnGate H P) hlr (contactEnvelope hlr) (contactEnvelope_smoothDensity hlr)

/-- The ordinary reset column at elapsed time and clock offset.
The full joint parked-to-empty exchange leaves the grid phase common. -/
def preparedReturnOrdinary {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (z : ℝ × ℝ) : E.kit.H.E :=
  forward 1 z.1 (columnGridPrice j) •
    flightBlend (flightPulseProgress (preparedReturnPulse (H := H) (P := P) hlr) (z.1 + z.2))
      j.vector j.returned

/-- The contact envelope vanishes on a window around the two calendar
endpoints. On those windows the column equals the actual incoming or
returned grid phase, including the occupied-to-empty endpoint. -/
theorem preparedReturnOrdinary_plateaus {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (z : ℝ × ℝ) :
    (z.1 + z.2 ≤ l + (r - l) / 8 →
      preparedReturnOrdinary hlr j z = forward 1 z.1 (columnGridPrice j) • j.vector) ∧
    (r - (r - l) / 8 ≤ z.1 + z.2 →
      preparedReturnOrdinary hlr j z =
        forward 1 z.1 (columnGridPrice (returnedColumn j)) • (returnedColumn j).vector) := by
  let g := preparedReturnPulse (H := H) (P := P) hlr
  have hshape := contactEnvelope_inner_support hlr
  constructor
  · intro h
    have hθ := flightPulseProgress_zero_of_support g
      (show g.first ≤ l + (r - l) / 8 by change l ≤ _; linarith)
      (fun q hq => (hshape hq).1) h
    unfold preparedReturnOrdinary
    rw [show flightPulseProgress (preparedReturnPulse hlr) (z.1 + z.2) = 0 from hθ,
      flightBlend_zero]
  · intro h
    have hθ := flightPulseProgress_one_of_support g (fun q hq => (hshape hq).2) h
    unfold preparedReturnOrdinary
    rw [show flightPulseProgress (preparedReturnPulse hlr) (z.1 + z.2) = 1 from hθ,
      flightBlend_one, returnedColumn_grid_price, returnedColumn_vector]

theorem preparedReturnOrdinary_empty {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (ha : j.armed = true) (hp : j.level = some (parked d R s₀)) (z : ℝ × ℝ)
    (hafter : r ≤ z.1 + z.2) :
    (returnedColumn j).level = none ∧
      preparedReturnOrdinary hlr j z =
        forward 1 z.1 (columnGridPrice (returnedColumn j)) • (returnedColumn j).vector := by
  exact ⟨by simp [returnedColumn, ha, hp],
    (preparedReturnOrdinary_plateaus hlr j z).2 (by linarith)⟩

/-- The separately unarmed column has no reset transition, including
when it starts on the actual empty-body branch. -/
theorem preparedReturnOrdinary_unarmed {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (ha : j.armed = false) (z : ℝ × ℝ) :
    preparedReturnOrdinary hlr j z = forward 1 z.1 (columnGridPrice j) • j.vector := by
  have he : j.returned = j.vector := by simp [JointColumn.returned, ha]
  have hsum (τ : ℝ) : flightStay τ + flightCross τ = 1 := by
    unfold flightStay flightCross
    ring
  rw [preparedReturnOrdinary, he, flightBlend, ← add_smul, hsum, one_smul]

/-- The literal reset path supplies its own joint C¹ regularity. It uses
only the installed contact envelope and the two fixed physical columns. -/
theorem preparedReturnOrdinary_contDiff {l r : ℝ} (hlr : l < r) (j : JointColumn H P) :
    ContDiff ℝ 1 (preparedReturnOrdinary hlr j) := by
  let e := columnGridPrice j
  let g := preparedReturnPulse (H := H) (P := P) hlr
  let θ (z : ℝ × ℝ) := flightPulseProgress g (z.1 + z.2)
  have hθ : ContDiff ℝ 1 θ :=
    (flightPulseProgress_contDiff_one g).comp (contDiff_fst.add contDiff_snd)
  have hphase : ContDiff ℝ 1 (fun z : ℝ × ℝ => forward 1 z.1 e) := by
    unfold forward
    have h : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * e / 1) :=
      (contDiff_fst.mul contDiff_const).div_const _
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h))
  have hχ : ContDiff ℝ 1 (fun z => flightPhase (θ z)) := by
    unfold flightPhase cis
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hθ)))
  have hstay : ContDiff ℝ 1 (fun z => flightStay (θ z)) :=
    (contDiff_const.add hχ).div_const _
  have hcross : ContDiff ℝ 1 (fun z => flightCross (θ z)) :=
    (contDiff_const.sub hχ).div_const _
  exact hphase.smul ((hstay.smul contDiff_const).add (hcross.smul contDiff_const))

/-- All first derivatives match the incoming and returned branches at the
literal pulse seams, including the derivatives in the clock offset. -/
theorem preparedReturnOrdinary_seam_fderiv {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (z : ℝ × ℝ) :
    (z.1 + z.2 = l →
      fderiv ℝ (preparedReturnOrdinary hlr j) z =
        fderiv ℝ (fun y : ℝ × ℝ => forward 1 y.1 (columnGridPrice j) • j.vector) z) ∧
    (z.1 + z.2 = r →
      fderiv ℝ (preparedReturnOrdinary hlr j) z =
        fderiv ℝ (fun y : ℝ × ℝ =>
          forward 1 y.1 (columnGridPrice (returnedColumn j)) • (returnedColumn j).vector) z) := by
  constructor
  · intro hz
    let O : Set (ℝ × ℝ) := {y | y.1 + y.2 < l + (r - l) / 8}
    have hO : IsOpen O := isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    have hmem : z ∈ O := by change z.1 + z.2 < _; rw [hz]; linarith
    have hnear : preparedReturnOrdinary hlr j =ᶠ[𝓝 z]
        (fun y : ℝ × ℝ => forward 1 y.1 (columnGridPrice j) • j.vector) :=
      Filter.mem_of_superset (hO.mem_nhds hmem) (fun y hy =>
        (preparedReturnOrdinary_plateaus hlr j y).1 (show y.1 + y.2 < _ from hy).le)
    exact hnear.fderiv_eq
  · intro hz
    let O : Set (ℝ × ℝ) := {y | r - (r - l) / 8 < y.1 + y.2}
    have hO : IsOpen O := isOpen_lt continuous_const (continuous_fst.add continuous_snd)
    have hmem : z ∈ O := by change _ < z.1 + z.2; rw [hz]; linarith
    have hnear : preparedReturnOrdinary hlr j =ᶠ[𝓝 z]
        (fun y : ℝ × ℝ =>
          forward 1 y.1 (columnGridPrice (returnedColumn j)) • (returnedColumn j).vector) :=
      Filter.mem_of_superset (hO.mem_nhds hmem) (fun y hy =>
        (preparedReturnOrdinary_plateaus hlr j y).2 (show _ < y.1 + y.2 from hy).le)
    exact hnear.fderiv_eq

/-- The fixed-offset ordinary derivative uses the grid generator and
the literal reset operator on the same two-column path. -/
theorem preparedReturnOrdinary_hasDerivAt {l r : ℝ} (hlr : l < r) (j : JointColumn H P)
    (s ρ : ℝ) :
    let g := preparedReturnPulse (H := H) (P := P) hlr
    let w := preparedReturnOrdinary hlr j (s, ρ)
    HasDerivAt (fun u => preparedReturnOrdinary hlr j (u, ρ))
      ((-Complex.I) • (columnGridPrice j • w + g.op (s + ρ) w)) s := by
  let g := preparedReturnPulse (H := H) (P := P) hlr
  let e := columnGridPrice j
  let θ (u : ℝ) := flightPulseProgress g (u + ρ)
  let v (u : ℝ) := forward 1 u e • j.vector
  let w (u : ℝ) := forward 1 u e • j.returned
  have hθ : HasDerivAt θ (g.shape (s + ρ)) s := by
    simpa only [θ, Function.comp_def, one_smul] using (flightPulseProgress_hasDerivAt g (s + ρ)).scomp s
      ((hasDerivAt_id' s).add_const ρ)
  have hp : HasDerivAt (fun u : ℝ => forward 1 u e)
      ((-Complex.I) * (e : ℂ) * forward 1 s e) s := by
    have hd := (((hasDerivAt_id' s).mul_const e).ofReal_comp.const_mul (-Complex.I)).cexp
    simpa only [forward, div_one, id_eq, one_mul,
      mul_comm (Complex.exp (-Complex.I * ↑(s * e))) (-Complex.I * (e : ℂ))] using hd
  have hv : HasDerivAt v ((-Complex.I) • (e • v s) + 0) s := by
    simpa only [add_zero, v, ← Complex.coe_smul, smul_smul, mul_assoc] using hp.smul_const j.vector
  have hw : HasDerivAt w ((-Complex.I) • (e • w s) + 0) s := by
    simpa only [add_zero, w, ← Complex.coe_smul, smul_smul, mul_assoc] using hp.smul_const j.returned
  have hinv : Function.Involutive (returnGate H P) := by
    unfold returnGate columnInvolutionUnitary
    exact Submodule.reflection_involutive _
  have happ : g.applied (s + ρ) = unitaryOp (returnGate H P) := positivePulse_applied _ _ _ _ _
  have hop : g.op (s + ρ) =
      (Real.pi / 2 * g.shape (s + ρ)) • (1 - g.applied (s + ρ)) := by
    rw [happ]
    change contactEnvelope hlr (s + ρ) • logValue (positiveUnitaryLog (returnGate H P)) = _
    rw [swapLog_twoCycle _ hinv, smul_smul, mul_comm (contactEnvelope hlr (s + ρ))]
    rfl
  have hx : g.applied (s + ρ) (v s) = w s := by
    rw [happ]
    change returnGate H P (forward 1 s e • j.vector) = _
    rw [map_smul, returnGate_apply]
  have hy : g.applied (s + ρ) (w s) = v s := by
    rw [← hx, happ]
    exact hinv (v s)
  have hdef : flightBlendDefect (g.shape (s + ρ)) (θ s) (g.applied (s + ρ)) (v s) (w s)
      (0 : E.kit.H.E) 0 = 0 := by
    simp [flightBlendDefect, flightBlend, hx, hy]
  have hd := (flightBlend_residual (g.op (s + ρ)) (g.applied (s + ρ))
    (g.envelope.2.1 (s + ρ)) hop hθ hv hw).1
  have hpath (u : ℝ) :
      flightBlend (θ u) (v u) (w u) = preparedReturnOrdinary hlr j (u, ρ) := by
    simp only [preparedReturnOrdinary, θ, g, e, v, w, flightBlend, smul_add, smul_smul]
    rw [mul_comm (flightStay _) (forward _ _ _), mul_comm (flightCross _) (forward _ _ _)]
  have hlin :
      flightBlend (θ s) (e • v s) (e • w s) = e • flightBlend (θ s) (v s) (w s) := by
    simp only [← Complex.coe_smul, flightBlend, smul_add, smul_smul]
    rw [mul_comm (flightStay _) (e : ℂ), mul_comm (flightCross _) (e : ℂ)]
  simpa only [hdef, add_zero, hlin, hpath] using hd

/-- After elapsed/clock cancellation, the only remaining comparison
generator is the grid price and the literal reset at the physical clock
position, with the original prepared envelope. -/
theorem preparedReturnClock_grid_reset_ae (ξ : Dial R) (hR : 0 < R)
    {l r : ℝ} (hlr : l < r) (j : JointColumn H P) (s : ℝ) :
    let g := preparedReturnPulse (H := H) (P := P) hlr
    let hv := preparedReturnOrdinary_contDiff hlr j
    let D := postdriveClockVectorDerivative ξ hR hv s (1, 0)
    let P := (-Complex.I) • postdriveClockVectorDerivative ξ hR hv s (0, 1)
    (Complex.I • D - P : (ClockL2 E.kit.H).E) =ᵐ[volume] fun q =>
      let w := preparedReturnOrdinary hlr j (s, q - s)
      initialClockProfile ξ (q - s) • (columnGridPrice j • w + g.op q w) := by
  dsimp only
  refine (postdriveClockVector_transport_ae ξ hR (preparedReturnOrdinary_contDiff hlr j) s).mono
    (fun q he => ?_)
  rw [he]
  let v := preparedReturnOrdinary hlr j
  have hF : HasFDerivAt v (fderiv ℝ v (s, q - s)) (s, q - s) :=
    ((preparedReturnOrdinary_contDiff hlr j).differentiable (by norm_num)
    (s, q - s)).hasFDerivAt
  have hinner : HasDerivAt (fun u : ℝ => (u, q - s)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s (q - s))
  have hd := hF.comp_hasDerivAt_of_eq s hinner rfl
  have hq : s + (q - s) = q := by ring
  have h := hd.unique (preparedReturnOrdinary_hasDerivAt hlr j s (q - s))
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  change Complex.I • (initialClockProfile ξ (q - s) • fderiv ℝ v (s, q - s) (1, 0)) = _
  rw [h, hq, smul_comm Complex.I (initialClockProfile ξ (q - s))]
  congr 1
  rw [smul_smul, hI, one_smul]

/-- The clock column for the literal prepared return comes with a total
elapsed derivative and the physical tick on the original mounted dial. -/
theorem preparedReturnOrdinary_autonomous_projection (Y : Engine E) (hR : 1 ≤ R) {B : ℝ}
    (hB : ∀ q, ‖Y.schedule q‖ ≤ B) {l r : ℝ} (hlr : l < r) (j : JointColumn H P) :
    ∃ U : Iso Y.H (ClockL2 E.kit.H),
      Y.control = sandwich U.toContinuousLinearMap (clockMultiply Y.schedule Y.positive.2.1 hB) ∧
      ∀ s ∈ Icc (loadTime R) Y.stop,
        let hr := zero_lt_one.trans_le hR
        let A := U.toContinuousLinearMap.adjoint
        let hv := preparedReturnOrdinary_contDiff hlr j
        let φ := postdriveClockVector Y.dial hr hv
        let D := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
        let P := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
        HasDerivAt (fun t => A (φ t)) (A D) s ∧
          A P = clockTick Y (A (φ s)) ∧
          Complex.I • A D - clockTick Y (A (φ s)) = A (Complex.I • D - P) :=
  postdriveClock_autonomous_projection Y hR hB (preparedReturnOrdinary_contDiff hlr j)

end QG.Scalar.Records
