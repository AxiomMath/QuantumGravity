import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedFlightCoherentPropagation
import QG.Scalar.BlackHoles.Records.OpticalTransport.MovingFlightAxis

/-! Simultaneous guarded coefficient flow and the placed operator residual on one cell. -/

noncomputable section

set_option maxHeartbeats 1000000

open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}
variable {K : Hilbert} {α : Type} [Fintype α]

/-- The positive Hamiltonian of an involutive exchange, before inserting
its scalar pulse envelope. -/
def flightExchangeHamiltonian (S : Op K) : Op K :=
  (Real.pi / 2 : ℝ) • (1 - S)

/-- The simultaneous coefficient generator on one cell. The bulk may
include the retained free coefficient motion. Every active exchange uses
its original envelope at the same date. -/
def flightCellCoefficientGenerator (g : α → Pulse E.kit.H) (a b : ℝ) (n : ℕ)
    (bulk : ℝ → Op K) (S : α → ℝ → Op K) (q : ℝ) : Op K :=
  bulk q + ∑ i ∈ flightWindowActive g a b n,
    (g i).shape q • ((-Complex.I) • flightExchangeHamiltonian (S i q))

/-- A flow for the simultaneous sum, with coefficient norm preserved even
when active exchanges fail to commute. -/
theorem exists_flightCellCoefficientEvolution (g : α → Pulse E.kit.H) (a b : ℝ) (n : ℕ)
    (bulk : ℝ → Op K) (S : α → ℝ → Op K)
    (hbulk : ∀ q, (bulk q).adjoint = -bulk q) (hbulkC : Continuous bulk)
    (hS : ∀ i q, (S i q).adjoint = S i q) (hSC : ∀ i, Continuous (S i)) :
    ∃ U : ℝ → Unitary K K, (∀ v, U (flightWindowDate g a b n) v = v) ∧
      ∀ q, HasDerivAt (fun s => unitaryOp (U s))
        (flightCellCoefficientGenerator g a b n bulk S q * unitaryOp (U q)) q := by
  apply exists_normUnitaryEvolution
  · intro q
    have hb : star (bulk q) = -bulk q := hbulk q
    have hterm (i : α) :
        star ((g i).shape q • ((-Complex.I) • flightExchangeHamiltonian (S i q))) =
          -((g i).shape q • ((-Complex.I) • flightExchangeHamiltonian (S i q))) := by
      have hs : star (S i q) = S i q := hS i q
      simp [flightExchangeHamiltonian, ← Complex.coe_smul, star_smul, star_sub, hs]
    change star (flightCellCoefficientGenerator g a b n bulk S q) = _
    simp only [flightCellCoefficientGenerator, star_add, star_sum, hb, hterm,
      Finset.sum_neg_distrib, neg_add]
  · refine hbulkC.add (continuous_finsetSum _ fun i _ => ?_)
    exact ((g i).envelope.1 0).continuous.smul
      (((continuous_const.sub (hSC i)).const_smul (Real.pi / 2 : ℝ)).const_smul (-Complex.I))

variable {Y : Engine E}

/-- Each literal stage installs a positive two-cycle, including the rail
stages reached while another control is active. -/
theorem reachedFlightPulse_positiveSwap {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}
    {L : Route t} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
    {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
    {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
    {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}
    (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (i : ReachedFlightStage t) :
    positiveSwap (reachedFlightPulse A pose hR hm i) := by
  rcases i with ⟨u, j | b⟩
  · exact relayChain_positiveSwap Z (relayLaunchFirst t) (fun v => (relayLaunch_margin t hR v).1) u j
  · cases b
    · exact scheduledLaunchPulse_positiveSwap A pose hR u
    · exact scheduledReadPulse_positiveSwap A pose hR hm u

/-- Pull the positive exchange generator into the actual autonomous
carrier, retaining the given pulse envelope. -/
theorem flightCell_mountedExchange (Y : Engine E) (g : Pulse E.kit.H) (hg : positiveSwap g)
    (q : ℝ) : Y.parts.left.pull (g.op q) =
      g.shape q • flightExchangeHamiltonian (Y.parts.left.pull (g.applied q)) := by
  rw [hg q]
  change (Y.parts.left.pull.restrictScalars ℝ) ((Real.pi / 2 * g.shape q) •
    (1 - g.applied q)) = _
  rw [map_smul]
  change (Real.pi / 2 * g.shape q) • Y.parts.left.pull (1 - g.applied q) = _
  rw [map_sub, Y.parts.left.total, flightExchangeHamiltonian, smul_smul,
    mul_comm (g.shape q)]

/-- After differentiating the placed chart, each simultaneous exchange
contributes its own envelope times the operator intertwiner defect. -/
theorem flightCell_placedResidual (Y : Engine E) (g : α → Pulse E.kit.H)
    (a b : ℝ) (n : ℕ) (hg : ∀ i, positiveSwap (g i))
    (bulk : ℝ → Op K) (S : α → ℝ → Op K) (q : ℝ)
    (place place' bare : K.E →L[ℂ] Y.H.E) (v : K.E) :
    Complex.I • (place' v + place (flightCellCoefficientGenerator g a b n bulk S q v)) -
      (bare v + ∑ i ∈ flightWindowActive g a b n,
        Y.parts.left.pull ((g i).op q) (place v)) =
      (Complex.I • (place' + place.comp (bulk q)) - bare) v +
        ∑ i ∈ flightWindowActive g a b n,
          (g i).shape q • (place.comp (flightExchangeHamiltonian (S i q)) -
            (flightExchangeHamiltonian (Y.parts.left.pull ((g i).applied q))).comp place) v := by
  simp only [flightCellCoefficientGenerator, add_apply, sum_apply, map_add,
    map_sum, ← Complex.coe_smul, smul_apply, map_smul, smul_add, Finset.smul_sum,
    sub_apply, ContinuousLinearMap.comp_apply, smul_sub]
  rw [Finset.sum_sub_distrib]
  have hm (i : α) := flightCell_mountedExchange Y (g i) (hg i) q
  simp only [hm, smul_apply, ← Complex.coe_smul]
  have hI (i : α) : Complex.I • (↑((g i).shape q) : ℂ) •
        (-Complex.I) • place (flightExchangeHamiltonian (S i q) v) =
      (↑((g i).shape q) : ℂ) • place (flightExchangeHamiltonian (S i q) v) := by
    simp only [smul_smul]
    congr 1
    rw [mul_left_comm, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
  simp only [hI]
  abel

/-- Convert an operator decomposition of the placed residual into the
calendar cell bound for a single coherent coefficient vector. -/
def ReachedFlightCellComparison.ofOperators (Y : Engine E) (g : α → Pulse E.kit.H)
    (a b : ℝ) (n : ℕ) (place : ℝ → K.E →L[ℂ] Y.H.E) (z : ℝ → K.E)
    (velocity energy : ℝ → Y.H.E) (amplitude bulk : ℝ) (exchange : α → ℝ)
    (bulkResidual : ℝ → K.E →L[ℂ] Y.H.E) (pulseResidual : α → ℝ → K.E →L[ℂ] Y.H.E)
    (hamp : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      ‖z q‖ = amplitude)
    (hderiv : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      HasDerivAt (fun s => place s (z s)) (velocity q) q)
    (hgraph : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      Graph Y.total.operator (place q (z q)) (energy q))
    (hint : IntervalIntegrable (fun q => Complex.I • velocity q - energy q) volume
      (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)))
    (hres : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      Complex.I • velocity q - energy q =
        bulkResidual q (z q) + ∑ i ∈ flightWindowActive g a b n,
          (g i).shape q • pulseResidual i q (z q))
    (hbulk : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      ‖bulkResidual q‖ ≤ bulk)
    (hpulse : ∀ q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)),
      ∀ i ∈ flightWindowActive g a b n, ‖pulseResidual i q‖ ≤ exchange i) :
    ReachedFlightCellComparison Y g a b n
      (place (flightWindowDate g a b n) (z (flightWindowDate g a b n)))
      (place (flightWindowDate g a b (n + 1)) (z (flightWindowDate g a b (n + 1))))
      amplitude bulk exchange where
  column := fun q => place q (z q)
  velocity := velocity
  energy := energy
  first := rfl
  last := rfl
  derivative := hderiv
  graph := hgraph
  integrable := hint
  residual q hq := by
    have hv (M : K.E →L[ℂ] Y.H.E) {r : ℝ} (hr : ‖M‖ ≤ r) : ‖M (z q)‖ ≤ r * amplitude := by
      rw [← hamp q hq]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    rw [hres q hq, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (hv _ (hbulk q hq)) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hshape := (g i).envelope.2.1 q
    rw [norm_smul, Real.norm_of_nonneg hshape, mul_comm (exchange i) ((g i).shape q), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _ (hpulse q hq i hi)) hshape

end QG.Scalar.Records
