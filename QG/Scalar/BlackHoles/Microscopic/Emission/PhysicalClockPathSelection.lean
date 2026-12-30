import QG.Scalar.BlackHoles.Microscopic.Residence.ContactPathCross
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
import QG.Canonical.BlackHoles.ClockRun
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPathMean
import QG.Scalar.BlackHoles.Evaporation.Observations.Menu

/-! The clock loss of retained ordinary contact histories on the finite
level set used by stationary mixer selection. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open scoped Classical ComplexConjugate ENNReal Matrix

namespace QG.Scalar.Microscopic.PhysicalClockPathSelection

private def boundedLevel {J : Finset ℕ} (j : J) : Fin (J.sup id + 1) :=
  ⟨j.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩

/-- The original debit and destination word, indexed by the selector's levels. -/
abbrev Word {J : Finset ℕ} (u v : J) := ContactPathWord (boundedLevel u) (boundedLevel v)

variable {s : IdleLaw.Setting} {d : Mesh s} {J : Finset ℕ}

/-- The actual unmixed contact matrix on the finite selection set. -/
abbrev contact (D : Allocation d) (F : Barrier) (u v : J) (a : Word u v) :
    Matrix (Fin (dimension d v.val)) (Fin (dimension d u.val)) ℂ :=
  contactPathMatrix D F (boundedLevel u) (boundedLevel v) a

/-- Every strict ordinary transition uses the canonical contact matrix
with the source mixer from the installed tuple. -/
theorem stationary_read (A : StationaryContactData d) (D : Allocation d) (F : Barrier)
    (u v : J) (a : Word u v) (hOrd : main d u.val ∨ lowRange d u.val) (hstrict : v < u)
    (k : Fin (dimension d v.val)) (i : Fin (dimension d u.val)) :
    (stationaryGates A D F).C (v.val, k.val, a.val) (u.val, i.val, 0) =
      (contact D F u v a * A.mix u.val) k i := by
  have ha : a.val ≠ 0 := by
    intro hz
    have hv : u.val - index a.val = v.val := a.property.2
    have hlt : v.val < u.val := hstrict
    rw [hz, show index (0 : IdleLaw.Word) = 0 by simp [index], Nat.sub_zero] at hv
    exact (Nat.ne_of_lt hlt) hv.symm
  exact (stationaryGates A D F).positive u.val hOrd i (v.val, k.val, a.val) ha

/-- A finite injective list of strict contact paths with a common start and
finish, tested on a unit incident body vector fixed before the draw. -/
structure RetainedPaths (d : Mesh s) (J : Finset ℕ) where
  start : J
  finish : J
  count : ℕ
  path : Fin count → StrictMixerPath Word start finish
  injective_path : Function.Injective path
  incident : Fin (dimension d start.val) → ℂ
  unit_incident : Matrix.trace (Matrix.vecMulVec incident (star incident)) = 1

namespace RetainedPaths

variable (D : Allocation d) (F : Barrier) (P : RetainedPaths d J)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The fixed signed section errors, combined with the coherent live body
columns on the supplied mixer tuple. -/
def coherent (e : Fin P.count → E) (U : MixerTuple (fun u : J => dimension d u.val)) :
    PiLp 2 (fun _ : Fin (dimension d P.finish.val) => E) :=
  ∑ i, QG.Scalar.Evaporation.ClockPathMean.column (contact D F) P.path P.incident e i U

/-- Form the coherent difference from fixed actual and ideal sections
that have the same path coefficients. -/
theorem coherent_sub (f g : Fin P.count → E)
    (U : MixerTuple (fun u : J => dimension d u.val)) :
    P.coherent D F (fun i => f i - g i) U = P.coherent D F f U - P.coherent D F g U := by
  have h (i : Fin P.count) : QG.Scalar.Evaporation.ClockPathMean.column (contact D F) P.path P.incident
        (fun i => f i - g i) i U =
      QG.Scalar.Evaporation.ClockPathMean.column (contact D F) P.path P.incident f i U -
        QG.Scalar.Evaporation.ClockPathMean.column (contact D F) P.path P.incident g i U := by
    unfold QG.Scalar.Evaporation.ClockPathMean.column
    rw [← WithLp.toLp_sub]
    congr 1
    funext j
    exact smul_sub _ _ _
  simp only [coherent, h, Finset.sum_sub_distrib]

/-- The diagonal of the clock error under the original strict-path weights. -/
def weightedError (e : Fin P.count → E) : ℝ :=
  ∑ i, (StrictMixerPath.numericalWeight (contact D F) (P.path i)).re * ‖e i‖ ^ 2

/-- Exact Haar mean, allowing different contact paths to have overlapping
clock sections in their common terminal Hilbert space. -/
theorem integral_coherent (e : Fin P.count → E) :
    (∫ U, ‖P.coherent D F e U‖ ^ 2 ∂mixerTupleHaar (fun u : J => dimension d u.val)) =
      P.weightedError D F e :=
  QG.Scalar.Evaporation.ClockPathMean.integral_coherent_loss_unit (contact D F) P.path P.injective_path
    (fun u v => contactPathMatrix_crossTrace_zero D F (boundedLevel u) (boundedLevel v))
    P.incident P.unit_incident e

end RetainedPaths

variable {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
variable (D : Allocation d) (F : Barrier)

/-- Physical input for one of the whole-column tests. The retained sections are fixed
before the draw, and the omitted column is measured in the very same terminal `Lp` as the
actual and ideal columns. -/
structure Comparison (C : QG.Scalar.Evaporation.ClockTests (MixerTuple (fun u : J => dimension d u.val)) frame fibre)
    (j : QG.Scalar.Evaporation.ClockTest) where
  paths : RetainedPaths d J
  sectionSpace : Hilbert
  error : Fin paths.count → sectionSpace.E
  omitted : MixerTuple (fun u : J => dimension d u.val) → Lp (fibre j).E 2 (terminalMeasure frame)
  omittedBudget : ℝ
  omittedIntegrable : Integrable (fun U => ‖omitted U‖ ^ 2)
    (mixerTupleHaar (fun u : J => dimension d u.val))
  omittedMean : (∫ U, ‖omitted U‖ ^ 2 ∂mixerTupleHaar (fun u : J => dimension d u.val)) ≤
    omittedBudget
  whole : ∀ᵐ U ∂mixerTupleHaar (fun u : J => dimension d u.val),
    ‖C.actual j U - C.ideal j U‖ ≤ ‖paths.coherent D F error U‖ + ‖omitted U‖

/-- A retained read followed by a contractive output map gives the whole
comparison from an exact retained-plus-omitted column identity. This also
applies to norm-preserving conjugate reads. -/
theorem whole_of_decomposition
    {C : QG.Scalar.Evaporation.ClockTests (MixerTuple (fun u : J => dimension d u.val)) frame fibre} {j : QG.Scalar.Evaporation.ClockTest}
    (paths : RetainedPaths d J) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : Fin paths.count → E)
    (read : MixerTuple (fun u : J => dimension d u.val) →
      PiLp 2 (fun _ : Fin (dimension d paths.finish.val) => E) → Lp (fibre j).E 2 (terminalMeasure frame))
    (omitted : MixerTuple (fun u : J => dimension d u.val) → Lp (fibre j).E 2 (terminalMeasure frame))
    (hread : ∀ (U : MixerTuple (fun u : J => dimension d u.val))
      (v : PiLp 2 (fun _ : Fin (dimension d paths.finish.val) => E)), ‖read U v‖ ≤ ‖v‖)
    (h : ∀ᵐ U ∂mixerTupleHaar (fun u : J => dimension d u.val),
      C.actual j U - C.ideal j U = read U (paths.coherent D F e U) + omitted U) :
    ∀ᵐ U ∂mixerTupleHaar (fun u : J => dimension d u.val),
      ‖C.actual j U - C.ideal j U‖ ≤ ‖paths.coherent D F e U‖ + ‖omitted U‖ := by
  refine h.mono fun U hU => ?_
  let x := paths.coherent D F e U
  calc
    ‖C.actual j U - C.ideal j U‖ = ‖read U x + omitted U‖ := congrArg norm hU
    _ ≤ ‖read U x‖ + ‖omitted U‖ := norm_add_le (read U x) (omitted U)
    _ ≤ ‖x‖ + ‖omitted U‖ := add_le_add (hread U x) le_rfl

/-- The norm loss of one original test, with the retained and omitted
squared means visible. -/
theorem Comparison.loss_le
    {C : QG.Scalar.Evaporation.ClockTests (MixerTuple (fun u : J => dimension d u.val)) frame fibre} {j : QG.Scalar.Evaporation.ClockTest}
    (H : Comparison D F C j) :
    (∫⁻ U, ENNReal.ofReal (C.loss j U) ∂mixerTupleHaar (fun u : J => dimension d u.val)) ≤
      ENNReal.ofReal (2 * H.paths.weightedError D F H.error + 2 * H.omittedBudget) :=
  QG.Scalar.Evaporation.ClockPathMean.clock_loss_le (contact D F) H.paths.path H.paths.injective_path
    (fun u v => contactPathMatrix_crossTrace_zero D F (boundedLevel u) (boundedLevel v))
    H.paths.incident H.paths.unit_incident H.error C j (fun U => ‖H.omitted U‖)
    H.omittedIntegrable H.omittedMean H.whole

/-- The exact `hclock` consumed by `strictVisitMenu_with_extra` and
`exists_commonStationaryWalk` for the original seven tests at every grid point. -/
theorem menu_clock_loss_le (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple (fun u : J => dimension d u.val)) frame fibre)
    (clockInner : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ) (r : ℝ≥0∞) (b k : ℕ)
    (comparison : ∀ j p, Comparison D F (clock p) j)
    (hbudget : ∀ j p,
      ENNReal.ofReal (2 * (comparison j p).paths.weightedError D F (comparison j p).error +
        2 * (comparison j p).omittedBudget) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k) :
    ∀ j p,
      (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar (fun u : J => dimension d u.val)) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k :=
  fun j p => (Comparison.loss_le D F (comparison j p)).trans (hbudget j p)

section Radial

open QG.Canonical.PolygonView (Chart Shapes)

/-- The common diagonal energy for a live packed bin and its inverse. -/
def binCenter (p : Packed s) (j : Fin p.bins) : ℝ :=
  reserve s / 2 + (j.val + 1 / 2 : ℝ) * p.width

/-- Pointwise forward energy error on each signed live summand of
`Shapes.liveWave`. The physical pulse is supported in the middle of its bin. -/
theorem live_forward_bin (p : Packed s) {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} (M : Shapes A p) (a : Fin 2) (e : QG.Canonical.PartnerFrame.Signs)
    (j : Fin p.bins) (l : Fin (p.size j)) (f : Wave) (ζ : ℝ) (y : Shape41) :
    let w := waveGram (p.v j l) f * p.pulse j ζ * M.live a e j l y
    ‖((ζ - binCenter p j : ℝ) : ℂ) * w‖ ≤ (p.width / 4) * ‖w‖ := by
  dsimp only
  by_cases h : p.pulse j ζ = 0
  · simp [h]
  · have hs := (p.middle j).2 (subset_tsupport _ h)
    change ζ ∈ Metric.ball (binCenter p j) (p.width / 4) at hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)

/-- Applied inverse energy error on each recovered live basis section.
The coefficient may carry all residual Fock data at the fixed external coordinates. -/
theorem live_inverse_bin (p : Packed s) (j : Fin p.bins) (l : Fin (p.size j))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E) :
    ∀ᵐ η ∂(volume : Measure ℝ),
      ‖((η - binCenter p j : ℝ) : ℂ) • (p.v j l η • w)‖ ≤
        (p.width / 2) * ‖p.v j l η • w‖ := by
  filter_upwards [((p.columns j).2.1 l).2] with η hη
  by_cases h : η ∈ p.I j
  · rw [p.slices j] at h
    have hlo := h.1
    have hhi := h.2
    have ha : |η - binCenter p j| ≤ p.width / 2 := by
      apply abs_le.mpr
      constructor <;> unfold binCenter <;> linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [Set.indicator_of_notMem h] at hη
    simp [hη]

/-- The spent slot's signed profile and its canonical radial inverse
cancel the actual departure phase at the same recovered coordinate. -/
theorem spent_inverse_profile (p : Packed s) {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} (M : Shapes A p) (d : Mesh s)
    (a : Fin 3) (e : QG.Canonical.PartnerFrame.Signs) (date : Option ℕ) (η : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (w : E)
    (read : Shape41 → E)
    (hread : ∀ᵐ y ∂volume, read y = (clockLeave d date η * M.spent a e date y) • w) :
    (∫ y, conj (clockLeave d date η * M.spent a e date y) • read y) = w := by
  have hnorm : ‖clockLeave d date η‖ = 1 := by
    exact Complex.norm_exp_I_mul_ofReal _
  calc
    _ = ∫ y, (((‖M.spent a e date y‖ : ℝ) ^ 2 : ℝ) : ℂ) • w := by
      apply integral_congr_ae
      filter_upwards [hread] with y hy
      rw [hy, smul_smul, Complex.conj_mul', norm_mul, hnorm, one_mul, Complex.ofReal_pow]
    _ = w := by
      rw [integral_smul_const, integral_complex_ofReal, (M.spentLaw a e date).2.1]
      simp

end Radial

section SpentRead

open QG.Canonical.BH.IdleLaw (Table Placement Chart Link Live radialInverse)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {coupling : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f coupling F}
  {b : Radius} {price : Body.Calibration b} {Y : Body.Assignment f price}
  {T : Table B} {D : Placement Y T} {L : Chart D} (N : Link D L)

/-- The literal spent radial inverse in `ClockRun` decodes a retained
signed product section of the actual physical view at fixed external coordinates. -/
theorem spent_radialInverse (key : Live B) (a : Fin 3) (date : Option ℕ)
    (g : Mat3) (e : QG.Canonical.PartnerFrame.Signs) (k : Space3) (η : ℝ) (v q : x.H.E)
    (hread : ∀ᵐ y ∂volume,
      (N.image key).view (.departed a date) v (g, k, η, y) =
        (clockLeave (T.atKey key).d date η * (T.atKey key).polygonShapes.spent a e date y) • q) :
    radialInverse N key (.departed a date) g e k η v = q :=
  spent_inverse_profile (T.atKey key).packed (T.atKey key).polygonShapes (T.atKey key).d
    a e date η q _ hread

end SpentRead

end QG.Scalar.Microscopic.PhysicalClockPathSelection
