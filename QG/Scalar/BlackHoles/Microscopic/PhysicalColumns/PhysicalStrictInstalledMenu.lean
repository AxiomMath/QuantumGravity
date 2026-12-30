import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictOmission
import QG.Scalar.BlackHoles.Microscopic.Residence.CommonStationarySelection
import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarProductVariance
import QG.Scalar.BlackHoles.Evaporation.Observations.SelectionMoments

/-! The routed frontier clock columns in the simultaneous finite Haar menu. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open scoped Classical ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStrictInstalledMenu

open PhysicalStrictOmission (History HistoryAt histories pathAt pathAt_injective weight)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyClock BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (gridContact)

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- The actual and reference sections of one clock input share the same
strict routed frontier, before the common mixer draw. -/
structure FrontierClock (D : Allocation d) (J : Finset ℕ) (frame : Measure Mat3)
    (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert) where
  start : J
  stop : History start → Prop
  depth : ℕ
  accept : QG.Scalar.Evaporation.ClockTest → History start → Prop
  spectator : QG.Scalar.Evaporation.ClockTest → J → Hilbert
  sections : ∀ (j : QG.Scalar.Evaporation.ClockTest) (t : J), HistoryAt (histories D stop depth) t →
    Fin (BodyDim d start) → (spectator j t).E
  reference : ∀ (j : QG.Scalar.Evaporation.ClockTest) (t : J), HistoryAt (histories D stop depth) t →
    Fin (BodyDim d start) → (spectator j t).E
  place : ∀ j, BodyClock d (fun t => (spectator j t).E) →ₗᵢ[ℂ]
    Lp (fibre j).E 2 (terminalMeasure frame)

namespace FrontierClock

variable {D : Allocation d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (P : FrontierClock D J frame fibre) (F : Barrier)

local notation "Dim" => BodyDim d (J := J)
local notation "Output" => (fun j => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame))

/-- The canonical history family for each of the seven comparisons. -/
abbrev family := histories D P.stop P.depth

/-- The paths are independent of the clock-test label. -/
def path (_ : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) := pathAt i

theorem path_injective (j : QG.Scalar.Evaporation.ClockTest) (t : J) : Function.Injective (P.path j t) :=
  pathAt_injective P.family t

private def accepts (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) : Prop :=
  P.accept j i.val.val

/-- The actual omitted paths are placed in the same terminal fibre as
the retained comparison. -/
def omitted (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) : Output j :=
  P.place j (PhysicalStrictOmission.omittedColumn D F P.accept P.family P.sections j U)

theorem omitted_continuous (j : QG.Scalar.Evaporation.ClockTest) : Continuous (P.omitted F j) :=
  (P.place j).continuous.comp
    (PhysicalStrictOmission.omittedColumn_continuous D F P.accept P.family P.sections j)

def retained (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) : Output j :=
  P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections P.accepts) j U)

private theorem retained_continuous (j : QG.Scalar.Evaporation.ClockTest) : Continuous (P.retained F j) :=
  (P.place j).continuous.comp (QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous D F P.path _ j)

/-- The finite comparison with the retained reference and the actual omitted component of
the original routed frontier. -/
def tests : QG.Scalar.Evaporation.ClockTests (MixerTuple Dim) frame fibre :=
  QG.Scalar.Evaporation.ClockFiniteColumns.tests D F P.path (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections P.accepts)
    P.place (QG.Scalar.Evaporation.ClockOmittedHistories.included P.reference P.accepts)
    (P.omitted F) (P.omitted_continuous F)

theorem tests_loss_continuous (j : QG.Scalar.Evaporation.ClockTest) : Continuous ((P.tests F).loss j) :=
  QG.Scalar.Evaporation.ClockFiniteColumns.tests_loss_continuous D F P.path _ P.place _
    (P.omitted F) (P.omitted_continuous F) j

/-- The actual test column is exactly the placed full frontier column. -/
theorem tests_actual (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    (P.tests F).actual j U = P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path P.sections j U) := by
  change P.retained F j U + P.omitted F j U = _
  rw [omitted, ← PhysicalStrictOmission.full_sub_retained D F P.accept P.family P.sections j U]
  change _ + P.place j
    (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path P.sections j U -
      QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path
        (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections P.accepts) j U) = _
  rw [map_sub, retained]
  abel

theorem tests_ideal (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    (P.tests F).ideal j U = P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path
      (QG.Scalar.Evaporation.ClockOmittedHistories.included P.reference P.accepts) j U) := rfl

private theorem actual_continuous (j : QG.Scalar.Evaporation.ClockTest) : Continuous ((P.tests F).actual j) :=
  (P.retained_continuous F j).add (P.omitted_continuous F j)

private theorem actual_sub_retained (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    (P.tests F).actual j U - P.retained F j U = P.omitted F j U := by
  change P.retained F j U + P.omitted F j U - P.retained F j U = _
  abel

/-- The retained coefficient discrepancy paid with the original strict
numerical weights, before the omitted-event allowance. -/
def retainedCost (j : QG.Scalar.Evaporation.ClockTest) : ℝ :=
  ∑ t, ∑ i : HistoryAt P.family t, if P.accept j i.val.val then
    weight D F i.val.val * ∑ a, ‖P.sections j t i a - P.reference j t i a‖ ^ 2
    else 0

private theorem masked_cost_eq_retainedCost (j : QG.Scalar.Evaporation.ClockTest) :
    (∑ t, ∑ i : HistoryAt P.family t, (StrictMixerPath.numericalWeight (gridContact D F)
      (P.path j t i)).re * ∑ a, ‖QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections P.accepts j t i a -
        QG.Scalar.Evaporation.ClockOmittedHistories.included P.reference P.accepts j t i a‖ ^ 2) =
      P.retainedCost F j := by
  unfold retainedCost
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  have hw : (StrictMixerPath.numericalWeight (gridContact D F) (P.path j t i)).re =
      weight D F i.val.val := congrArg (weight D F) (PhysicalStrictOmission.pathAt_history i)
  by_cases h : P.accept j i.val.val <;> simp [QG.Scalar.Evaporation.ClockOmittedHistories.included, accepts, h, hw]

/-- The exact omitted-event bound at one test, with its incident section
envelope. The event belongs to the fixed entrance's routed frontier. -/
structure OmissionAllowance (j : QG.Scalar.Evaporation.ClockTest) where
  envelope : ℝ
  eventBound : ℝ
  envelope_nonneg : 0 ≤ envelope
  section_le : ∀ t (i : HistoryAt P.family t), ¬ P.accept j i.val.val →
    ∑ a, ‖P.sections j t i a‖ ^ 2 ≤ envelope
  event_le : PhysicalStrictOmission.omittedMass D F P.stop P.depth P.accept j ≤ eventBound

abbrev OmissionAllowance.cost {j : QG.Scalar.Evaporation.ClockTest} (B : P.OmissionAllowance F j) : ℝ :=
  B.envelope * B.eventBound

theorem omitted_integral_le (j : QG.Scalar.Evaporation.ClockTest) (B : P.OmissionAllowance F j) :
    (∫ U, ‖P.omitted F j U‖ ^ 2 ∂mixerTupleHaar Dim) ≤ B.cost := by
  have hint : Integrable (fun U => ‖P.omitted F j U‖ ^ 2) (mixerTupleHaar Dim) :=
    ((P.omitted_continuous F j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact PhysicalStrictOmission.placed_omitted_integral_le_of_budget D F P.stop P.depth P.accept
    P.sections j (fun _ a => P.place j a) (fun _ a => le_of_eq ((P.place j).norm_map a))
    hint B.envelope_nonneg B.section_le B.event_le

/-- Combine the retained reference discrepancy and the placed omitted
mass on the original product Haar draw. -/
theorem tests_integral_le (j : QG.Scalar.Evaporation.ClockTest) (B : P.OmissionAllowance F j) :
    (∫⁻ U, ENNReal.ofReal ((P.tests F).loss j U) ∂mixerTupleHaar Dim) ≤
      ENNReal.ofReal (2 * P.retainedCost F j + 2 * B.cost) := by
  have h := QG.Scalar.Evaporation.ClockFiniteColumns.tests_loss_le D F P.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections P.accepts) P.place
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.reference P.accepts) (P.omitted F)
    (P.omitted_continuous F) P.path_injective j
  rw [masked_cost_eq_retainedCost] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.omitted_integral_le F j B) (by norm_num))))

/-- The real retained-plus-omitted budget supplies the exact clock moment
used in the simultaneous dyadic menu. -/
theorem tests_selection_budget (j : QG.Scalar.Evaporation.ClockTest) (B : P.OmissionAllowance F j)
    {r δ : ℝ} (hr : 0 < r) (C k : ℕ)
    (h : (2 * P.retainedCost F j + 2 * B.cost) * r ^ (C + k + 2) ≤ δ ^ 2) :
    (∫⁻ U, ENNReal.ofReal ((P.tests F).loss j U) ∂mixerTupleHaar Dim) ≤
      ENNReal.ofReal (δ ^ 2) * QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) C k :=
  (P.tests_integral_le F j B).trans (QG.Scalar.Evaporation.ClockPathMean.ofReal_le_selectionAllowance hr C k h)

/-- The real scalar effect on the very same placed full frontier. -/
def effectError (j : QG.Scalar.Evaporation.ClockTest) (B : Output j →L[ℂ] Output j) (target : ℝ)
    (U : MixerTuple Dim) : ℝ :=
  |(⟪(P.tests F).actual j U, B ((P.tests F).actual j U)⟫_ℂ).re - target|

theorem effectError_continuous (j : QG.Scalar.Evaporation.ClockTest) (B : Output j →L[ℂ] Output j) (target : ℝ) :
    Continuous (P.effectError F j B target) :=
  ((Complex.continuous_re.comp
    ((P.actual_continuous F j).inner (B.continuous.comp (P.actual_continuous F j)))).sub
      continuous_const).abs

/-- The effect slice identities and the contraction estimates are supplied
for the actual retained column, with its deterministic target error. -/
structure EffectAllowance (j : QG.Scalar.Evaporation.ClockTest) (B : Output j →L[ℂ] Output j)
    (target : ℝ) where
  omission : P.OmissionAllowance F j
  radius : ℝ
  bias : ℝ
  slice : ∀ (i : J) (z : MixerTuple Dim),
    QG.Scalar.Evaporation.ScalarProductVariance.EffectSlice i (P.retained F j) z
  dimension_ge : ∀ i : J, 2 ≤ BodyDim d i
  suffix_le : ∀ i z, ‖(slice i z).suffix‖ ≤ 1
  active_le : ∀ i z, ‖(slice i z).active‖ ≤ 1
  bypass_le : ∀ i z, ‖(slice i z).bypass‖ ≤ 1
  actual_le : ∀ z, ‖(P.tests F).actual j z‖ ≤ radius
  retained_le : ∀ z, ‖P.retained F j z‖ ≤ radius
  bias_le :
    ((∫ z, (⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re ∂mixerTupleHaar Dim) - target) ^ 2 ≤ bias

def EffectAllowance.cost {j : QG.Scalar.Evaporation.ClockTest} {B : Output j →L[ℂ] Output j} {target : ℝ}
    (A : P.EffectAllowance F j B target) : ℝ :=
  2 * ((∑ i : J, 12 * ‖B‖ ^ 2 / (BodyDim d i : ℝ)) + A.bias) +
    8 * (‖B‖ * A.radius) ^ 2 * A.omission.cost

/-- The terminal scalar moment on the routed frontier. The omitted effect cost uses the
same omitted column as the clock test. -/
theorem effectError_integral_le {j : QG.Scalar.Evaporation.ClockTest} {B : Output j →L[ℂ] Output j} {target : ℝ}
    (A : P.EffectAllowance F j B target) :
    (∫⁻ U, ENNReal.ofReal ((P.effectError F j B target U) ^ 2) ∂mixerTupleHaar Dim) ≤
      ENNReal.ofReal A.cost := by
  have hOmit :
      (∫ U, ‖(P.tests F).actual j U - P.retained F j U‖ ^ 2 ∂mixerTupleHaar Dim) ≤
        A.omission.cost := by
    simp_rw [P.actual_sub_retained F j]
    exact P.omitted_integral_le F j A.omission
  have h := QG.Scalar.Evaporation.ScalarProductVariance.actual_effect_menu_moment (dim := Dim)
    ((P.tests F).actual j) (P.retained F j) B A.slice A.dimension_ge
    A.suffix_le A.active_le A.bypass_le A.actual_le A.retained_le
    (P.actual_continuous F j) (P.retained_continuous F j) hOmit A.bias_le
  simpa only [effectError, sq_abs, EffectAllowance.cost] using h

/-- A common scalar-menu entry that agrees with the placed effect read
has the corresponding dyadic exceptional-mass allowance. -/
theorem effectError_bad_le {j : QG.Scalar.Evaporation.ClockTest} {B : Output j →L[ℂ] Output j} {target : ℝ}
    (A : P.EffectAllowance F j B target)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (C k : ℕ)
    (h : A.cost * r ^ (C + k + 2) ≤ δ ^ 2) :
    mixerTupleHaar Dim {U | δ < P.effectError F j B target U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) C k :=
  QG.Scalar.Evaporation.measure_scalar_bad_le _ (P.effectError_continuous F j B target).measurable hδ _
    ((P.effectError_integral_le F A).trans (QG.Scalar.Evaporation.ClockPathMean.ofReal_le_selectionAllowance hr C k h))

end FrontierClock

section Selection

variable {D : Allocation d} {F : Barrier} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  {c : Constants} {κ : Type*} [Fintype κ]
  (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid) (clock : QG.Scalar.Evaporation.GridPoint P G → FrontierClock D J frame fibre)

local notation "Dim" => BodyDim d (J := J)
local notation "clockTests" => (fun p => FrontierClock.tests (clock p) F)
local notation "Exponent" => (fun b => 7 + b * (14 + QG.Scalar.Evaporation.Grid.order G))

/-- Use the placed-effect estimate at the matching scalar-menu entries.
Every other entry keeps its separately supplied failure budget. -/
theorem scalar_menu_budget_of_effects
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple Dim → ℝ)
    (scalarInner : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (usesEffect : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → Prop)
    {r : ℝ} (hr : 0 < r) (b k : ℕ)
    (hpositive : ∀ j p, usesEffect j p → 0 < scalarInner j p)
    (heffect : ∀ j p, usesEffect j p →
      ∃ (q : QG.Scalar.Evaporation.ClockTest)
        (B : Lp (fibre q).E 2 (terminalMeasure frame) →L[ℂ] Lp (fibre q).E 2 (terminalMeasure frame))
        (target : ℝ) (A : (clock p).EffectAllowance F q B target),
        error j p = (clock p).effectError F q B target ∧
          A.cost * r ^ (Exponent b + k + 2) ≤ (scalarInner j p) ^ 2)
    (hother : ∀ j p, ¬ usesEffect j p →
      mixerTupleHaar Dim {U | scalarInner j p < error j p U} ≤
        QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) (Exponent b) k) :
    ∀ j p, mixerTupleHaar Dim {U | scalarInner j p < error j p U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) (Exponent b) k := by
  intro j p
  by_cases h : usesEffect j p
  · obtain ⟨q, B, target, A, he, hb⟩ := heffect j p h
    rw [he]
    exact (clock p).effectError_bad_le F A hr (hpositive j p h) (Exponent b) k hb
  · exact hother j p h

/-- Install the simultaneous scalar, routed-clock and supplemental tests
on one stationary walk. The scalar and supplemental allowances are those
of the existing finite menu. -/
theorem exists_commonStationaryWalk_with_frontier (x : Realized c) (H : Harmonics)
    (hs : 0 < spacing s) (B : StationaryContactData d)
    (hRadiates : ∀ m, main d m ∨ lowRange d m → ∃ i, ordinaryVacuumResidual D F m i < 1)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple Dim → ℝ)
    (scalarInner scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Continuous (error j p))
    (clockInner clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (hscalarSlack : ∀ j p, scalarInner j p < scalarOuter j p)
    (hclockSlack : ∀ j p, clockInner j p < clockOuter j p)
    (r : ℝ) (hr : 2 ≤ r) (b k : ℕ)
    (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ ENNReal.ofReal r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar Dim {U | scalarInner j p < error j p U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) (Exponent b) k)
    (hclockPos : ∀ j p, 0 < clockInner j p)
    (allowance : ∀ j p, (clock p).OmissionAllowance F j)
    (hbudget : ∀ j p,
      (2 * (clock p).retainedCost F j + 2 * (allowance j p).cost) * r ^ (Exponent b + k + 2) ≤
        (clockInner j p) ^ 2)
    (extra : κ → MixerTuple Dim → ℝ) (extraInner extraOuter : κ → ℝ)
    (hextraCont : ∀ a, Continuous (extra a))
    (hextraSlack : ∀ a, extraInner a < extraOuter a)
    (hcard : (Fintype.card κ : ℝ≥0∞) ≤ ENNReal.ofReal r ^ (Exponent b))
    (hextra : ∀ a, mixerTupleHaar Dim {U | extraInner a < extra a U} ≤
      QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal r) (Exponent b) k) :
    ∃ (A : StationaryContactData d) (Y : Walk x H (stationaryGates A D F)),
      let U (j : J) : LevelMixer (Dim j) := ⟨A.mix j.val, A.unitary j.val⟩
      U ∈ strictVisitMenu P G error scalarOuter clockTests clockOuter ∧
      (∀ a, extra a U < extraOuter a) ∧
      (∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates A D F) m ^ n‖)
        atTop (𝓝 0)) ∧
      (stationaryGates A D F).slots = D ∧ Y.K = visitHilbert d x.H := by
  have hr' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr
  have hpos : 0 < r := (by norm_num : (0 : ℝ) < 2).trans_le hr
  exact exists_commonStationaryWalk x H hs B D hRadiates J P G error scalarInner scalarOuter
    herror clockTests clockInner clockOuter (fun j p => (clock p).tests_loss_continuous F j)
    hscalarSlack hclockSlack _ hr' ENNReal.ofReal_ne_top b k hmesh hscalar hclockPos
    (fun j p => (clock p).tests_selection_budget F j (allowance j p) hpos (Exponent b) k (hbudget j p))
    extra extraInner extraOuter hextraCont hextraSlack hcard hextra

/-- A comparison against the installed field is a separate input at the
selected tuple. Its residual adds to the strict clock tolerance on the
same output fibre. -/
theorem installed_column_lt_of_mem
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple Dim → ℝ)
    (scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (houter : ∀ j p, 0 ≤ clockOuter j p)
    (U : MixerTuple Dim) (hU : U ∈ strictVisitMenu P G error scalarOuter clockTests clockOuter)
    (actual ideal : ∀ j, QG.Scalar.Evaporation.GridPoint P G → Lp (fibre j).E 2 (terminalMeasure frame))
    (residual : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (hcompare : ∀ j p, ‖actual j p - ideal j p‖ ≤
      ‖((clock p).tests F).actual j U - ((clock p).tests F).ideal j U‖ + residual j p) :
    ∀ j p, ‖actual j p - ideal j p‖ < clockOuter j p + residual j p := by
  intro j p
  have hn : ‖((clock p).tests F).actual j U - ((clock p).tests F).ideal j U‖ < clockOuter j p :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (houter j p) (by decide : (2 : ℕ) ≠ 0)).mp (hU.2 j p)
  exact (hcompare j p).trans_lt (by gcongr)

end Selection

end QG.Scalar.Microscopic.PhysicalStrictInstalledMenu
