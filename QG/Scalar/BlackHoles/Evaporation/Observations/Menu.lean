import QG.ScalarModel.BlackHoles.RecordTape
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTests
import QG.Scalar.BlackHoles.Records.Histories.Events

/-! Simultaneous tests on a dyad of the autonomous experiment, fixed before mixer selection. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel
open scoped BigOperators ENNReal

namespace QG.Scalar.Evaporation

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Each index is a test on the same space of draws. -/
structure FiniteMenu (Ω ι : Type*) [MeasurableSpace Ω] where
  bad : ι → Set Ω
  measurable_bad : ∀ i, MeasurableSet (bad i)

variable [Fintype ι]

def FiniteMenu.good (M : FiniteMenu Ω ι) : Set Ω := (⋃ i, M.bad i)ᶜ

omit [Fintype ι] in
theorem FiniteMenu.mem_good (M : FiniteMenu Ω ι) (ω : Ω) :
    ω ∈ M.good ↔ ∀ i, ω ∉ M.bad i := by
  simp [FiniteMenu.good]

theorem FiniteMenu.measurable_good (M : FiniteMenu Ω ι) : MeasurableSet M.good :=
  (MeasurableSet.iUnion M.measurable_bad).compl

theorem FiniteMenu.measure_bad_le (M : FiniteMenu Ω ι) (μ : Measure Ω) :
    μ (⋃ i, M.bad i) ≤ ∑ i, μ (M.bad i) := by
  simpa only [tsum_fintype] using measure_iUnion_le (μ := μ) M.bad

theorem FiniteMenu.measure_good_ge (M : FiniteMenu Ω ι) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bound : ι → ℝ≥0∞) (hbound : ∀ i, μ (M.bad i) ≤ bound i) :
    1 - ∑ i, bound i ≤ μ M.good := by
  rw [FiniteMenu.good, measure_compl (MeasurableSet.iUnion M.measurable_bad) (measure_ne_top μ _),
    measure_univ]
  exact tsub_le_tsub_left ((M.measure_bad_le μ).trans (Finset.sum_le_sum fun i _ => hbound i)) _

theorem FiniteMenu.exists_good (M : FiniteMenu Ω ι) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : (∑ i, μ (M.bad i)) < 1) : ∃ ω, ∀ i, ω ∉ M.bad i := by
  have hPos := (tsub_pos_of_lt h).trans_le (M.measure_good_ge μ _ fun _ => le_rfl)
  have hGood : M.good.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hPos
    exact (lt_irrefl _ hPos)
  obtain ⟨ω, hω⟩ := hGood
  exact ⟨ω, (M.mem_good ω).mp hω⟩

/-- The finite-draw estimates can be combined using the same event interface when the
actual draw is uniform on a finite space. -/
theorem FiniteMenu.finiteDraw_good {Ξ κ : Type} [MeasurableSpace Ξ] [Fintype Ξ]
    [Nonempty Ξ] [Fintype κ] (M : FiniteMenu Ξ κ)
    (bound : κ → ℝ)
    (hbound : ∀ i, BH.Driven.probabilityOf (fun ω : Ξ => ω ∈ M.bad i) ≤ bound i) :
    1 - ∑ i, bound i ≤ BH.Driven.probabilityOf (fun ω : Ξ => ω ∈ M.good) := by
  have h := Records.probabilityOf_forall_fintype_lower
    (fun (i : κ) (ω : Ξ) => ω ∉ M.bad i) bound
    (fun i => by simpa only [not_not] using hbound i) le_rfl
  simpa only [M.mem_good] using h

/-- An error strictly exceeding its allowance counts as failure. -/
def FiniteMenu.ofErrors (error : ι → Ω → ℝ) (tolerance : ι → ℝ)
    (herror : ∀ i, Measurable (error i)) : FiniteMenu Ω ι where
  bad i := {ω | tolerance i < error i ω}
  measurable_bad i := measurableSet_lt measurable_const (herror i)

/-- A menu can be extended by the clock or by tests on a neighbouring dyad
without requiring independence between the events. -/
def FiniteMenu.sum {κ : Type*} (M : FiniteMenu Ω ι) (N : FiniteMenu Ω κ) :
    FiniteMenu Ω (ι ⊕ κ) where
  bad := Sum.elim M.bad N.bad
  measurable_bad i := Sum.rec M.measurable_bad N.measurable_bad i

/-- Finite enumeration of the time ordered tape cuts, including the empty cut
and the full cut. A time at which several cells finish includes them together. -/
def tapePrefix (P : QG.ScalarModel.RecordTape.Tape) (j : Fin (P.n + 1)) : P.Part :=
  Finset.univ.filter (fun i => i.val < j.val)

theorem prefix_atDate (P : QG.ScalarModel.RecordTape.Tape) (u : ℝ) :
    ∃ j : Fin (P.n + 1), tapePrefix P j = P.through u := by
  classical
  by_cases h : (P.through u).Nonempty
  · let i := (P.through u).max' h
    have hi : i ∈ P.through u := Finset.max'_mem _ _
    have ht : P.time i ≤ u := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
    ext x
    simp only [tapePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    exact ⟨fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (P.ordered hx).trans ht⟩, fun hx => Finset.le_max' _ _ hx⟩
  · refine ⟨0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [tapePrefix]

/-- The test list of Volume V on common mixing and resolution, including all partner and
clock comparisons needed before the draw. -/
inductive TestKind
  | scalar | frequency | lineRestriction | moment | powerFirst | powerSecond
  | returningMomentumSquare | aperture | interpolant | diagonalPurity | groupPurity
  | oldSubset | crossed | initialPartialTrace | firstZero | terminalEntry | aggregate
  | translated | annulus | angularPartner
  deriving DecidableEq

instance : Fintype TestKind := Fintype.ofList
  [.scalar, .frequency, .lineRestriction, .moment, .powerFirst, .powerSecond,
   .returningMomentumSquare, .aperture, .interpolant, .diagonalPurity, .groupPurity,
   .oldSubset, .crossed, .initialPartialTrace, .firstZero, .terminalEntry, .aggregate,
   .translated, .annulus, .angularPartner]
  (by intro k; cases k <;> simp)

/-- Inclusive index ceilings on the published meshes of one fixed stage.
The input coordinates include pairs of basis polarizations. The moment axes
permit each fixed order up to `order`, using unused slots for lower orders. -/
structure Grid where
  launch : ℕ
  radius : ℕ
  setting : ℕ
  time : ℕ
  position : ℕ
  idleNet : ℕ
  polarization : ℕ
  letter : ℕ
  shift : ℕ
  angular : ℕ
  group : ℕ
  observable : ℕ
  modes : ℕ
  order : ℕ

/-- Both pulses and both signs are separate indices. The same draw is tested
on every tape cut, every mesh point and every prescribed pair of inputs. -/
abbrev GridPoint (P : QG.ScalarModel.RecordTape.Tape) (G : Grid) :=
  Bool × Bool × Fin (G.launch + 1) × Fin (G.radius + 1) × Fin (G.setting + 1) ×
    Fin (G.time + 1) × Fin (G.position + 1) × Fin (G.idleNet + 1) ×
    Fin (G.polarization + 1) × Fin (G.polarization + 1) × Fin (P.n + 1) ×
    Fin (G.letter + 1) × Fin (G.shift + 1) × Fin (G.angular + 1) × Fin (G.group + 1) ×
    Fin (G.observable + 1) × (Fin G.order → Option (Fin G.modes))

abbrev GridQuery (P : QG.ScalarModel.RecordTape.Tape) (G : Grid) :=
  (TestKind ⊕ ClockTest) × GridPoint P G

theorem card_gridQuery (P : QG.ScalarModel.RecordTape.Tape) (G : Grid) :
    Fintype.card (GridQuery P G) =
      (Fintype.card TestKind + Fintype.card ClockTest) * 2 * 2 * (G.launch + 1) * (G.radius + 1) * (G.setting + 1) *
      (G.time + 1) * (G.position + 1) * (G.idleNet + 1) * (G.polarization + 1) ^ 2 *
      (P.n + 1) * (G.letter + 1) * (G.shift + 1) * (G.angular + 1) * (G.group + 1) *
      (G.observable + 1) * (G.modes + 1) ^ G.order := by
  classical
  simp only [GridQuery, GridPoint, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_option, pow_two]
  ac_rfl

theorem testKind_card : Fintype.card TestKind = 20 := by decide

/-- The sizes of the individual mesh coordinates, including the tape cuts
and the padded mode alphabet used for moment tests. -/
def Grid.widths (G : Grid) (P : RecordTape.Tape) : List ℕ :=
  [G.launch + 1, G.radius + 1, G.setting + 1, G.time + 1, G.position + 1,
   G.idleNet + 1, G.polarization + 1, P.n + 1, G.letter + 1, G.shift + 1,
   G.angular + 1, G.group + 1, G.observable + 1, G.modes + 1]

theorem card_gridQuery_le (P : RecordTape.Tape) (G : Grid) (r : ℝ≥0∞)
    (hr : 2 ≤ r) (b : ℕ) (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ r ^ b) :
    (Fintype.card (GridQuery P G) : ℝ≥0∞) ≤ r ^ (7 + b * (14 + G.order)) := by
  rw [card_gridQuery, testKind_card, clockTest_card]
  push_cast
  have hbase : (108 : ℝ≥0∞) ≤ r ^ 7 := calc
    _ ≤ (2 : ℝ≥0∞) ^ 7 := by norm_num
    _ ≤ _ := by gcongr
  simp only [Grid.widths, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp] at hmesh
  obtain ⟨hl, hradius, hs, ht, hx, hi, hp, hc, he, hh, ha, hg, ho, hm⟩ := hmesh
  calc
    _ ≤ r ^ 7 * (r ^ b) ^ 14 * (r ^ b) ^ G.order := by
      calc
        _ ≤ r ^ 7 * (r ^ b) * (r ^ b) * (r ^ b) * (r ^ b) * (r ^ b) * (r ^ b) *
            (r ^ b) ^ 2 * (r ^ b) * (r ^ b) * (r ^ b) * (r ^ b) * (r ^ b) *
            (r ^ b) * (r ^ b) ^ G.order := by
          have hm' := hm _ rfl
          push_cast at hl hradius hs ht hx hi hp hc he hh ha hg ho hm'
          gcongr
        _ = _ := by
          simp only [pow_succ]
          ac_rfl
    _ = _ := by rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_add]

/-- The common Stage k allocation assigns a per-test exceptional mass of
`r^(-(C+k+2))` to a union with at most `r^C` queries. -/
def selectionAllowance (r : ℝ≥0∞) (C k : ℕ) : ℝ≥0∞ := (r ^ (C + k + 2))⁻¹

theorem sum_selectionAllowance (r : ℝ≥0∞) (hr : 1 < r) (hr' : r ≠ ∞) (C k : ℕ)
    (hcard : (Fintype.card ι : ℝ≥0∞) ≤ r ^ C) :
    (∑ _ : ι, selectionAllowance r C k) ≤ (r ^ (k + 2))⁻¹ := by
  have hne : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hnePow : r ^ C ≠ 0 := pow_ne_zero _ hne
  have hfinPow : r ^ C ≠ ∞ := ENNReal.pow_ne_top hr'
  calc
    (∑ _ : ι, selectionAllowance r C k) ≤ r ^ C * selectionAllowance r C k := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
    _ = (r ^ (k + 2))⁻¹ := by
      rw [selectionAllowance, add_assoc, pow_add,
        ENNReal.mul_inv (Or.inl hnePow) (Or.inl hfinPow), ← mul_assoc,
        ENNReal.mul_inv_cancel hnePow hfinPow, one_mul]

theorem FiniteMenu.dyad_good (M : FiniteMenu Ω ι) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℝ≥0∞) (hr : 1 < r) (hr' : r ≠ ∞) (C k : ℕ)
    (hcard : (Fintype.card ι : ℝ≥0∞) ≤ r ^ C)
    (hbound : ∀ i, μ (M.bad i) ≤ selectionAllowance r C k) :
    1 - (r ^ (k + 2))⁻¹ ≤ μ M.good ∧ M.good.Nonempty := by
  have hs := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbound i).trans
    (sum_selectionAllowance r hr hr' C k hcard)
  have hpow : 1 < r ^ (k + 2) := one_lt_pow₀ hr (by omega)
  have hinv : (r ^ (k + 2))⁻¹ < 1 := ENNReal.inv_lt_one.mpr hpow
  obtain ⟨ω, hω⟩ := M.exists_good μ (hs.trans_lt hinv)
  exact ⟨(tsub_le_tsub_left (sum_selectionAllowance r hr hr' C k hcard) _).trans
    (M.measure_good_ge μ _ hbound), ⟨ω, (M.mem_good ω).mpr hω⟩⟩

/-- The menu supplied to mixer selection from the unnormalized scalar and
clock comparison columns. The clock comparisons use their squared allowances. -/
def testMenu (P : RecordTape.Tape) (G : Grid)
    (error : TestKind → GridPoint P G → Ω → ℝ)
    (tolerance : TestKind → GridPoint P G → ℝ)
    (herror : ∀ j p, Measurable (error j p))
    {μ : Measure Mat3} {fibre : ClockTest → Hilbert}
    (clock : GridPoint P G → ClockTests Ω μ fibre)
    (clockTolerance : ClockTest → GridPoint P G → ℝ) :
    FiniteMenu Ω (GridQuery P G) where
  bad i := match i.1 with
    | .inl j => {ω | tolerance j i.2 < error j i.2 ω}
    | .inr j => (clock i.2).bad j (clockTolerance j i.2)
  measurable_bad i := by
    rcases i with ⟨j | j, p⟩
    · exact measurableSet_lt measurable_const (herror j p)
    · exact (clock p).measurable_bad j (clockTolerance j p)

end QG.Scalar.Evaporation
