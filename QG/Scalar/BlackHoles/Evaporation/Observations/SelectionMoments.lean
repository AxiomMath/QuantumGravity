import QG.Scalar.BlackHoles.Evaporation.Observations.Menu
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy

/-! The preselection tail budgets on the common product Haar law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal ComplexOrder

namespace QG.Scalar.Evaporation

open QG.Scalar.Microscopic

private theorem measure_le_of_mul_budget {p t b : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (h : t * p ≤ t * b) : p ≤ b :=
  (ENNReal.mul_le_mul_iff_right ht ht').mp (by simpa only [mul_comm t] using h)

/-- The positive second-moment threshold gives the scalar part of the
menu's exceptional-mass budget. The scalar error may have a sign. -/
theorem measure_scalar_bad_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {f : Ω → ℝ} (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ) (budget : ℝ≥0∞)
    (h : (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂ν) ≤ ENNReal.ofReal (δ ^ 2) * budget) :
    ν {ω | δ < f ω} ≤ budget := by
  apply measure_le_of_mul_budget (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ)).ne'
    ENNReal.ofReal_ne_top
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)
    ((mul_meas_ge_le_lintegral (μ := ν) (hf.pow_const 2).ennreal_ofReal _).trans h)
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le (le_of_lt hω) 2)

/-- A single draw satisfies the scalar moment tests and all seven
clock comparisons on the entire preselection grid. The hypotheses are
expectation budgets on the same measure. -/
theorem testMenu_good_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : QG.ScalarModel.RecordTape.Tape) (G : Grid)
    (error : TestKind → GridPoint P G → Ω → ℝ)
    (tolerance : TestKind → GridPoint P G → ℝ)
    (herror : ∀ j p, Measurable (error j p))
    {μ : Measure QG.ScalarModel.Mat3} {fibre : ClockTest → QG.ScalarModel.Hilbert}
    (clock : GridPoint P G → ClockTests Ω μ fibre)
    (clockTolerance : ClockTest → GridPoint P G → ℝ)
    (r : ℝ≥0∞) (hr : 1 < r) (hr' : r ≠ ∞) (C k : ℕ)
    (hcard : (Fintype.card (GridQuery P G) : ℝ≥0∞) ≤ r ^ C)
    (hδ : ∀ j p, 0 < tolerance j p) (hclockδ : ∀ j p, 0 < clockTolerance j p)
    (hscalar : ∀ j p, (∫⁻ ω, ENNReal.ofReal (error j p ω ^ 2) ∂ν) ≤
      ENNReal.ofReal (tolerance j p ^ 2) * selectionAllowance r C k)
    (hclock : ∀ j p, (∫⁻ ω, ENNReal.ofReal ((clock p).loss j ω) ∂ν) ≤
      ENNReal.ofReal (clockTolerance j p ^ 2) * selectionAllowance r C k) :
    let M := testMenu P G error tolerance herror clock clockTolerance
    1 - (r ^ (k + 2))⁻¹ ≤ ν M.good ∧ M.good.Nonempty := by
  apply FiniteMenu.dyad_good _ ν r hr hr' C k hcard
  rintro ⟨j | j, p⟩
  · exact measure_scalar_bad_le ν (herror j p) (hδ j p) _ (hscalar j p)
  · exact measure_le_of_mul_budget
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hclockδ j p))).ne' ENNReal.ofReal_ne_top
      (((clock p).mul_measure_bad_le ν j (clockTolerance j p)).trans (hclock j p))

section StrictHaar

variable {Level : Type*} [Preorder Level]
  {Edge : Level → Level → Type*} {s : Level} {dimension : Level → ℕ}
  (T : StrictHaarTree Level Edge s)
  (A : ∀ x y, Edge x y → Matrix (Fin (dimension y)) (Fin (dimension x)) ℂ)
  (ρ : Matrix (Fin (dimension s)) (Fin (dimension s)) ℂ)

/-- A bounded test of the strict-prefix law changes by at most its uniform bound times the
full absolute discrepancy. This allows signed test weights and arbitrary measurable
readouts of the finite path list. -/
theorem strictPrefix_test_le (keep : Level → Prop) (hfit : T.Substochastic A)
    (N : ℕ) (w : T.Node N → ℝ) {K : ℝ}
    (hw : ∀ a, keep (T.level N a) → |w a| ≤ K) (z : MixerTuple dimension) :
    |∑ a ∈ Finset.univ.filter (fun a => keep (T.level N a)),
      w a * (T.mass A ρ N a z - T.numerical A hfit N a)| ≤
      K * T.discrepancy A ρ keep hfit N z := by
  unfold StrictHaarTree.discrepancy
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw a (Finset.mem_filter.mp ha).2) (abs_nonneg _)

private theorem strictPrefix_discrepancy_continuous (keep : Level → Prop)
    (hfit : T.Substochastic A) (N : ℕ) : Continuous (T.discrepancy A ρ keep hfit N) :=
  continuous_finsetSum _ fun a _ => ((T.continuous_mass A ρ N a).sub continuous_const).abs

variable [Fintype Level]

/-- Insert the product-Haar strict-path estimate into the scalar menu.
The deterministic allowance between the ideal discrete read and the
desired measurement is subtracted before using the moment bound. -/
theorem strictPrefix_measure_bad_le (keep : Level → Prop)
    (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ i < N, ∀ a, keep (T.level i a) → 2 ≤ dimension (T.level i a))
    (hdim : ∀ i < N, ∀ a, keep (T.level i a) → floor ≤ (dimension (T.level i a) : ℝ))
    (hwords : ∀ i < N, ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B)
    (f : MixerTuple dimension → ℝ) {bias K δ : ℝ}
    (hδ : bias < δ)
    (hf : ∀ z, f z ≤ bias + K * T.discrepancy A ρ keep hfit N z)
    (budget : ℝ≥0∞)
    (hb : ENNReal.ofReal (K ^ 2 * ((N : ℝ) ^ 2 * (2 * B / floor))) ≤
      ENNReal.ofReal ((δ - bias) ^ 2) * budget) :
    mixerTupleHaar dimension {z | δ < f z} ≤ budget := by
  let D := T.discrepancy A ρ keep hfit N
  have hcont : Continuous (fun z => K * D z) :=
    continuous_const.mul (strictPrefix_discrepancy_continuous T A ρ keep hfit N)
  refine (measure_mono ?_).trans
    (measure_scalar_bad_le (mixerTupleHaar dimension) hcont.measurable (sub_pos.mpr hδ) budget ?_)
  · intro z hz
    change δ - bias < K * D z
    exact sub_lt_iff_lt_add.mpr ((show δ < f z from hz).trans_le ((hf z).trans_eq (add_comm _ _)))
  · have hInt : Integrable (fun z => (K * D z) ^ 2) (mixerTupleHaar dimension) :=
      (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))).trans hb
    exact T.discrepancy_secondMoment_le A ρ keep hkeep hfit hρ htrace N B hfloor hd hdim hwords

end StrictHaar

end QG.Scalar.Evaporation
