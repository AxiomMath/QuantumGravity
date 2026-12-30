import QG.Scalar.BlackHoles.Records.Histories.ThermalPredictable

/-! Early and late finite tests on one two-sided thermal window. -/

noncomputable section
open scoped Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

theorem thermalRetainedHistoryColumn_trace_variance
    (hR : 0 < R) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds) (hfloor : 0 < floor)
    (τ : Path t) (radius a b : ℝ) {A : Type*} [Fintype A]
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    let S := thermalRetainedHistoryPaths t m floor τ radius a b
    let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
    realAverage (fun z => matrixTraceNorm (T z - uniformMatrixAverage T) ^ 2) ≤
      Real.exp (b - Real.log (D d R floor : ℝ)) *
        ((Fintype.card A : ℝ) * (s₀ + 1 : ℝ) ^ 2 * 4 * matrixTraceNorm (V * Vᴴ) ^ 2 * m) := by
  let S := thermalRetainedHistoryPaths t m floor τ radius a b
  have hdim : 0 < (D d R floor : ℝ) := by exact_mod_cast dim_pos d R floor
  refine (selectedHistoryColumn_trace_variance t hR S hm τ
    (fun _ hπ => thermalRetained_suffix t hπ) hfloor (fun _ hπ => (Finset.mem_filter.mp hπ).2.1) V).trans ?_
  have hcard := (thermalRetainedHistoryPaths_bounds t hR hm (floor := floor) τ radius a b).1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))
    (by positivity)).trans_eq ?_
  rw [Real.exp_sub, Real.exp_log hdim]
  ring

/-- Only the actual ending levels of the retained window need to be tested.
Each such level has its own log-dimension bound from the two-sided mass window. -/
def thermalRetainedEndLevels (m floor : ℕ) (τ : Path t) (radius a b : ℝ) : Finset ℕ :=
  (thermalRetainedHistoryPaths t m floor τ radius a b).image (fun π => prior t π m)

theorem thermalRetainedEndLevels_logDimension
    (hR : 0 < R) {m floor e : ℕ} {τ : Path t} {radius a b : ℝ}
    (he : e ∈ thermalRetainedEndLevels t m floor τ radius a b) :
    let mass := R * t.flow (thermalPrefixDate t m)
    |Real.log (D d R e : ℝ) - d.rate * mass ^ 2| ≤
      Real.log 2 + d.rate * (radius / R * (2 * |mass| + radius / R)) := by
  obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp he
  exact thermalWindowTest_logDimension t hR (Finset.mem_filter.mp hπ).2

private theorem varianceInflation_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ Real.exp (x * m) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp x) m

/-- The late mean-square budget uses a two-sided bound on the log dimension
of the actual ending levels. The leading term keeps the entry purity. -/
theorem thermalRetainedInputEntry_late_secondMoment
    (hR : 0 < R) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds) (hfloor : 0 < floor)
    (τ : Path t) (radius a b : ℝ) {lo hi : ℝ}
    (hlog : ∀ e ∈ thermalRetainedEndLevels t m floor τ radius a b,
      Real.log (D d R e : ℝ) ∈ Set.Icc lo hi)
    {A i : Type*} [Fintype A] [DecidableEq i]
    (V : i → Matrix (Fin (D d R s₀)) A ℂ)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hV : ∀ p q, ((V q)ᴴ * V p).trace = if p = q then 1 else 0) (p q : i) :
    let S := thermalRetainedHistoryPaths t m floor τ radius a b
    let E := thermalRetainedEndLevels t m floor τ radius a b
    let X := historyInputEntry V ρ p q
    realAverage (fun z => (∑ e ∈ E,
      matrixTraceNorm (selectedHistoryMatrix t z S m e (fun _ => X))) ^ 2) ≤
      (s₀ + 1 : ℝ) ^ 2 * (Real.exp (hi - a) * ‖X‖ ^ 2 +
        32 * (s₀ + 2) * (s₀ + 1) ^ 3 * (m : ℝ) ^ 3 * Real.exp (-lo)) *
          Real.exp (2 * (s₀ + 1 : ℝ) * m * Real.exp (-lo)) := by
  let S := thermalRetainedHistoryPaths t m floor τ radius a b
  let E := thermalRetainedEndLevels t m floor τ radius a b
  let X := historyInputEntry V ρ p q
  let J := Real.exp (2 * (s₀ + 1 : ℝ) * m * Real.exp (-lo))
  let K := 32 * (s₀ + 2 : ℝ) * (s₀ + 1) ^ 3 * (m : ℝ) ^ 3
  let P := Real.exp (hi - a) * ‖X‖ ^ 2 + K * Real.exp (-lo)
  have hE (e : ℕ) (he : e ∈ E) : 0 < e ∧ e ≤ s₀ := by
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hfloor.trans_le (Finset.mem_filter.mp hπ).2.1, Nat.sub_le _ _⟩
  have hcount : E.card ≤ s₀ + 1 := by
    refine (Finset.card_le_card (t := Finset.range (s₀ + 1)) fun e he => ?_).trans_eq (Finset.card_range _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hE e he).2)
  have hpoint (e : ℕ) (he : e ∈ E) :
      let dim := (D d R e : ℝ)
      dim * (Real.exp (-a) * (1 + 2 * (s₀+1) / dim) ^ m) * ‖X‖ ^ 2 +
        (K / dim) * (1 + 2 / dim) ^ m ≤ P * J := by
    let D₁ := (D d R e : ℝ)
    have hpos : 0 < D₁ := by
      dsimp only [D₁]
      exact_mod_cast dim_pos d R e
    have hlo : Real.exp lo ≤ D₁ := by rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hlog e he).1
    have hhi : D₁ ≤ Real.exp hi := by rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hlog e he).2
    have hinv : D₁⁻¹ ≤ Real.exp (-lo) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hlo
    have hcost (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 2 * (s₀ + 1 : ℝ)) : (1 + c / D₁) ^ m ≤ J := by
      refine (varianceInflation_le (div_nonneg hc hpos.le) m).trans (Real.exp_le_exp.mpr ?_)
      rw [div_eq_mul_inv]
      have hprice := mul_le_mul hc' hinv (inv_nonneg.mpr hpos.le) (by positivity : 0 ≤ 2 * (s₀ + 1 : ℝ))
      simpa only [J, mul_right_comm] using mul_le_mul_of_nonneg_right hprice (Nat.cast_nonneg m)
    have hlead : D₁ * Real.exp (-a) * ‖X‖ ^ 2 ≤ Real.exp (hi - a) * ‖X‖ ^ 2 := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le) (sq_nonneg _)
    have htail : K / D₁ ≤ K * Real.exp (-lo) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by dsimp only [K]; positivity)
    change D₁ * (Real.exp (-a) * (1 + 2 * (s₀+1) / D₁) ^ m) * ‖X‖ ^ 2 +
      (K / D₁) * (1 + 2 / D₁) ^ m ≤ P * J
    rw [show D₁ * (Real.exp (-a) * (1 + 2 * (s₀+1) / D₁) ^ m) * ‖X‖ ^ 2 =
      (D₁ * Real.exp (-a) * ‖X‖ ^ 2) * (1 + 2 * (s₀+1) / D₁) ^ m by ring]
    dsimp only [P]
    rw [add_mul]
    have htwo : (2 : ℝ) ≤ 2 * (s₀ + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) s₀]
    exact add_le_add (mul_le_mul hlead (hcost _ (by positivity) le_rfl) (by positivity) (by positivity))
      (mul_le_mul htail (hcost 2 (by norm_num) htwo) (by positivity) (by dsimp only [K]; positivity))
  refine (historyInputEntry_late_secondMoment t hR hm E hE S τ (fun _ hπ => thermalRetained_suffix t hπ)
    V ρ hρ htrace hV p q (fun _ => Real.exp (-a)) (fun _ _ => (Real.exp_pos _).le)
    (fun π hπ _ _ _ => (thermalRetainedHistoryPaths_bounds t hR hm τ radius a b).2 π hπ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => hpoint e he) (Nat.cast_nonneg _)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [show (E.card : ℝ) * ((E.card : ℝ) * (P * J)) = (E.card : ℝ) ^ 2 * (P * J) by ring]
  have hcast : (E.card : ℝ) ≤ (s₀ : ℝ) + 1 := by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2)
    (by dsimp only [P, K, J]; positivity)).trans_eq (by dsimp only [P, J, K]; ring)

end QG.Scalar.Records
