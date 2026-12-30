import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUniformDebit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySparseSurvival

/-! A cubic upper date on the actual stationary mesh and quantitative
Haar survival through that date. The sharp date at the limiting
flow's first hit also uses the main-list drift comparison. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology Matrix

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "g" => installed A (F := F) (identityData (initial := initial) G) E

/-- From any original retained entrance, the first-hit potential
uses one uniform debit tail on all ordinary reached levels. -/
theorem survivalEffect_trace_mean_le_of_debit (N : ℕ)
    {loss ε : ℝ} (hε : 0 ≤ ε) (hbudget : IdleLaw.mass s root.val ^ 2 < N * loss)
    (htail : ∀ m, main d m ∨ lowRange d m →
      (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < loss
        then ENNReal.ofReal (transition (g) m α) else 0) ≤ ENNReal.ofReal ε) :
    (∫ z, (survivalEffect A root (F := F) G E N z).trace.re / (dimension d root.val : ℝ)
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ N * ε := by
  rw [← stationaryDebitSurvivalWeight_root N loss ε root.val hbudget]
  refine survivalEffect_trace_mean_le A root (F := F) G E N
    (fun i m => stationaryDebitSurvivalWeight s N loss ε i m.val) ?_ ?_ ?_
  · rw [stationaryDebitSurvivalWeight_root N loss ε root.val hbudget]
    positivity
  · intro b
    rw [stationaryDebitSurvivalWeight_terminal]
  · intro i hi a
    exact stationarySurvivalWeight_row_of_debit A root (F := F) G E N hε i hi a
      (htail _ ((upperTree A root).level i a).property.2.1)

private theorem root_mass_le (hM : 0 ≤ s.2.1) : mass s root.val ≤ 2 * s.2.1 := by
  rcases root.property.2.1 with h | h
  · exact h.2
  · exact h.2.le.trans (mul_le_mul_of_nonneg_right
      (d.allowed.2.2.2.1.2.le.trans (by norm_num)) hM)

/-- The mass debit count prices in actual translation age at a
fixed cubic upper date for each live entrance. -/
theorem stationaryDebitVisit_age_le_cubic (hM : 1 < s.2.1) {c : ℝ} (hc : 0 < c) :
    (stationaryDebitVisitBudget s root.val c : ℝ) * period d ≤
      ((1 + d.ε) * (4 / c + 2)) * s.2.1 ^ 3 := by
  let M := s.2.1
  let L := length₂ s
  let m := mass s root.val
  have hMpos : 0 < M := zero_lt_one.trans hM
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hL : 0 < L := sq_pos_of_pos hlog
  have hLbig : L ≤ M ^ 2 :=
    pow_le_pow_left₀ hlog.le ((Real.log_le_sub_one_of_pos hMpos).trans (sub_le_self _ zero_le_one)) 2
  have hspacing : 0 < spacing s := div_pos (by positivity) (mul_pos hMpos hL)
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hspacing.le
  have hmmax : m ≤ 2 * M := root_mass_le root hMpos.le
  have hmsq : m ^ 2 ≤ 4 * M ^ 2 := by
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hm hmmax 2
  have hε : 0 ≤ 1 + d.ε := by linarith only [d.allowed.2.2.2.2.2.1.1]
  have hperiod : 0 ≤ period d := mul_nonneg (mul_nonneg hε hMpos.le) hL.le
  have hcount := (stationaryDebitVisitBudget_bounds root.val (mul_pos hc hL)).2
  calc
    _ ≤ (m ^ 2 / (c * L) + 2) * period d := mul_le_mul_of_nonneg_right hcount hperiod
    _ = ((1 + d.ε) * M) * (m ^ 2 / c + 2 * L) := by
      change (m ^ 2 / (c * L) + 2) * ((1 + d.ε) * M * L) = _
      field_simp
    _ ≤ ((1 + d.ε) * M) * ((4 * M ^ 2) / c + 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hmsq hc.le)
        (mul_le_mul_of_nonneg_left hLbig (by norm_num))) (mul_nonneg hε hMpos.le)
    _ = _ := by ring

/-- Every sufficiently large original mesh satisfying the design
bounds has an explicit cubic upper date and the corresponding
exponential-in-length Haar mean on the actual survivor Gram. -/
theorem exists_stationaryFirstHitMean_cubic
    (ρ a x₀ H K w : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ c : ℝ, 0 < c ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        w ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
        ∀ {F : Barrier} {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
          (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
        let N := stationaryDebitVisitBudget s root.val c
        0 < N ∧ (N : ℝ) * period d ≤ ((1 + d.ε) * (4 / c + 2)) * s.2.1 ^ 3 ∧
          (∫ z, (survivalEffect A root (F := F) G E N z).trace.re / (dimension d root.val : ℝ)
            ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤
              N * Real.exp (-c * length₂ s) := by
  obtain ⟨C₀, hC₀⟩ := stationarySmallDebit_uniform_largeMass ρ a x₀ H K w hρ ha hx₀ hH hK hw
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨M₁, c, hc, htail⟩ := hC₀ Cmax hCmax
  refine ⟨max M₁ 2, c, hc, fun {s} hM d hrate hlo hx hhi hK' hw' hCd hCmax' {F} {initial} A root G E => ?_⟩
  have hM' : 1 < s.2.1 := (show (1 : ℝ) < 2 by norm_num).trans_le ((le_max_right _ _).trans hM)
  have hL : 0 < length₂ s := sq_pos_of_pos (Real.log_pos hM')
  refine ⟨Nat.zero_lt_succ _, stationaryDebitVisit_age_le_cubic root hM' hc, ?_⟩
  apply survivalEffect_trace_mean_le_of_debit A root (F := F) G E _ (Real.exp_nonneg _)
    (stationaryDebitVisitBudget_bounds root.val (mul_pos hc hL)).1
  intro m hm
  exact htail ((le_max_left _ _).trans hM) d hrate hlo hx hhi hK' hw' hCd hCmax'
    (installed A (F := F) (identityData (initial := initial) G) E) m hm

/-- The visit-count prefactor times the one-contact tail is rapid
on all live-scale meshes, uniformly in the retained entrance. -/
theorem eventually_stationaryDebitVisit_survival_rapid {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {s : IdleLaw.Setting}, r j / 3 ≤ s.2.1 →
      ∀ {d : Mesh s} {initial : ℕ} (root : UpperLevel (d := d) initial),
        (stationaryDebitVisitBudget s root.val c : ℝ) * Real.exp (-c * length₂ s) ≤ (r j ^ k)⁻¹ := by
  let C := 4 / c + 2
  let B := max (Real.exp (max 1 (((k : ℝ) + 3) / c))) (C * (3 : ℝ) ^ k)
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (3 * B)] with j hj s hs d initial root
  let M := s.2.1
  let L := length₂ s
  let N := stationaryDebitVisitBudget s root.val c
  have hB : B ≤ M := by linarith only [hj, hs]
  have hb : Real.exp (max 1 (((k : ℝ) + 3) / c)) ≤ M := (le_max_left _ _).trans hB
  have hM : 0 < M := (Real.exp_pos _).trans_le hb
  have hlog : max 1 (((k : ℝ) + 3) / c) ≤ Real.log M := by
    rw [← Real.log_exp (max 1 (((k : ℝ) + 3) / c))]
    exact Real.log_le_log (Real.exp_pos _) hb
  have hlog₁ : 1 ≤ Real.log M := (le_max_left _ _).trans hlog
  have hlogc : ((k : ℝ) + 3) ≤ c * Real.log M := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp ((le_max_right _ _).trans hlog)
  have hlogpos : 0 < Real.log M := zero_lt_one.trans_le hlog₁
  have hM₁ : 1 ≤ M := Real.log_nonneg_iff hM |>.mp hlogpos.le
  have hL₁ : 1 ≤ L := by
    simpa only [L, length₂, one_pow] using pow_le_pow_left₀ zero_le_one hlog₁ 2
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hcost : Real.exp (-c * L) ≤ 1 / M ^ (k + 3) := by
    rw [one_div, ← Real.exp_log hM, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    push_cast
    change -c * Real.log M ^ 2 ≤ -(((k : ℝ) + 3) * Real.log M)
    nlinarith only [mul_le_mul_of_nonneg_right hlogc hlogpos.le]
  have hN := (stationaryDebitVisitBudget_bounds root.val (mul_pos hc hL)).2
  have hm : 0 ≤ IdleLaw.mass s root.val :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (mul_nonneg hM.le hL.le))
  have hmSq : mass s root.val ^ 2 ≤ 4 * M ^ 2 := by
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ hm (root_mass_le root hM.le) 2
  have hNcost : (N : ℝ) ≤ C * M ^ 2 := calc
    _ ≤ mass s root.val ^ 2 / (c * L) + 2 := hN
    _ ≤ (4 * M ^ 2) / c + 2 * M ^ 2 := by
      refine add_le_add ?_ ?_
      · exact (div_le_div_of_nonneg_right hmSq (mul_pos hc hL).le).trans
          (div_le_div_of_nonneg_left (by positivity) hc (le_mul_of_one_le_right hc.le hL₁))
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show 1 ≤ M ^ 2 by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hM₁ 2)
          (show (0 : ℝ) ≤ 2 by norm_num)
    _ = _ := by dsimp [C]; ring
  have hr : 0 < r j := pow_pos (by norm_num) _
  have hrk : r j ^ k ≤ (3 * M) ^ k :=
    pow_le_pow_left₀ hr.le (by linarith only [hs]) _
  rw [← one_div, le_div_iff₀ (pow_pos hr _)]
  calc
    _ ≤ (C * M ^ 2) * (1 / M ^ (k + 3)) * (3 * M) ^ k :=
      mul_le_mul (mul_le_mul hNcost hcost (Real.exp_nonneg _) (by dsimp [C]; positivity)) hrk
        (by positivity) (by dsimp [C]; positivity)
    _ = C * 3 ^ k / M := by
      rw [mul_pow, pow_add]
      field_simp
    _ ≤ 1 := (div_le_iff₀ hM).mpr (by simpa only [one_mul] using (le_max_right _ _).trans hB)

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
