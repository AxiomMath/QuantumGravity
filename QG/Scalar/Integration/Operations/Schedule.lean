import QG.ScalarModel.Processes

/-! Select starts after the earlier bandwidth and the adjacent designs
have been specified. Every test at a fixed order is eventual in the
physical radius. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Integration
open ScalarModel

/-- The scattering, field, geometry, barrier and laboratory tests use their respective data
at fixed order. The overlap test uses the same two adjacent designs throughout. -/
structure ScheduleInputs where
  bandwidth : ℝ → ℕ
  bandwidthTop : Tendsto bandwidth atTop atTop
  bandwidthFloor : ℕ → ℕ
  startFloor : ℕ → ℝ
  test : ℕ → ℝ → Prop
  overlap : ℕ → ℝ → Prop
  cost : ℕ → ℝ → ℝ
  testEventually : ∀ n, ∀ᶠ r in atTop, test n r
  overlapEventually : ∀ n, ∀ᶠ r in atTop, overlap n r
  costSubpower : ∀ n, subpower atTop id (cost n) 0

namespace ScheduleInputs
variable (A : ScheduleInputs)

def exponent (n : ℕ) : ℝ := 1 / ((n : ℝ) + 16)^2

theorem exponent_pos (n : ℕ) : 0 < exponent n := by
  unfold exponent
  positivity

def stage (n : ℕ) (r : ℝ) : Prop :=
  1 ≤ r ∧ (∀ j ≤ n + 1, A.test j r ∧ A.overlap j r) ∧
    (∀ j ≤ n + 1, A.bandwidthFloor j ≤ A.bandwidth r) ∧
    (∀ j ≤ n + 1, |A.cost j r| ≤ r ^ exponent n) ∧
    (n : ℝ) ≤ r ^ exponent n

theorem stageEventually (n : ℕ) : ∀ᶠ r in atTop, A.stage n r := by
  have h (j : ℕ) : ∀ᶠ r in atTop, (A.test j r ∧ A.overlap j r) ∧
      A.bandwidthFloor j ≤ A.bandwidth r ∧ |A.cost j r| ≤ r ^ exponent n := by
    have hc := A.costSubpower j (exponent n) (exponent_pos n)
    simpa only [id_eq, zero_add] using
      (A.testEventually j).and (A.overlapEventually j) |>.and
        ((A.bandwidthTop.eventually_ge_atTop (A.bandwidthFloor j)).and hc)
  have hAll : ∀ᶠ r in atTop, ∀ j ≤ n + 1,
      (A.test j r ∧ A.overlap j r) ∧
        A.bandwidthFloor j ≤ A.bandwidth r ∧ |A.cost j r| ≤ r ^ exponent n := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using
      (eventually_all_finset (Finset.range (n + 2))).2 (fun j _ => h j)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hAll,
    (tendsto_rpow_atTop (exponent_pos n)).eventually_ge_atTop (n : ℝ)] with r h₁ h₂ h₃
  exact ⟨h₁, fun j hj => (h₂ j hj).1, fun j hj => (h₂ j hj).2.1,
    fun j hj => (h₂ j hj).2.2, h₃⟩


/-- The speed in Volume V, selection, on a selected stage at radius r. -/
def clockSpeed (n : ℕ) (r : ℝ) : ℝ := r ^ (-(1 / ((n : ℝ) + 16)))

theorem clockSpeed_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < clockSpeed n r :=
  Real.rpow_pos_of_pos hr _

private theorem exponent_twice_le (n : ℕ) : 2 * exponent n ≤ 1 / ((n : ℝ) + 16) := by
  have h : (0 : ℝ) < (n : ℝ) + 16 := by positivity
  unfold exponent
  field_simp
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith only [hn]

theorem clockSpeed_mul_cost {n j : ℕ} {r : ℝ} (hr : A.stage n r) (hj : j ≤ n + 1) :
    clockSpeed n r * |A.cost j r| ≤ (r ^ exponent n)⁻¹ := by
  have hp : 0 < r := zero_lt_one.trans_le hr.1
  calc
    clockSpeed n r * |A.cost j r| ≤ clockSpeed n r * r ^ exponent n :=
      mul_le_mul_of_nonneg_left (hr.2.2.2.1 j hj) (clockSpeed_pos n hp).le
    _ = r ^ (-(1 / ((n : ℝ) + 16)) + exponent n) := by
      rw [clockSpeed, Real.rpow_add hp]
    _ ≤ r ^ (-exponent n) := by
      apply Real.rpow_le_rpow_of_exponent_le hr.1
      linarith only [exponent_twice_le n]
    _ = (r ^ exponent n)⁻¹ := Real.rpow_neg hp.le _

theorem clockSpeed_le {n : ℕ} {r : ℝ} (hr : A.stage n r) :
    clockSpeed n r ≤ (r ^ exponent n)⁻¹ := by
  rw [clockSpeed, ← Real.rpow_neg (zero_le_one.trans hr.1)]
  apply Real.rpow_le_rpow_of_exponent_le hr.1
  linarith only [exponent_twice_le n, (exponent_pos n).le]

end ScheduleInputs

structure StageSchedule (A : ScheduleInputs) where
  start : ℕ → ℝ
  first : 1 ≤ start 0
  spacing : ∀ n, start n + 1 ≤ start (n + 1)
  floor : ∀ n, A.startFloor n ≤ start n
  valid : ∀ n r, start n ≤ r → A.stage n r

theorem existsSchedule (A : ScheduleInputs) : Nonempty (StageSchedule A) := by
  choose B hB using fun n => eventually_atTop.1 (A.stageEventually n)
  let T : ℕ → ℝ := Nat.rec (max 1 (max (B 0) (A.startFloor 0)))
    (fun n prev => max (prev + 1) (max (B (n + 1)) (A.startFloor (n + 1))))
  have hT (n : ℕ) : max (B n) (A.startFloor n) ≤ T n := by
    cases n <;> exact le_max_right _ _
  exact ⟨⟨T, le_max_left _ _, fun _ => le_max_left _ _,
    fun n => (le_max_right _ _).trans (hT n),
    fun n r hr => hB n r ((le_max_left _ _).trans ((hT n).trans hr))⟩⟩

namespace StageSchedule
variable {A : ScheduleInputs} (S : StageSchedule A)

theorem startLower (n : ℕ) : (n : ℝ) + 1 ≤ S.start n := by
  induction n with
  | zero => simpa using S.first
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih, S.spacing n]

theorem eligibleBounded (r : ℝ) : BddAbove {n | S.start n ≤ r} := by
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine ⟨N, fun n (hn : S.start n ≤ r) => ?_⟩
  have h : (n : ℝ) ≤ (N : ℝ) := calc
    (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ S.start n := S.startLower n
    _ ≤ r := hn
    _ ≤ N := hN
  exact Nat.cast_le.mp h

def index (r : ℝ) : ℕ := sSup {n | S.start n ≤ r}

theorem indexMonotone : Monotone S.index :=
  fun _ r hl => csSup_le_csSup' (S.eligibleBounded r) (fun _ hn => hn.trans hl)

theorem indexTop : Tendsto S.index atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (S.start n)] with r hr
  exact le_csSup (S.eligibleBounded r) (show n ∈ {j | S.start j ≤ r} from hr)

theorem atIndex {r : ℝ} (hr : S.start 0 ≤ r) : A.stage (S.index r) r :=
  S.valid _ r (Nat.sSup_mem ⟨0, hr⟩ (S.eligibleBounded r))

theorem atTransition (n : ℕ) :
    A.stage n (S.start (n + 1)) ∧ A.stage (n + 1) (S.start (n + 1)) :=
  ⟨S.valid n _ ((le_add_of_nonneg_right zero_le_one).trans (S.spacing n)),
    S.valid (n + 1) _ le_rfl⟩

theorem indexEventually : ∀ᶠ r in atTop, A.stage (S.index r) r :=
  (eventually_ge_atTop (S.start 0)).mono fun _ => S.atIndex

theorem indexSubpower : subpower atTop id (fun r => (S.index r : ℝ)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [S.indexEventually, S.indexTop.eventually_ge_atTop N] with r hr hi
  have hLarge : 1 / ε < (S.index r : ℝ) + 16 :=
    hN.trans_le ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right (by norm_num)))
  have hNonneg : 0 ≤ (S.index r : ℝ) := Nat.cast_nonneg _
  have hBase : 1 ≤ (S.index r : ℝ) + 16 := by linarith only [hNonneg]
  have hExponent : ScheduleInputs.exponent (S.index r) ≤ ε := by
    unfold ScheduleInputs.exponent
    apply (div_le_iff₀ (by positivity)).mpr
    have hProd := (div_lt_iff₀ hε).mp hLarge
    have hSquare : (S.index r : ℝ) + 16 ≤ ((S.index r : ℝ) + 16)^2 := by
      nlinarith
    linarith only [hProd, mul_le_mul_of_nonneg_right hSquare hε.le]
  simpa only [id_eq, zero_add, abs_of_nonneg hNonneg] using
    hr.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hr.1 hExponent)


theorem indexClockSpeed : Tendsto (fun r => ScheduleInputs.clockSpeed (S.index r) r) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro ε hε
    filter_upwards [S.indexEventually] with r hr
    exact hε.trans (ScheduleInputs.clockSpeed_pos _ (zero_lt_one.trans_le hr.1))
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [S.indexEventually, S.indexTop.eventually_ge_atTop N] with r hr hi
    apply (A.clockSpeed_le hr).trans_lt
    have h : 1 / ε < r ^ ScheduleInputs.exponent (S.index r) :=
      hN.trans_le ((Nat.cast_le.mpr hi).trans hr.2.2.2.2)
    rw [one_div] at h
    have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr.1)
      (ScheduleInputs.exponent (S.index r))
    rw [← inv_inv ε]
    exact (inv_lt_inv₀ hp (inv_pos.mpr hε)).mpr h

end StageSchedule
end QG.Scalar.Integration
