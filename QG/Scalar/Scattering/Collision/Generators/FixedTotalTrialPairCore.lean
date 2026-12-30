import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCount
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore

/-! The trial quartic on its physical finite-occupation graph core. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral Recognition

/-- Keep the trial two-body kernel and set number-changing active kernels
to zero. This includes quartic interactions with any spectator count. -/
def trialQuarticBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) : BlockLaw
  | 2, 2 => trialPrescribedBlock A c β 2 2
  | _, _ => 0

private theorem trialQuarticBlock_zero (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (a b : ℕ) (h : ¬ (a = 0 ∧ b = 0)) : trialQuarticBlock A c β (2+a) (2+b) = 0 := by
  rw [Nat.add_comm 2 a, Nat.add_comm 2 b]
  cases a <;> cases b <;> first | rfl | exact False.elim (h ⟨rfl,rfl⟩)

private theorem symmetric_trialQuarticBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) :
    SymmetricBlocks (trialQuarticBlock A c β) := by
  intro r s p q i j h
  rcases r with _ | _ | _ | r <;> rcases s with _ | _ | _ | s
  all_goals
    first
    | exact (symmetric_trialPrescribedBlock A c β 2 2 p q i j h)
    | simp [trialQuarticBlock]

private theorem trialQuarticBlock_integrable (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : Four} {hP : P ∈ futureCone} (N : ℕ) :
    FixedTotalCompressionIntegrable (trialQuarticBlock A c β) P hP N := by
  intro n _ a _ b _ u v i j
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact fixedTotalTrialQuarticIntegrable_occupation A c β hβ hB u v n i j
  · have hz : fixedTotalEntry (trialQuarticBlock A c β) a b n
        (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j = 0 := by
      funext q
      simp [fixedTotalEntry, trialQuarticBlock_zero A c β a b h]
    rw [hz]
    exact integrable_zero _ _ _

private theorem fixedTotalTrialQuarticBlock_sum (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (P : Four) (N : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement (trialQuarticBlock A c β) P N u v =
      ∑ n ∈ Finset.range (N+1), fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n u v := by
  unfold fixedTotalLiftElement
  apply Finset.sum_congr rfl
  intro n _
  have h (a b : ℕ) (hz : ¬(a = 0 ∧ b = 0)) :
      fixedTotalLifted (trialQuarticBlock A c β) P a b n u v = 0 := by
    simp [fixedTotalLifted, fixedTotalEntry, trialQuarticBlock_zero A c β a b hz]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
    · rfl
    · exact fun b _ hb => h 0 b fun e => hb e.2
  · exact fun a _ ha => Finset.sum_eq_zero fun b _ => h a b fun e => ha e.1

variable {P : Four} {hP : P ∈ futureCone}

private theorem occupation_sector_norm_sum_le (u v : FixedTotalOccupationSum P hP) (s : Finset ℕ) :
    (∑ n ∈ s, ‖u n‖ * ‖v n‖) ≤ ‖u‖ * ‖v‖ := by
  have hsum (w : FixedTotalOccupationSum P hP) : ‖w‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
  have hnorm (w : FixedTotalOccupationSum P hP) : (∑ n ∈ s, ‖w n‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    have hw : Summable (fun n => ‖w n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [hsum]
    exact hw.sum_le_tsum s fun _ _ => sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc
    _ ≤ (∑ n ∈ s, ‖u n‖ ^ 2) * ∑ n ∈ s, ‖v n‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul (hnorm u) (hnorm v) (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

/-- A bound on each exact quartic lift entry gives a linear occupation
bound on the physical finite-count form. -/
theorem trialQuarticBlock_column_bound_of_lifted (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hP : P ∈ futureCone) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n (u v : FixedTotalOccupationSum P hP),
      ‖fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
        (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        C * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖)
    (N : ℕ) (u v : fixedTotalFiniteOccupations P hP) (hu : ∀ m > N, u.val m = 0) :
    ‖fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v‖ ≤
      C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  let F (n : ℕ) := fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
    (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)
  unfold fixedTotalOccupationCoreElement
  rw [fixedTotalTrialQuarticBlock_sum]
  let s := Finset.range (max u.property.choose v.property.choose + 1)
  change ‖∑ n ∈ s, F n‖ ≤ _
  calc
    _ ≤ ∑ n ∈ s, ‖F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, C * ((N : ℝ) + 1) * (‖u.val n‖ * ‖v.val n‖) := by
      apply Finset.sum_le_sum
      intro n _
      have h₁ : ‖F n‖ ≤ C * ((n : ℝ) + 1) * ‖u.val n‖ * ‖v.val n‖ := by
        have hu' := congrArg (fun m => ‖u.val m‖) (Nat.zero_add n)
        have hv' := congrArg (fun m => ‖v.val m‖) (Nat.zero_add n)
        simpa only [F, hu', hv', Nat.cast_add, Nat.cast_one] using h n u.val v.val
      by_cases hn : n ≤ N
      · refine h₁.trans ?_
        rw [← mul_assoc]
        gcongr
      · simpa only [hu n (lt_of_not_ge hn), norm_zero, mul_zero, zero_mul] using h₁
    _ = C * ((N : ℝ) + 1) * ∑ n ∈ s, ‖u.val n‖ * ‖v.val n‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc (C * ((N : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (occupation_sector_norm_sum_le u.val v.val s)
        (mul_nonneg hC (by positivity))

private theorem trialQuarticBlock_column_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hP : P ∈ futureCone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (u v : fixedTotalFiniteOccupations P hP), (∀ m > N, u.val m = 0) →
      ‖fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v‖ ≤
        C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖ := by
  have hE := (norm_nonneg _).trans hP.le
  obtain ⟨C, hC, h⟩ := fixedTotalTrialPairLifted_count_bound A c β hβ hB hE
  exact ⟨C, hC, trialQuarticBlock_column_bound_of_lifted A c β hP hC (h hP le_rfl)⟩

/-- The physical quartic operator is the closure of the exact spectator
Wick form on the finite-occupation submodule at the given total. -/
theorem exists_trialQuartic_fixedTotal_graphCore (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : Four} (hP : P ∈ futureCone) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
      ∃ hD : D ≤ T.domain, ∀ u v : D,
        ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v := by
  obtain ⟨C, hC, hc⟩ := trialQuarticBlock_column_bound A c β hβ hB hP
  let M := trialQuarticBlock A c β
  let D := fixedTotalFiniteOccupations P hP
  have hs : SymmetricBlocks M := symmetric_trialQuarticBlock A c β
  have hI : ∀ N, FixedTotalCompressionIntegrable M P hP N := trialQuarticBlock_integrable A c β hβ hB
  have hB' (u : D) : ∃ K : ℝ, ∀ v : D, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K * ‖v‖ :=
    ⟨C * ((u.property.choose : ℝ) + 1) * ‖u‖, fun v => hc u.property.choose u v u.property.choose_spec⟩
  have hstep (a b : ℕ) (hab : a+1 < b) : M (2+a) (2+b) = 0 :=
    trialQuarticBlock_zero A c β a b (by omega)
  let S := fixedTotalOccupationCoreOperator M hs hI hB'
  have hsa : IsSelfAdjoint S.closure :=
    fixedTotalOccupationCoreOperator_selfAdjoint_of_upper_step M hs hI hB' hstep hC hc
  refine ⟨S.closure, hsa, fixedTotalOccupationCoreOperator_graphCore M hs hI hB' hsa, S.le_closure.1, ?_⟩
  intro u v
  have hg : Graph S.closure u (S u) :=
    graphMem.mpr (LinearPMap.le_graph_of_le S.le_closure (S.mem_graph u))
  have he := graphValue hg (S.le_closure.1 u.property)
  rw [he]
  exact fixedTotalOccupationCoreOperator_inner M hs hI hB' u v

end QG.Scalar.Scattering
