import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMark
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

/-! Installing the physical marked blocks on the finite-occupation core. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral Recognition

/-- Only a one-leg step occurs in a marked block. -/
def FixedTotalMarkedSupport (M : BlockLaw) : Prop :=
  ∀ a b, (a,b) ≠ (0,1) → (a,b) ≠ (1,0) → M (2+a) (2+b) = 0

theorem fixedTotalOriginalMark_support (A : CollisionData) (c : Constants) :
    FixedTotalMarkedSupport (originalMarkBlock A c) := by
  intro a b h₁ h₂
  have ha : (2+a,2+b) ≠ (2,3) := fun h => h₁ (Prod.ext (by have := congrArg Prod.fst h; omega)
    (by have := congrArg Prod.snd h; omega))
  have hb : (2+a,2+b) ≠ (3,2) := fun h => h₂ (Prod.ext (by have := congrArg Prod.fst h; omega)
    (by have := congrArg Prod.snd h; omega))
  simp [originalMarkBlock, ha, hb]

theorem fixedTotalAddedMark_support (A : CollisionData) (c : Constants) :
    FixedTotalMarkedSupport (addedMarkBlock A c) := by
  intro a b h₁ h₂
  apply addedMarkBlock_eq_zero
  · exact fun h => h₁ (Prod.ext (by have := congrArg Prod.fst h; omega)
      (by have := congrArg Prod.snd h; omega))
  · exact fun h => h₂ (Prod.ext (by have := congrArg Prod.fst h; omega)
      (by have := congrArg Prod.snd h; omega))

private theorem fixedTotalLifted_marked_zero {M : BlockLaw} (hM : FixedTotalMarkedSupport M)
    (P : Four) (a b n : ℕ) (u v : ∀ n, Sector (2+n))
    (h₁ : (a,b) ≠ (0,1)) (h₂ : (a,b) ≠ (1,0)) :
    fixedTotalLifted M P a b n u v = 0 := by
  simp [fixedTotalLifted, fixedTotalEntry, hM a b h₁ h₂]

theorem fixedTotalLiftElement_marked_eq (M : BlockLaw) (hM : FixedTotalMarkedSupport M)
    (P : Four) (N : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement M P N u v =
      ∑ n ∈ Finset.range N, (fixedTotalLifted M P 0 1 n u v + fixedTotalLifted M P 1 0 n u v) := by
  have hblock (n a b : ℕ) :
      fixedTotalLifted M P a b n u v =
        (if (a,b) = (0,1) then fixedTotalLifted M P 0 1 n u v else 0) +
        (if (a,b) = (1,0) then fixedTotalLifted M P 1 0 n u v else 0) := by
    by_cases h₁ : (a,b) = (0,1)
    · have ha : a = 0 := congrArg Prod.fst h₁
      have hb : b = 1 := congrArg Prod.snd h₁
      simp [ha, hb]
    by_cases h₂ : (a,b) = (1,0)
    · have ha : a = 1 := congrArg Prod.fst h₂
      have hb : b = 0 := congrArg Prod.snd h₂
      simp [ha, hb]
    simp [fixedTotalLifted_marked_zero hM P a b n u v h₁ h₂, h₁, h₂]
  have hinner (n : ℕ) (hn : n < N) :
      (∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
        fixedTotalLifted M P a b n u v) =
        fixedTotalLifted M P 0 1 n u v + fixedTotalLifted M P 1 0 n u v := by
    have h0 : 0 ∈ Finset.range (N-n+1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (N-n+1) := Finset.mem_range.mpr (by omega)
    let F := fixedTotalLifted M P 0 1 n u v
    let G := fixedTotalLifted M P 1 0 n u v
    let s := Finset.range (N-n+1)
    have he : (∑ a ∈ s, ∑ b ∈ s, fixedTotalLifted M P a b n u v) =
        ∑ a ∈ s, ∑ b ∈ s, ((if (a,b) = (0,1) then F else 0) + (if (a,b) = (1,0) then G else 0)) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hblock n a b
    change (∑ a ∈ s, ∑ b ∈ s, fixedTotalLifted M P a b n u v) = F + G
    rw [he]
    simp only [Finset.sum_add_distrib, Prod.mk.injEq]
    have hf : (∑ a ∈ s, ∑ b ∈ s, if a = 0 ∧ b = 1 then F else 0) = F := by
      rw [Finset.sum_eq_single_of_mem 0 h0]
      · rw [Finset.sum_eq_single_of_mem 1 h1]
        · simp
        · intro b _ hb
          simp [hb]
      · intro a _ ha
        simp [ha]
    have hg : (∑ a ∈ s, ∑ b ∈ s, if a = 1 ∧ b = 0 then G else 0) = G := by
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · rw [Finset.sum_eq_single_of_mem 0 h0]
        · simp
        · intro b _ hb
          simp [hb]
      · intro a _ ha
        simp [ha]
    rw [hf, hg]
  unfold fixedTotalLiftElement
  rw [Finset.sum_range_succ]
  have htail :
      (∑ a ∈ Finset.range (N-N+1), ∑ b ∈ Finset.range (N-N+1),
        fixedTotalLifted M P a b N u v) = 0 := by
    simp only [Nat.sub_self, Nat.zero_add, Finset.sum_range_one]
    exact fixedTotalLifted_marked_zero hM P 0 0 N u v (by decide) (by decide)
  rw [htail, add_zero]
  exact Finset.sum_congr rfl fun n hn => hinner n (Finset.mem_range.mp hn)

private theorem fixedTotalSectorNormsum_le {P : Four} {hP : P ∈ futureCone}
    (u v : FixedTotalOccupationSum P hP) (s : Finset ℕ) (r t : ℕ) :
    (∑ n ∈ s, ‖u (r+n)‖ * ‖v (t+n)‖) ≤ ‖u‖ * ‖v‖ := by
  have hnorm (w : FixedTotalOccupationSum P hP) (j : ℕ) :
      (∑ n ∈ s, ‖w (j+n)‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    have hsum : ‖w‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    have hw : Summable (fun n => ‖w n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [hsum, ← Finset.sum_image (f := fun n => ‖w n‖ ^ 2)
      (g := fun n => j+n) (fun _ _ _ _ h => Nat.add_left_cancel h)]
    exact hw.sum_le_tsum _ fun _ _ => sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖u (r+n)‖) (fun n => ‖v (t+n)‖)).trans
    ((mul_le_mul (hnorm u r) (hnorm v t) (by positivity) (by positivity)).trans_eq (mul_pow _ _ _).symm)

private theorem markedPrice_le (n L : ℕ) (h : n ≤ L) :
    Real.sqrt ((n+1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
  have hL : 1 ≤ (L : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hn : ((n+1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  rw [← Real.sqrt_sq (show 0 ≤ (L : ℝ) + 1 by positivity)]
  exact Real.sqrt_le_sqrt (hn.trans (by nlinarith only [hL, sq_nonneg ((L : ℝ)+1-1)]))

/-- The Wick operator column on an incoming occupation cut is bounded
even when the outgoing test uses any finite occupation. -/
theorem fixedTotalMarkedCore_column_bound (M : BlockLaw) (hM : FixedTotalMarkedSupport M)
    {P : Four} {hP : P ∈ futureCone} {C : ℝ} (hC : 0 ≤ C)
    (hforward : ∀ n (u v : FixedTotalOccupationSum P hP),
      ‖fixedTotalLifted M P 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        C * Real.sqrt ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (1+n)‖)
    (hreverse : ∀ n (u v : FixedTotalOccupationSum P hP),
      ‖fixedTotalLifted M P 1 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        C * Real.sqrt ((n+1 : ℕ) : ℝ) * ‖v (0+n)‖ * ‖u (1+n)‖)
    (N : ℕ) (u v : fixedTotalFiniteOccupations P hP) (hu : ∀ m > N, u.val m = 0) :
    ‖fixedTotalOccupationCoreElement M u v‖ ≤
      (2*C) * ((N : ℝ)+1) * ‖u‖ * ‖v‖ := by
  let W := C * ((N : ℝ)+1)
  let s := Finset.range (max u.property.choose v.property.choose)
  let U := fixedTotalOccupationSumWave u.val
  let V := fixedTotalOccupationSumWave v.val
  let F (n : ℕ) := fixedTotalLifted M P 0 1 n U V
  let G (n : ℕ) := fixedTotalLifted M P 1 0 n U V
  unfold fixedTotalOccupationCoreElement
  rw [fixedTotalLiftElement_marked_eq M hM]
  change ‖∑ n ∈ s, (F n + G n)‖ ≤ _
  have hf (n : ℕ) : ‖F n‖ ≤ W * (‖u.val (0+n)‖ * ‖v.val (1+n)‖) := by
    have h := hforward n u.val v.val
    by_cases hn : n ≤ N
    · refine h.trans ?_
      rw [← mul_assoc]
      unfold W
      gcongr
      exact markedPrice_le n N hn
    · have hz : ‖u.val (0+n)‖ = 0 := by
        rw [show 0+n = n by omega, hu n (lt_of_not_ge hn), norm_zero]
      simpa only [F, U, V, hz, mul_zero, zero_mul] using h
  have hg (n : ℕ) : ‖G n‖ ≤ W * (‖v.val (0+n)‖ * ‖u.val (1+n)‖) := by
    have h := hreverse n u.val v.val
    by_cases hn : n ≤ N
    · refine h.trans ?_
      rw [← mul_assoc]
      unfold W
      gcongr
      exact markedPrice_le n N hn
    · have hn' : N < 1+n := by omega
      have hz : ‖u.val (1+n)‖ = 0 := by rw [hu (1+n) hn', norm_zero]
      simpa only [G, U, V, hz, mul_zero] using h
  calc
    _ ≤ ∑ n ∈ s, (‖F n‖ + ‖G n‖) := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ => norm_add_le _ _)
    _ ≤ ∑ n ∈ s,
        (W * (‖u.val (0+n)‖ * ‖v.val (1+n)‖) + W * (‖v.val (0+n)‖ * ‖u.val (1+n)‖)) :=
      Finset.sum_le_sum fun n _ => add_le_add (hf n) (hg n)
    _ = W * (∑ n ∈ s, ‖u.val (0+n)‖ * ‖v.val (1+n)‖) +
        W * (∑ n ∈ s, ‖v.val (0+n)‖ * ‖u.val (1+n)‖) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * (‖u‖ * ‖v‖) + W * (‖v‖ * ‖u‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (fixedTotalSectorNormsum_le u.val v.val s 0 1) (by unfold W; positivity))
        (mul_le_mul_of_nonneg_left (fixedTotalSectorNormsum_le v.val u.val s 0 1) (by unfold W; positivity))
    _ = _ := by unfold W; ring

theorem fixedTotalMarked_compressionIntegrable (M : BlockLaw) (hM : FixedTotalMarkedSupport M)
    {P : Four} {hP : P ∈ futureCone}
    (hF : ∀ n (u v : FixedTotalOccupationSum P hP) i j,
      Integrable (fixedTotalEntry M 0 1 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j)
        (fixedTotalSpectatorMeasure 0 1 n P))
    (hR : ∀ n (u v : FixedTotalOccupationSum P hP) j i,
      Integrable (fixedTotalEntry M 1 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) j i)
        (fixedTotalSpectatorMeasure 1 0 n P))
    (N : ℕ) : FixedTotalCompressionIntegrable M P hP N := by
  intro n _ a _ b _ u v i j
  by_cases h₁ : (a,b) = (0,1)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₁
    exact hF n u v i j
  by_cases h₂ : (a,b) = (1,0)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₂
    exact hR n u v i j
  have hz : fixedTotalEntry M a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j = 0 := by
    funext z
    simp [fixedTotalEntry, hM a b h₁ h₂]
  rw [hz]
  exact integrable_zero _ _ _

theorem fixedTotalMarked_upper_step (M : BlockLaw) (hM : FixedTotalMarkedSupport M)
    (a b : ℕ) (h : a+1 < b) : M (2+a) (2+b) = 0 :=
  hM a b (fun h₁ => by have := (Prod.ext_iff.mp h₁); omega)
    (fun h₂ => by have := (Prod.ext_iff.mp h₂); omega)

private theorem exists_fixedTotal_graphCore_of_column_bound (M : BlockLaw) (hs : SymmetricBlocks M)
    {P : Four} {hP : P ∈ futureCone} (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hstep : ∀ a b, a+1 < b → M (2+a) (2+b) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hcolumn : ∀ N (u v : fixedTotalFiniteOccupations P hP), (∀ m > N, u.val m = 0) →
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
      ∃ hD : D ≤ T.domain, ∀ u v : D,
        ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement M u v := by
  intro H D
  have hB (u : D) : ∃ K : ℝ, ∀ v : D, ‖fixedTotalOccupationCoreElement M u v‖ ≤ K * ‖v‖ :=
    ⟨C * ((u.property.choose : ℝ) + 1) * ‖u‖,
      fun v => hcolumn u.property.choose u v u.property.choose_spec⟩
  let S := fixedTotalOccupationCoreOperator M hs hI hB
  have hsa : IsSelfAdjoint S.closure :=
    fixedTotalOccupationCoreOperator_selfAdjoint_of_upper_step M hs hI hB hstep hC hcolumn
  refine ⟨S.closure, hsa, fixedTotalOccupationCoreOperator_graphCore M hs hI hB hsa, S.le_closure.1, ?_⟩
  intro u v
  have hg : Graph S.closure u (S u) :=
    graphMem.mpr (LinearPMap.le_graph_of_le S.le_closure (S.mem_graph u))
  have he := graphValue hg (S.le_closure.1 u.property)
  rw [he]
  exact fixedTotalOccupationCoreOperator_inner M hs hI hB u v

/-- At each future timelike total, the original mark together with its
adjoint has the physical finite-occupation graph core and exact Wick entries. -/
theorem exists_originalMark_fixedTotal_graphCore (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {P : Four} (hP : P ∈ futureCone) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
      ∃ hD : D ≤ T.domain, ∀ u v : D,
        ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement (originalMarkBlock A c) u v := by
  obtain ⟨K, hK, h⟩ := exists_fixedTotalOriginalMark_bound A c hA
  let M := originalMarkBlock A c
  have hM : FixedTotalMarkedSupport M := fixedTotalOriginalMark_support A c
  have hI : ∀ N, FixedTotalCompressionIntegrable M P hP N :=
    fixedTotalMarked_compressionIntegrable M hM
      (fun n u v => (h hP n u v).1)
      (fun n u v => (h hP n u v).2.1)
  have hC : 0 ≤ K * P.1 ^ 2 := by positivity
  exact exists_fixedTotal_graphCore_of_column_bound M (symmetric_originalMarkBlock A c)
    hI (fixedTotalMarked_upper_step M hM) (mul_nonneg (by norm_num) hC)
    (fixedTotalMarkedCore_column_bound M hM hC
      (fun n u v => (h hP n u v).2.2.1) (fun n u v => (h hP n u v).2.2.2))

/-- At each future timelike total, the added mark together with its
adjoint has the physical finite-occupation graph core and exact Wick entries. -/
theorem exists_addedMark_fixedTotal_graphCore (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) {P : Four} (hP : P ∈ futureCone) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
      ∃ hD : D ≤ T.domain, ∀ u v : D,
        ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ = fixedTotalOccupationCoreElement (addedMarkBlock A c) u v := by
  obtain ⟨K, hK, h⟩ := exists_fixedTotalAddedMark_bound A c hA
  let M := addedMarkBlock A c
  have hM : FixedTotalMarkedSupport M := fixedTotalAddedMark_support A c
  have hI : ∀ N, FixedTotalCompressionIntegrable M P hP N :=
    fixedTotalMarked_compressionIntegrable M hM
      (fun n u v => (h hP n u v).1)
      (fun n u v => (h hP n u v).2.1)
  have hC : 0 ≤ K * P.1 ^ 2 := by positivity
  exact exists_fixedTotal_graphCore_of_column_bound M (symmetric_addedMarkBlock A c)
    hI (fixedTotalMarked_upper_step M hM) (mul_nonneg (by norm_num) hC)
    (fixedTotalMarkedCore_column_bound M hM hC
      (fun n u v => (h hP n u v).2.2.1) (fun n u v => (h hP n u v).2.2.2))

end QG.Scalar.Scattering
