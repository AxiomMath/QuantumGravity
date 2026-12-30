import QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
import QG.Scalar.Scattering.LowerClock.LowerClockBandOperators

/-! Both signs of the free limit of the finite occupation compressions. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition ActiveBands LogMass

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel lowerClock_slotBound_compensated lowerClock_pairSlot_bound
  lowerClock_markSlot_bound lowerClock_cutSlot_swapped lowerClock_zeroSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_originalHigh lowerClock_otherHigh
  from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
open private evenOdd from QG.Canonical.ActiveBands

private theorem lowerClock_ordinarySlots (p : Packets x) (A : CollisionData)
    (hrows : LowerOrdinaryRows p A) (D : ℝ) (hD : 0 ≤ D) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i j, LowerClockSlotAbsoluteBound p
      (lowerClock_cutKernel D (ordinary A c (2+m) (2+l))) n i j C := by
  by_cases h : 5 ≤ 2+m+(2+l)
  · obtain ⟨Q, _, _, hrow⟩ := hrows m l h D hD
    let L := ENNReal.ofReal Q * occupationRestMeasure l univ
    let R := ENNReal.ofReal Q * occupationRestMeasure m univ
    refine ⟨Real.sqrt L.toReal * Real.sqrt R.toReal, by positivity, fun i j => ?_⟩
    let K := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+m) (2+l)
    have he : lowerClock_cutKernel D (ordinary A c (2+m) (2+l)) = K := by
      funext u v i j
      simp only [K, lowerClock_cutKernel, ordinary, h, ite_true, activeEnergyCut]
    rw [he]
    have hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) := by
      have he : MeasurableSet {z : Shell (2+m) × Shell (2+l) | (total z.1).1 ≤ D} := by
        unfold total nullVec
        exact measurableSet_le (by fun_prop) measurable_const
      exact Measurable.ite he (measurable_ordinaryBlock A c i j) measurable_const
    exact lowerClock_slotBound_compensated p K i j hK (ordinaryMassBalance m l)
      (measurable_ordinaryMassBalance m l) (positive_ordinaryMassBalance m l)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hrow i j)
  · refine ⟨0, le_rfl, fun i j => ?_⟩
    have he : ordinary A c (2+m) (2+l) = 0 := by funext u v a b; exact ite_eq_right h
    rw [he]
    exact lowerClock_zeroSlot_bound p m l n D i j

private theorem lowerClock_bandSlotBounds (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ D ∈ Ioc 0 E, ∀ m l n : ℕ,
      ∃ C : ℕ → ℝ, Summable C ∧ (∀ b, 0 ≤ C b) ∧
        ∀ b i j, LowerClockSlotAbsoluteBound p
          (lowerClock_cutKernel D (block d A c b (2+m) (2+l))) n i j (C b) := by
  obtain ⟨E, hE, L, hL, hpair⟩ := lowerClock_pairBands_weightedMarginals d A p
  obtain ⟨M, hM, hmark⟩ := lowerClock_weightedMark_cartesian_contraction p d A hA hS
  let F := min E (min (c.mass/4) (c.vertex⁻¹/2))
  refine ⟨F, lt_min hE (lt_min (by positivity [planck_pos c]) (by positivity [vertex_pos c])),
    fun D hD m l n => ?_⟩
  have hD₀ : D ∈ Ioc 0 E := ⟨hD.1, hD.2.trans (min_le_left _ _)⟩
  have hD₁ : D ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹) := by
    refine ⟨hD.1, lt_min ?_ ?_⟩
    · exact ((hD.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith [planck_pos c])
    · exact ((hD.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr (vertex_pos c)])
  obtain ⟨C₀, hC₀, hord⟩ := lowerClock_ordinarySlots p A hrows D hD.1.le m l n
  let P := pairSchurCartesianBound c (L * D)
  let M₁ (o : Bool) := 3 * M * Real.sqrt ((if o then D / c.mass else c.vertex * D)^5)
  let T := P + M₁ true + M₁ false
  let w (k : ℕ) : ℝ := T / ((k : ℝ)+1)^2
  let C (b : ℕ) : ℝ := if b = 0 then C₀ else w ((b-1)/2)
  have hP : 0 ≤ P := pairSchurCartesianBound_nonneg c (mul_nonneg hL hD.1.le)
  have hM₁ (o : Bool) : 0 ≤ M₁ o := by dsimp only [M₁]; positivity
  have hT : 0 ≤ T := add_nonneg (add_nonneg hP (hM₁ true)) (hM₁ false)
  have hw : Summable w := by
    have h := ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).mul_left T
    simpa only [w, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using
      (summable_nat_add_iff 1).2 h
  have hsum : Summable C := by
    apply (summable_nat_add_iff 1).mp
    let f (j : ℕ) := C (j+1)
    apply (evenOdd.summable_iff (f := f)).mp
    refine ((hw.hasSum.congr_fun fun k => ?_).sum (hw.hasSum.congr_fun fun k => ?_)).summable
    · change C (2*k+1) = w k
      simp only [C, show 2*k+1 ≠ 0 by omega, ite_false]
      congr 1
      omega
    · change C ((2*k+1)+1) = w k
      simp only [C, show 2*k+1+1 ≠ 0 by omega, ite_false]
      congr 1
      omega
  have hC (b : ℕ) : 0 ≤ C b := by
    unfold C w
    split_ifs
    · exact hC₀
    · positivity
  have enlarge {m' l' : ℕ} {K : KernelRS (2+m') (2+l')} {R S : ℝ} {i j}
      (h : LowerClockSlotAbsoluteBound p K n i j R) (hRS : R ≤ S) :
      LowerClockSlotAbsoluteBound p K n i j S := by
    intro u v
    exact ⟨(h u v).1, (h u v).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRS (norm_nonneg _)) (norm_nonneg _))⟩
  have hmarked (o : Bool) (k : ℕ) :
      (∀ i j, LowerClockSlotAbsoluteBound p (m := 0) (l := 1)
        (lowerClock_cutKernel D (weightedMark A c o (d.angular k))) n i j (w k)) ∧
      (∀ i j, LowerClockSlotAbsoluteBound p (m := 1) (l := 0)
        (lowerClock_cutKernel D (fun q p j i => conj (weightedMark A c o (d.angular k) p q i j)))
          n i j (w k)) := by
    let R := M₁ o / ((k : ℝ)+1)^2
    have hz : 0 ≤ R := by dsimp only [R]; positivity [hM₁ o]
    have hle : R ≤ w k := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      cases o <;> dsimp only [T] <;> linarith [hM₁ true, hM₁ false]
    have H (i j) := lowerClock_markSlot_bound p (weightedMark A c o (d.angular k))
      D n i j hz (hmark D hD₁ o k i j)
    exact ⟨fun i j => enlarge (H i j) hle,
      fun i j => enlarge (lowerClock_cutSlot_swapped p _ D j i (H j i)) hle⟩
  have hzero {m' l' : ℕ} {K : KernelRS (2+m') (2+l')} {R : ℝ} (hR : 0 ≤ R) (hK : K = 0) :
      ∀ i j, LowerClockSlotAbsoluteBound p (lowerClock_cutKernel D K) n i j R := by
    subst K
    exact fun i j => enlarge (lowerClock_zeroSlot_bound p m' l' n D i j) hR
  refine ⟨C, hsum, hC, ?_⟩
  intro b
  rcases b with _ | b
  · simpa only [C, ite_eq_left (show 0 = 0 from rfl), ActiveBands.block] using hord
  have hstep (k : ℕ) : C (2*k+1) = w k ∧ C (2*k+1+1) = w k := by
    constructor <;> simp only [C, show 2*k+1 ≠ 0 by omega, show 2*k+1+1 ≠ 0 by omega, ite_false] <;>
      congr 1 <;> omega
  rcases Nat.mod_two_eq_zero_or_one b with he | he
  · obtain ⟨k, rfl⟩ : ∃ k, b = 2*k := ⟨b/2, by omega⟩
    obtain ⟨h23, h32⟩ := hmarked true k
    rw [block_original, (hstep k).1]
    by_cases hh : 4 ≤ 2+m ∨ 4 ≤ 2+l
    · exact hzero (by dsimp only [w]; positivity) (lowerClock_originalHigh A c _ (by omega) (by omega) hh)
    have hm : m = 0 ∨ m = 1 := by omega
    have hl : l = 0 ∨ l = 1 := by omega
    rcases hm with rfl | rfl <;> rcases hl with rfl | rfl
    · let R := pairSchurCartesianBound c (L * D / ((k : ℝ)+1)^2)
      have hR : 0 ≤ R := pairSchurCartesianBound_nonneg c (div_nonneg (mul_nonneg hL hD.1.le) (sq_nonneg _))
      have hle : Real.sqrt R * Real.sqrt R ≤ w k := by
        rw [← pow_two, Real.sq_sqrt hR, show R = P / ((k : ℝ)+1)^2 by
          dsimp only [R, P]
          rw [pairSchurCartesianBound_mul c (L * D / ((k : ℝ)+1)^2),
            pairSchurCartesianBound_mul c (L * D)]
          ring]
        exact div_le_div_of_nonneg_right (by dsimp only [T]; linarith [hM₁ true, hM₁ false]) (sq_nonneg _)
      intro i j
      apply enlarge _ hle
      apply lowerClock_pairSlot_bound
      · intro i j
        have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
          measurable_const.sub ((measurable_pairCos i j).pow_const 2)
        exact (Complex.continuous_ofReal.measurable.comp
          ((d.smooth k 0).continuous.measurable.comp hdist)).mul
            (measurable_pairKernel A c true i j)
      · simpa only [block_original] using hpair D hD₀ k i j
    · exact h23
    · exact h32
    · exact hzero (by dsimp only [w]; positivity) rfl
  · obtain ⟨k, rfl⟩ : ∃ k, b = 2*k+1 := ⟨b/2, by omega⟩
    obtain ⟨h23, h32⟩ := hmarked false k
    rw [block_other]
    rw [show C (2*k+1+1) = w k from (hstep k).2]
    by_cases hh : 4 ≤ 2+m ∨ 4 ≤ 2+l
    · exact hzero (by dsimp only [w]; positivity) (lowerClock_otherHigh A c _ (by omega) (by omega) hh)
    have hm : m = 0 ∨ m = 1 := by omega
    have hl : l = 0 ∨ l = 1 := by omega
    rcases hm with rfl | rfl <;> rcases hl with rfl | rfl
    · exact hzero (by dsimp only [w]; positivity) rfl
    · exact h23
    · exact h32
    · exact hzero (by dsimp only [w]; positivity) rfl

/-- A single prescribed angular band has both signed strong limits on
each finite occupation compression of the physical energy and count gate. -/
theorem lowerClock_cutBand_free_operators (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ b N : ℕ,
      ∃ X Y : Op x.H,
        (∀ u v, ⟪v, X u⟫_ℂ = LowerClock.band p A ϑ d b N
          (LowerClock.cut x B N u) (LowerClock.cut x B N v)) ∧
        (∀ u v, ⟪v, Y u⟫_ℂ =
          ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s-1),
            RadialForms.lifted x (RadialForms.entry p (block d A c b (a-n) (s-n))) n
              (LowerClock.cut x B N u) (LowerClock.cut x B N v)) ∧
        (∀ out u, Tendsto (fun t => delayFreeConjugate x X t u) (times out)
          (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • Y u))) := by
  obtain ⟨E, hE, hs⟩ := lowerClock_bandSlotBounds p A d hA hS hrows
  refine ⟨E,hE,fun B hB b N => ?_⟩
  let D := gateActiveCap c B
  have hD n : D n ∈ Ioc 0 E := ⟨gateActiveCap_pos hB.1 n, (gateActiveCap_le n).trans hB.2⟩
  let K := block d A c b
  let P := LowerClock.cut x B N
  have ht (a s n : ℕ) (ha : 2 ≤ a-n) (hs' : 2 ≤ s-n) : ∃ X Y : Op x.H,
      (∀ u v, ⟪v, X u⟫_ℂ = RadialForms.lifted x
        (RadialForms.active p ϑ (some (width d b)) (K (a-n) (s-n))) n (P u) (P v)) ∧
      (∀ u v, ⟪v, Y u⟫_ℂ = RadialForms.lifted x
        (RadialForms.entry p (K (a-n) (s-n))) n (P u) (P v)) ∧
      (∀ out u, Tendsto (fun t => delayFreeConjugate x X t u) (times out)
        (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • Y u))) := by
    have e₁ : a-n = 2+(a-n-2) := by omega
    have e₂ : s-n = 2+(s-n-2) := by omega
    rw [e₁,e₂]
    obtain ⟨C, _, _, hC⟩ := hs (D n) (hD n) (a-n-2) (s-n-2) n
    exact lowerClock_cutLift_operators p _ ϑ (width_bounds d b) B n N (fun _ _ => C b)
      (fun i j => lowerClock_slotBound_of_absolute p _ _ i j (hC b i j))
  choose R S hR hPair hlim using ht
  let J (a s n : ℕ) : Prop := 2 ≤ a-n ∧ 2 ≤ s-n
  let X (a s n : ℕ) : Op x.H := if h : J a s n then R a s n h.1 h.2 else 0
  let Y (a s n : ℕ) : Op x.H := if h : J a s n then S a s n h.1 h.2 else 0
  let I := Finset.Icc 2 N
  let M (a s : ℕ) := Finset.range (min a s-1)
  have hJ (a s n : ℕ) (hn : n ∈ M a s) : J a s n := by
    have hh := Finset.mem_range.mp hn
    dsimp only [J]
    omega
  refine ⟨∑ a ∈ I, ∑ s ∈ I, ∑ n ∈ M a s, X a s n,
    ∑ a ∈ I, ∑ s ∈ I, ∑ n ∈ M a s, Y a s n, ?_, ?_, ?_⟩
  · intro u v
    simp only [LowerClock.band, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun n hn => by
        simpa only [X, dite_eq_left (hJ a s n hn)] using
          hR a s n (hJ a s n hn).1 (hJ a s n hn).2 u v
  · intro u v
    simp only [sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun n hn => by
        simpa only [Y, dite_eq_left (hJ a s n hn)] using
          hPair a s n (hJ a s n hn).1 (hJ a s n hn).2 u v
  · intro out u
    have h (a s n : ℕ) (hn : n ∈ M a s) := hlim a s n (hJ a s n hn).1 (hJ a s n hn).2 out u
    have hh (a s n : ℕ) (hn : n ∈ M a s) :
        Tendsto (fun t => delayFreeConjugate x (X a s n) t u) (times out)
          (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • Y a s n u)) := by
      simpa only [X, Y, dite_eq_left (hJ a s n hn)] using h a s n hn
    simpa only [delayFreeConjugate_apply, sum_apply, map_sum, Finset.smul_sum] using
      tendsto_finsetSum I (fun a _ => tendsto_finsetSum I (fun s _ => tendsto_finsetSum (M a s) (hh a s)))

end QG.Scalar.Scattering
