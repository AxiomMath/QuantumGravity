import QG.Scalar.Scattering.Clustering.ClusterUniform

/-! Recovering decay of the full defect from its exact occupation slices. -/

noncomputable section

open Filter Function
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral
open QG.Approximation (applied)

open private exists_clusterApplied_bound from QG.Scalar.Scattering.Clustering.ClusterDefect
open private clusterOrbit_translation_energy from QG.Scalar.Scattering.Clustering.ClusterOrbit
open private propSlice propSlice_hasSum from QG.Scalar.Scattering.Clustering.ClusterPropagation
open private clusterEntire_split_project from QG.Scalar.Scattering.Clustering.ClusterEntire
open private orderedCount_wave_same orderedCount_wave_other from
  QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Each exact output occupation of the collision defect decays along any
pairwise spacelike separation, for fixed inputs on the collision core. -/
def ClusterSliceDecay (x : Realized c) : Prop :=
  ∀ {k : ℕ} (u : Fin k → x.H.E), (∀ i, u i ∈ collisionCore x) →
    ∀ y : ℕ → Fin k → Four,
      (∀ i j, i ≠ j →
        Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) →
      ∀ n : ℕ, Tendsto (fun m => x.F.number.P {(n : ℝ)} (clusterDefect x (y m) u)) atTop (𝓝 0)

private theorem clusterSlices_finiteCount_iff (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (N : ℕ) (u : x.H.E) :
    finiteCount x N u ↔ ∀ n, N < n → orderedCount S n u = 0 := by
  rw [finiteCount_iff]
  simp only [hF, Sectors.fock]
  constructor
  · intro hu n hn
    apply S.ext
    intro m
    by_cases hm : m = n
    · subst m
      exact (orderedCount_wave_same S n u).trans ((hu n hn).trans (Fields.wave_zero S n).symm)
    · exact (orderedCount_wave_other S hm u).trans (Fields.wave_zero S m).symm
  · intro hu n hn
    exact (orderedCount_wave_same S n u).symm.trans (by rw [hu n hn]; exact Fields.wave_zero S n)

private theorem clusterSlices_countEntire (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {u : x.H.E} (hu : finiteCount x N u) : CountEntire S u := by
  intro B _
  apply (hasSum_sum_of_ne_finset_zero (s := Finset.range (N+1)) _).summable
  intro n hn
  have hn' : N < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
  rw [(clusterSlices_finiteCount_iff S hF N u).mp hu n hn', norm_zero, mul_zero]

private theorem clusterSlices_weighted_slice (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {u : x.H.E} (hu : CountEntire S u) (n : ℕ) :
    (2 : ℝ)^n * ‖propSlice x n u‖ ≤ countMass S 2 u := by
  have hSlice : propSlice x n = orderedCount S n := by
    simp only [propSlice, orderedCount, hF, Sectors.fock]
  rw [hSlice]
  exact (hu 2 (by norm_num)).le_tsum n (fun i _ => by positivity)

private theorem clusterSlices_defect_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} {u : Fin k → x.H.E}
    (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i)) :
    ∃ C : ℝ, ∀ (z : Fin k → Four) (n : ℕ),
      (2 : ℝ)^n * ‖propSlice x n (clusterDefect x z u)‖ ≤ C := by
  let K := applied x.K.operator
  let v (i : Fin k) := update u i (K (u i))
  obtain ⟨_, _, hInput⟩ := exists_clusterApplied_bound S hF h g hr hD (B := 1) le_rfl
  have hv (i j : Fin k) : CountEntire S (v i j) := by
    by_cases hj : j = i
    · subst j
      simpa only [v, update_self] using (hInput (u i) (huE i) (hu i)).2.2.1
    · simpa only [v, update_of_ne hj] using hu j
  obtain ⟨L, hL, hOutput⟩ := exists_clusterApplied_bound S hF h g hr
    (mul_nonneg (Nat.cast_nonneg k) hD) (B := 2) (by norm_num)
  refine ⟨L * (∏ j, countMass S (2^k * 4) (u j)) +
    ∑ i, ∏ j, countMass S (2^k * 2) (v i j), fun z n => ?_⟩
  let a (j : Fin k) := freeTranslation x (z j) (u j)
  let b (j : Fin k) := freeTranslation x (z j) (K (u j))
  let w := clusterProduct x a
  let wᵢ (i : Fin k) := clusterProduct x (fun j => freeTranslation x (z j) (v i j))
  have ha (j : Fin k) : CountEntire S (a j) :=
    (countEntire_freeTranslation_iff S hF (z j) _).mpr (hu j)
  have hEnt := bosonProduct_countEntire S hF ho ha (clusterProduct_spec S hF ho ha)
  have hwE : boundedEnergy x ((k : ℝ)*D) w :=
    clusterProduct_boundedEnergy S hF ho hD
      (fun j => clusterOrbit_translation_energy (z j) (huE j)) ha
  have hK := hOutput w hwE hEnt.1
  have hMain : (2 : ℝ)^n * ‖propSlice x n (K w)‖ ≤
      L * ∏ j, countMass S (2^k * 4) (u j) := by
    refine (clusterSlices_weighted_slice S hF hK.2.2.1 n).trans (hK.2.2.2.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hL
    simpa only [a, countMass_freeTranslation S hF, show (2 : ℝ)*2 = 4 by norm_num] using
      hEnt.2 4 (by norm_num)
  have hTerm (i : Fin k) : (2 : ℝ)^n * ‖propSlice x n (wᵢ i)‖ ≤
      ∏ j, countMass S (2^k * 2) (v i j) := by
    have hFactors (j : Fin k) : CountEntire S (freeTranslation x (z j) (v i j)) :=
      (countEntire_freeTranslation_iff S hF (z j) _).mpr (hv i j)
    have hh := bosonProduct_countEntire S hF ho hFactors (clusterProduct_spec S hF ho hFactors)
    exact (clusterSlices_weighted_slice S hF hh.1 n).trans (by
      simpa only [countMass_freeTranslation S hF] using hh.2 2 (by norm_num))
  have hInsert (i : Fin k) : wᵢ i = clusterProduct x (update a i (b i)) := by
    apply congrArg (clusterProduct x)
    funext j
    by_cases hj : j = i
    · subst j
      simp only [v, b, update_self]
    · simp only [v, a, update_of_ne hj]
  change (2 : ℝ)^n * ‖propSlice x n (K w - clusterTangent x a b)‖ ≤ _
  rw [clusterTangent, ← Finset.sum_congr rfl (fun i _ => hInsert i), map_sub, map_sum]
  have hn : 0 ≤ (2 : ℝ)^n := by positivity
  calc
    _ ≤ (2 : ℝ)^n * (‖propSlice x n (K w)‖ + ∑ i, ‖propSlice x n (wᵢ i)‖) := by
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hn
      exact add_le_add_right (norm_sum_le _ _) _
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add hMain (Finset.sum_le_sum fun i _ => hTerm i)

/-- Uniform exponential count control upgrades exact output slice decay to
decay of the whole finite-core generator defect. -/
theorem finiteClusterDecay_of_slices (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hd : ClusterSliceDecay x) : FiniteClusterDecay x := by
  intro k u hu y hSep
  have hPoint := hd u hu y hSep
  choose N E hEnergy hCount using hu
  let D := ∑ i : Fin k, max 0 (E i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have huE (i : Fin k) : boundedEnergy x D (u i) := by
    refine boundedEnergy_mono ((le_max_right 0 (E i)).trans ?_) (hEnergy i)
    exact Finset.single_le_sum (f := fun j => max 0 (E j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  obtain ⟨C, hB⟩ :=
    clusterSlices_defect_bound S hF ho h g hr hD huE
      (fun i => clusterSlices_countEntire S hF (hCount i))
  let f (m n : ℕ) := propSlice x n (clusterDefect x (y m) u)
  have hDom : ∀ᶠ m in atTop, ∀ n, ‖f m n‖ ≤ (1/2 : ℝ)^n * C := by
    refine Eventually.of_forall fun m n => ?_
    calc
      ‖f m n‖ = (1/2 : ℝ)^n * ((2 : ℝ)^n * ‖f m n‖) := by
        rw [← mul_assoc, ← mul_pow, show (1/2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB (y m) n) (by positivity)
  have hs : Summable (fun n : ℕ => (1/2 : ℝ)^n * C) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right C
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : x.H.E))
    hs hPoint hDom
  simpa only [f, (propSlice_hasSum _).tsum_eq, tsum_zero] using ht

private theorem clusterSlices_multiplies_finiteCount (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {M N : ℕ} {u v w : x.H.E}
    (hu : finiteCount x M u) (hv : finiteCount x N v) (hw : Multiplies x.F u v w) :
    finiteCount x (M+N) w := by
  rw [hF] at hw
  refine (clusterSlices_finiteCount_iff S hF _ _).mpr fun n hn => ?_
  rw [(multiplies_iff_orderedCount S c.hbar u v w).mp hw n]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [clusterEntire_split_project S i (n-i) u v]
  by_cases hM : M < i
  · rw [(clusterSlices_finiteCount_iff S hF M u).mp hu i hM]
    simp [orderedPure]
  · rw [(clusterSlices_finiteCount_iff S hF N v).mp hv (n-i) (by omega)]
    simp [orderedPure]

/-- The finite Fock product has no occupations above the sum of the
common occupation ceilings of its inputs. -/
theorem clusterProduct_finiteCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k N : ℕ} {u : Fin k → x.H.E} (hu : ∀ i, finiteCount x N (u i)) :
    finiteCount x (k*N) (clusterProduct x u) := by
  induction k with
  | zero =>
    have hprod := clusterProduct_spec S hF ho (fun i => clusterSlices_countEntire S hF (hu i))
    rw [List.ofFn_zero] at hprod
    change clusterProduct x u = x.o at hprod
    rw [hprod, ho, zero_mul]
    exact (clusterSlices_finiteCount_iff S hF 0 S.vac).mpr (orderedLow_vac S)
  | succ k ih =>
    have hprod := clusterProduct_spec S hF ho (fun i => clusterSlices_countEntire S hF (hu i))
    rw [List.ofFn_succ] at hprod
    obtain ⟨v, hv, hmul⟩ := hprod
    let tail (i : Fin k) := u i.succ
    have ht := clusterProduct_spec S hF ho
      (fun i : Fin k => clusterSlices_countEntire S hF (hu i.succ))
    have he : v = clusterProduct x tail := bosonProduct_unique S hF hv ht
    have hvCount : finiteCount x (k*N) v := by
      rw [he]
      exact ih (fun i => hu i.succ)
    simpa only [Nat.succ_mul, add_comm N] using
      clusterSlices_multiplies_finiteCount S hF (hu 0) hvCount hmul

end QG.Scalar.Scattering
