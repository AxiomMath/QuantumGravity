import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Independent local length coordinates for normalized hard shapes. -/

noncomputable section

open Set Filter QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace QG.Scalar.Binding.PressureHardLengthCoordinates

/-- The squared-length differential is onto on the zero-total-momentum
directions whenever two legs are nonparallel and every leg is nonzero. -/
theorem squaredLength_differential_surjective {n : ℕ} (y : Shell n)
    (hy : ∀ i, y i ≠ 0) {u v : Fin n} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![y u, y v]) (b : Fin n → ℝ) :
    ∃ z : Shell n, (∑ i, z i) = 0 ∧ ∀ i, 2 * ⟪y i, z i⟫_ℝ = b i := by
  let base (i : Fin n) := (b i / (2 * ‖y i‖ ^ 2)) • y i
  let V := ∑ i, base i
  let a := ⟪y u, y v⟫_ℝ / ‖y u‖ ^ 2
  let p := y v - a • y u
  have hpos (i : Fin n) : 0 < ‖y i‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (hy i)) _
  have hpu : ⟪y u, p⟫_ℝ = 0 := by
    dsimp [p, a]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (hpos u).ne', sub_self]
  have hp : p ≠ 0 := by
    intro hz
    have h := (LinearIndependent.pair_iff' (hy u)).mp hpair a (sub_eq_zero.mp hz).symm
    exact h
  have hpv : ⟪y v, p⟫_ℝ = ‖p‖ ^ 2 := by
    have he : y v = p + a • y u := (sub_add_cancel _ _).symm
    conv_lhs => lhs; rw [he]
    rw [inner_add_left, real_inner_smul_left, hpu, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  let w := (-⟪y v, V⟫_ℝ / ‖p‖ ^ 2) • p
  let w' := -V - w
  have hwu : ⟪y u, w⟫_ℝ = 0 := by rw [show w = _ • p from rfl, real_inner_smul_right, hpu, mul_zero]
  have hwv : ⟪y v, w'⟫_ℝ = 0 := by
    dsimp only [w', w]
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right, hpv]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)]
    ring
  let z := base + Pi.single u w + Pi.single v w'
  have hbase (i : Fin n) : 2 * ⟪y i, base i⟫_ℝ = b i := by
    rw [show base i = (b i / (2 * ‖y i‖ ^ 2)) • y i from rfl,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr (hy i)]
  refine ⟨z, ?_, ?_⟩
  · simp only [z, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
    change V + w + w' = 0
    dsimp only [w']
    abel
  · intro i
    by_cases hi : i = u
    · subst i
      simpa [z, Pi.single_eq_same, Pi.single_eq_of_ne huv, inner_add_right, hwu] using hbase u
    by_cases hj : i = v
    · subst i
      simpa [z, Pi.single_eq_same, Pi.single_eq_of_ne huv.symm, inner_add_right, hwv] using hbase v
    · simpa [z, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj] using hbase i

private def closeCLM (n : ℕ) : Shell n →L[ℝ] Shell (n + 1) :=
  ContinuousLinearMap.pi (Fin.snoc (fun i => ContinuousLinearMap.proj i)
    (-∑ i : Fin n, ContinuousLinearMap.proj i))

private theorem closeCLM_apply (n : ℕ) (x : Shell n) : closeCLM n x = vacancyRestClose x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [closeCLM, vacancyRestClose]
  · simp [closeCLM, vacancyRestClose]

/-- Squared lengths in free Cartesian legs, with the last leg enforcing zero
total momentum. -/
def squaredLengths (n : ℕ) (x : Shell n) (i : Fin (n + 1)) : ℝ :=
  ‖vacancyRestClose x i‖ ^ 2

private def derivative (n : ℕ) (x : Shell n) : Shell n →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (2 • innerSL ℝ (vacancyRestClose x i)).comp ((ContinuousLinearMap.proj i).comp (closeCLM n))

private theorem squaredLengths_derivative (n : ℕ) (x : Shell n) :
    HasStrictFDerivAt (squaredLengths n) (derivative n x) x := by
  apply hasStrictFDerivAt_pi''
  intro i
  have hi := (((ContinuousLinearMap.proj i).comp (closeCLM n))).hasStrictFDerivAt (x := x)
  have h := (hasStrictFDerivAt_norm_sq (((ContinuousLinearMap.proj i).comp (closeCLM n)) x)).comp x hi
  simp only [squaredLengths, derivative, ContinuousLinearMap.proj_pi, ContinuousLinearMap.comp_apply,
    closeCLM_apply] at h ⊢
  exact h

/-- The squared-length map is locally onto around any nondegenerate centred
tuple. The free-leg neighborhood can be taken arbitrarily small. -/
theorem squaredLengths_map_nhds {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v]) :
    map (squaredLengths n) (𝓝 x) = 𝓝 (squaredLengths n x) := by
  apply (squaredLengths_derivative n x).map_nhds_eq_of_surj
  rw [LinearMap.range_eq_top]
  intro b
  obtain ⟨z, hz, hz'⟩ := squaredLength_differential_surjective (vacancyRestClose x) hx huv hpair b
  refine ⟨Fin.init z, ?_⟩
  funext i
  simpa [derivative, closeCLM_apply, vacancyRestClose_init hz, innerSL_apply_apply, two_smul, two_mul]
    using hz' i

open MovingHardQuotient

/-- For the physical eight- or nine-leg shape band, each length vector on
the unit-sum hyperplane in a sufficiently small neighborhood is realized
by a shape in one compact subpatch. -/
theorem hard_lengths_neighborhood {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9)
    (F : Bands (n + 1)) (q : ℕ) :
    ∃ (y : Shell (n + 1)) (K : Set (Shell (n + 1))) (ε : ℝ),
      y ∈ K ∧ IsCompact K ∧ K ⊆ F.sets q ∧ 0 < ε ∧
      ∀ t : Fin (n + 1) → ℝ, dist t (fun j => ‖y j‖) < ε →
        (∑ i, t i) = 1 → ∃ z ∈ K, ∀ i, ‖z i‖ = t i := by
  obtain ⟨y, hy⟩ := F.nonempty q
  obtain ⟨U, hU, hUF⟩ := F.relativeOpen q
  have hyU : y ∈ U := by rw [hUF] at hy; exact hy.2
  have hnorm : y ∈ normalizedShapeSpace (n + 1) := (F.subset q hy).1
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hyU)
  let K := normalizedShapeSpace (n + 1) ∩ Metric.closedBall y (ρ / 2)
  have hK : IsCompact K :=
    (isCompact_closedBall y (ρ / 2)).inter_left (normalizedShapeSpace_closed (n + 1))
  have hKF : K ⊆ F.sets q := by
    intro z hz
    rw [hUF]
    exact ⟨hz.1, hball (Metric.closedBall_subset_ball (half_lt_self hρ) hz.2)⟩
  have hyK : y ∈ K := ⟨hnorm, Metric.mem_closedBall_self (half_pos hρ).le⟩
  let x := Fin.init y
  have hxy : vacancyRestClose x = y := vacancyRestClose_init hnorm.1
  have hlegs (i : Fin (n + 1)) : 0 < ‖y i‖ :=
    (by positivity : 0 < (99 / 100 : ℝ) / ((n + 1 : ℕ) : ℝ)).trans ((F.subset q hy).2.1 i).1
  have hnonzero (i : Fin (n + 1)) : vacancyRestClose x i ≠ 0 := by
    rw [hxy]
    exact norm_pos_iff.mp (hlegs i)
  have hN : 1 < n + 1 := by rcases hn with h | h <;> omega
  let v : Fin (n + 1) := ⟨1, hN⟩
  have huv : (0 : Fin (n + 1)) ≠ v := by
    intro h
    have h' := congrArg Fin.val h
    norm_num [v] at h'
  have hpair : LinearIndependent ℝ ![vacancyRestClose x 0, vacancyRestClose x v] := by
    rw [hxy]
    exact F.nonparallel q _ hy huv
  let V := vacancyRestClose ⁻¹' Metric.ball y (ρ / 2)
  have hV : V ∈ 𝓝 x := (vacancyRestClose_continuous n).continuousAt
    (by simpa only [hxy] using Metric.ball_mem_nhds y (half_pos hρ))
  have hSq : squaredLengths n '' V ∈ 𝓝 (squaredLengths n x) := by
    rw [← squaredLengths_map_nhds x hnonzero huv hpair]
    exact mem_map.mpr (mem_of_superset hV (subset_preimage_image _ _))
  let lens : Fin (n + 1) → ℝ := fun i => ‖y i‖
  let sq (t : Fin (n + 1) → ℝ) := fun i => t i ^ 2
  have hsq : Continuous sq := continuous_pi fun i => (continuous_apply i).pow 2
  have hSqLens : sq lens = squaredLengths n x := by
    funext i
    simp [sq, lens, squaredLengths, hxy]
  have hImages : sq ⁻¹' (squaredLengths n '' V) ∈ 𝓝 lens :=
    hsq.continuousAt (by rwa [hSqLens])
  have hNonneg : {t : Fin (n + 1) → ℝ | ∀ i, 0 < t i} ∈ 𝓝 lens := by
    have hOpen : IsOpen {t : Fin (n + 1) → ℝ | ∀ i, 0 < t i} := by
      rw [show {t : Fin (n + 1) → ℝ | ∀ i, 0 < t i} =
        ⋂ i : Fin (n + 1), (fun t : Fin (n + 1) → ℝ => t i) ⁻¹' Ioi 0 by ext t; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
    exact hOpen.mem_nhds hlegs
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hImages hNonneg)
  refine ⟨y, K, ε, hyK, hK, hKF, hε, ?_⟩
  intro t ht hsum
  have ht' := hεsub ht
  obtain ⟨w, hw, hwq⟩ := ht'.1
  have hNorm (i : Fin (n + 1)) : ‖vacancyRestClose w i‖ = t i :=
    (sq_eq_sq₀ (norm_nonneg _) (ht'.2 i).le).mp (congrFun hwq i)
  refine ⟨vacancyRestClose w, ⟨⟨vacancyRestClose_sum w, ?_⟩, Metric.ball_subset_closedBall hw⟩, hNorm⟩
  change ∑ i, ‖vacancyRestClose w i‖ = 1
  simpa only [hNorm] using hsum

private def gridOffset {N : ℕ} (δ : ℝ) (a : Fin 6 → Fin N) (j : Fin 6) : ℝ :=
  (a j).val * (δ / N)

private def binLengthStep {n N : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ)
    (a : Fin 6 → Fin N) : Fin n → ℝ :=
  (∑ j : Fin 6, Pi.single (e j.castSucc) (gridOffset δ a j)) +
    Pi.single (e (Fin.last 6)) (-∑ j : Fin 6, gridOffset δ a j)

private theorem binLengthStep_sum {n N : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ)
    (a : Fin 6 → Fin N) : ∑ i, binLengthStep e δ a i = 0 := by
  simp only [binLengthStep, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Fintype.sum_pi_single']
  rw [Finset.sum_comm]
  simp

private theorem binLengthStep_apply {n N : ℕ} (e : Fin 7 ↪ Fin n) (δ : ℝ)
    (a : Fin 6 → Fin N) (j : Fin 6) :
    binLengthStep e δ a (e j.castSucc) = gridOffset δ a j := by
  have hLast : e j.castSucc ≠ e (Fin.last 6) :=
    e.injective.ne (Fin.castSucc_ne_last j)
  simp only [binLengthStep, Pi.add_apply, Finset.sum_apply, Pi.single_eq_of_ne hLast, add_zero]
  rw [Finset.sum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro k _ hkj
    exact Pi.single_eq_of_ne (e.injective.ne (fun h => hkj.symm (Fin.castSucc_injective _ h))) _
  · simp

private theorem binLengthStep_norm {n N : ℕ} (e : Fin 7 ↪ Fin n) {δ : ℝ}
    (hδ : 0 ≤ δ) (a : Fin 6 → Fin N) : ‖binLengthStep e δ a‖ ≤ 12 * δ := by
  have hStep (j : Fin 6) : ‖gridOffset δ a j‖ ≤ δ := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast (a j).pos
    have hnum : ((a j).val : ℝ) ≤ N := by exact_mod_cast (a j).isLt.le
    rw [gridOffset, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg hδ hN.le)]
    calc
      _ ≤ (N : ℝ) * (δ / N) := mul_le_mul_of_nonneg_right hnum (div_nonneg hδ hN.le)
      _ = δ := by field_simp
  have hSum : ∑ j : Fin 6, ‖gridOffset δ a j‖ ≤ 6 * δ := by
    exact (Finset.sum_le_sum fun j _ => hStep j).trans_eq (by norm_num [Finset.sum_const])
  have hSingle (i : Fin n) (t : ℝ) : ‖(Pi.single i t : Fin n → ℝ)‖ ≤ ‖t‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _) ).2
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ j : Fin 6, ‖gridOffset δ a j‖) + ∑ j : Fin 6, ‖gridOffset δ a j‖ := by
      apply add_le_add
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hSingle _ _)
      · exact (hSingle _ _).trans (by rw [norm_neg]; exact norm_sum_le _ _)
    _ ≤ 12 * δ := by linarith

/-- A six-coordinate grid can be confined to any supplied length
neighborhood in the unit-total slice. -/
theorem hard_length_grid_at {n : ℕ} {y : Shell (n + 1)} {K : Set (Shell (n + 1))}
    {ε : ℝ} (hε : 0 < ε) (hy : (∑ i, ‖y i‖) = 1) (e : Fin 7 ↪ Fin (n + 1))
    (hChart : ∀ t : Fin (n + 1) → ℝ, dist t (fun i => ‖y i‖) < ε →
      (∑ i, t i) = 1 → ∃ z ∈ K, ∀ i, ‖z i‖ = t i) :
    ∃ δ > 0, ∀ N > 0, ∃ centres : (Fin 6 → Fin N) → Shell (n + 1),
      (∀ a, centres a ∈ K) ∧
      (∀ a, dist (fun i => ‖centres a i‖) (fun i => ‖y i‖) < ε) ∧
      Pairwise (fun a b => ∃ j : Fin 6,
        δ / N ≤ dist ‖centres a (e j.castSucc)‖ ‖centres b (e j.castSucc)‖) := by
  let δ := ε / 24
  have hδ : 0 < δ := div_pos hε (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro N hN
  let t (a : Fin 6 → Fin N) := (fun i => ‖y i‖) + binLengthStep e δ a
  have hT (a : Fin 6 → Fin N) : dist (t a) (fun i => ‖y i‖) < ε := by
    rw [dist_eq_norm, show t a - (fun i => ‖y i‖) = binLengthStep e δ a by
      dsimp only [t]; abel]
    exact (binLengthStep_norm e hδ.le a).trans_lt (by dsimp [δ]; linarith)
  have hTsum (a : Fin 6 → Fin N) : ∑ i, t a i = 1 := by
    simp only [t, Pi.add_apply, Finset.sum_add_distrib, binLengthStep_sum, add_zero]
    exact hy
  choose centres hCentres hLengths using fun a => hChart (t a) (hT a) (hTsum a)
  refine ⟨centres, hCentres, ?_, ?_⟩
  · intro a
    rw [funext (hLengths a)]
    exact hT a
  intro a b hab
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := not_forall.mp (fun h => hab (funext h))
  refine ⟨j, ?_⟩
  rw [hLengths, hLengths]
  simp only [t, Pi.add_apply, binLengthStep_apply, Real.dist_eq, add_sub_add_left_eq_sub,
    gridOffset, ← sub_mul, abs_mul, abs_of_nonneg (div_nonneg hδ.le (Nat.cast_nonneg _))]
  conv_lhs => rw [← one_mul (δ / N)]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hδ.le (Nat.cast_nonneg _))
  rcases lt_or_gt_of_ne hj with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
    have hc : ((a j).val : ℝ) + 1 ≤ (b j).val := by exact_mod_cast h
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
    have hc : ((b j).val : ℝ) + 1 ≤ (a j).val := by exact_mod_cast h
    linarith

/-- At one fixed compact regular patch there are N^6 distinct normalized
shapes whose first six selected lengths form a grid of separation δ/N.
The seventh length compensates the total, and the centres stay in the
same patch for every N. -/
theorem hard_length_grid {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9)
    (F : Bands (n + 1)) (q : ℕ) :
    ∃ (K : Set (Shell (n + 1))) (e : Fin 7 ↪ Fin (n + 1)) (δ : ℝ),
      IsCompact K ∧ K ⊆ F.sets q ∧ 0 < δ ∧
      ∀ N > 0, ∃ centres : (Fin 6 → Fin N) → Shell (n + 1),
        (∀ a, centres a ∈ K) ∧
        Pairwise (fun a b => ∃ j : Fin 6,
          δ / N ≤ dist ‖centres a (e j.castSucc)‖ ‖centres b (e j.castSucc)‖) := by
  obtain ⟨y, K, ε, hy, hK, hKF, hε, hChart⟩ := hard_lengths_neighborhood hn F q
  have hN₇ : 7 ≤ n + 1 := by rcases hn with h | h <;> omega
  let e := Fin.castLEEmb hN₇
  obtain ⟨δ, hδ, hgrid⟩ :=
    hard_length_grid_at hε (F.subset q (hKF hy)).1.2 e hChart
  refine ⟨K, e, δ, hK, hKF, hδ, ?_⟩
  intro N hN
  obtain ⟨centres, hCentres, _, hSep⟩ := hgrid N hN
  exact ⟨centres, hCentres, hSep⟩

end QG.Scalar.Binding.PressureHardLengthCoordinates
