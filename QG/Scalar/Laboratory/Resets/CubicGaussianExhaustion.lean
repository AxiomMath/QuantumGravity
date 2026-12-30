import QG.Scalar.Laboratory.Resets.CubicGaussianFinite
import QG.Boson.Gaussian.Product
import QG.Boson.Gaussian.Tails

/-! The cubic Wick prefixes converge in L² of the countable standard Gaussian product. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Boson QG.Boson.Gaussian

open private sum_extend sum_extend₂ from QG.Boson.Gaussian.Tails

/-- The Wick cubic of the restriction to the first `n` Gaussian modes. -/
def wickCubicPrefix (B : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : (Fin n → ℝ) → ℝ :=
  wickCubic (fun i j k => B i.val j.val k.val)

/-- All cubic prefixes are vectors on the same countable product Gaussian space. -/
def wickCubicVector (B : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : Lp ℝ 2 law :=
  ((wickCubic_memLp (fun i j k : Fin n => B i.val j.val k.val)).comp_measurePreserving
    (preserving n)).toLp _

theorem wickCubicVector_ae (B : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    ⇑(wickCubicVector B n) =ᵐ[law] wickCubicPrefix B n ∘ coords n := MemLp.coeFn_toLp _

private theorem cubic_norm_ae {n : ℕ} (v : Lp ℝ 2 law) {p : (Fin n → ℝ) → ℝ}
    (hp : Measurable p) (hv : ⇑v =ᵐ[law] p ∘ coords n) :
    ‖v‖ ^ 2 = ∫ x, p x ^ 2 ∂gaussLaw 0 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_coords (f := fun x => p x ^ 2) (hp.pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae (hv.mono fun x hx => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
  rfl

private def cubicSum (f : ℕ × ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f (i.val, j.val, k.val)

private theorem cubicSum_eq (f : ℕ × ℕ × ℕ → ℝ) (n : ℕ) :
    cubicSum f n = ∑ u ∈ (Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n)), f u := by
  rw [cubicSum, Finset.sum_product]
  simp_rw [Finset.sum_product]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.range n, f (i.val, j.val, k) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Fin.sum_univ_eq_sum_range (fun k => f (i.val, j.val, k)) n
    _ = ∑ i : Fin n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f (i.val, j, k) :=
      Finset.sum_congr rfl fun i _ =>
        Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range n, f (i.val, j, k)) n
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f (i, j, k)) n

private theorem tendsto_cube_ranges :
    Tendsto (fun n : ℕ => (Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · intro m n h
    exact Finset.product_subset_product (Finset.range_mono h)
      (Finset.product_subset_product (Finset.range_mono h) (Finset.range_mono h))
  · intro s
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range (s.image Prod.fst)
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (s.image fun u => u.2.1)
    obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range (s.image fun u => u.2.2)
    refine ⟨max m (max n k), fun u hu => Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.range_mono (le_max_left m _) (hm (Finset.mem_image_of_mem _ hu))
    · exact Finset.range_mono ((le_max_left n k).trans (le_max_right m _))
        (hn (Finset.mem_image_of_mem _ hu))
    · exact Finset.range_mono ((le_max_right n k).trans (le_max_right m _))
        (hk (Finset.mem_image_of_mem _ hu))

private theorem cubicSum_tendsto (f : ℕ × ℕ × ℕ → ℝ) (hf : Summable f) :
    Tendsto (cubicSum f) atTop (𝓝 (∑' u, f u)) := by
  have h := hf.hasSum.comp tendsto_cube_ranges
  change Tendsto (fun n => ∑ u ∈ (Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n)), f u)
    atTop _ at h
  simpa only [← cubicSum_eq] using h

private theorem sum_clip₃ {m n : ℕ} (h : m ≤ n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, if i.val < m ∧ j.val < m ∧ k.val < m then f i j k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k) := by
  calc
    _ = ∑ i, ∑ j, if i.val < m ∧ j.val < m then
          (∑ k : Fin n, if k.val < m then f i j k else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]
    _ = _ := by simp_rw [sum_extend h, sum_extend₂ h]

private theorem sum_tail₃ {m n : ℕ} (h : m ≤ n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, if i.val < m ∧ j.val < m ∧ k.val < m then 0 else f i j k) =
      (∑ i, ∑ j, ∑ k, f i j k) -
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k) := by
  rw [← sum_clip₃ h]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all

private def cubicTail (B : ℕ → ℕ → ℕ → ℝ) (m : ℕ) {n : ℕ}
    (i j k : Fin n) : ℝ :=
  if i.val < m ∧ j.val < m ∧ k.val < m then 0 else B i.val j.val k.val

private theorem cubicTail_symm (B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B) (m n : ℕ) :
    CubicSymmetric (cubicTail B m (n := n)) := by
  constructor
  · intro i j k
    simp only [cubicTail, hs.1 i.val j.val k.val,
      show (j.val < m ∧ i.val < m ∧ k.val < m) ↔ (i.val < m ∧ j.val < m ∧ k.val < m) by tauto]
  · intro i j k
    simp only [cubicTail, hs.2 i.val j.val k.val,
      show (i.val < m ∧ k.val < m ∧ j.val < m) ↔ (i.val < m ∧ j.val < m ∧ k.val < m) by tauto]

private theorem cubicEntry_initial {m n : ℕ} (h : m ≤ n) (i j k : Fin m) (x : Fin n → ℝ) :
    wickCubicEntry i j k (initial h x) =
      wickCubicEntry (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k) x := by
  simp [wickCubicEntry, initial]

private theorem wickCubicPrefix_sub (B : ℕ → ℕ → ℕ → ℝ) {m n : ℕ} (h : m ≤ n)
    (x : Fin n → ℝ) :
    wickCubicPrefix B n x - wickCubicPrefix B m (initial h x) = wickCubic (cubicTail B m) x := by
  unfold wickCubicPrefix wickCubic
  simp only [cubicEntry_initial]
  have he := sum_tail₃ h (fun i j k => B i.val j.val k.val * wickCubicEntry i j k x)
  simp only [Fin.val_castLE] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all [cubicTail]

/-- The finite squared norm is six times the ordered cubic coefficient mass of the prefix. -/
theorem wickCubicVector_norm_sq (B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B) (n : ℕ) :
    ‖wickCubicVector B n‖ ^ 2 = 6 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, B i.val j.val k.val ^ 2) := by
  rw [cubic_norm_ae _ (wickCubic_measurable _) (wickCubicVector_ae B n)]
  exact wickCubic_sq _ ⟨fun i j k => hs.1 i.val j.val k.val, fun i j k => hs.2 i.val j.val k.val⟩

/-- On the common Gaussian space the squared distance equals the finite-law
moment after restricting the smaller polynomial to its own coordinates. -/
theorem wickCubicVector_sub_norm_sq_eq_integral (B : ℕ → ℕ → ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ‖wickCubicVector B n - wickCubicVector B m‖ ^ 2 =
      ∫ x, (wickCubicPrefix B n x - wickCubicPrefix B m (initial h x)) ^ 2 ∂gaussLaw 0 := by
  have hm := (wickCubic_measurable (fun i j k : Fin n => B i.val j.val k.val)).sub
    ((wickCubic_measurable (fun i j k : Fin m => B i.val j.val k.val)).comp
      (initial_preserving h).measurable)
  have hae : ⇑(wickCubicVector B n - wickCubicVector B m) =ᵐ[law]
      (fun x => wickCubicPrefix B n x - wickCubicPrefix B m (initial h x)) ∘ coords n := by
    filter_upwards [Lp.coeFn_sub (wickCubicVector B n) (wickCubicVector B m),
      wickCubicVector_ae B n, wickCubicVector_ae B m] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2]
    rfl
  exact cubic_norm_ae _ hm hae

/-- The exact squared distance of two nested cubic prefixes is six times
the squared mass of the discarded ordered coefficients. -/
theorem wickCubicVector_sub_norm_sq (B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B)
    {m n : ℕ} (h : m ≤ n) :
    ‖wickCubicVector B n - wickCubicVector B m‖ ^ 2 =
      6 * ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, B i.val j.val k.val ^ 2) -
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, B i.val j.val k.val ^ 2)) := by
  rw [wickCubicVector_sub_norm_sq_eq_integral B h]
  simp_rw [wickCubicPrefix_sub B h]
  rw [wickCubic_sq _ (cubicTail_symm B hs m n)]
  simp only [cubicTail, apply_ite (fun z : ℝ => z ^ 2), zero_pow (by decide : 2 ≠ 0),
    sum_tail₃ h, Fin.val_castLE]

/-- The actual cubic Wick prefixes converge in the common standard Gaussian
L² space. Their limit has squared norm six times the full ordered coefficient mass. -/
theorem wickCubicVector_limit (B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B)
    (hB : Summable (fun u : ℕ × ℕ × ℕ => B u.1 u.2.1 u.2.2 ^ 2)) :
    ∃ w : Lp ℝ 2 law, Tendsto (wickCubicVector B) atTop (𝓝 w) ∧
      ‖w‖ ^ 2 = 6 * (∑' u : ℕ × ℕ × ℕ, B u.1 u.2.1 u.2.2 ^ 2) := by
  have hmass := (cubicSum_tendsto _ hB).const_mul 6
  have hc : CauchySeq (wickCubicVector B) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmass (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
      wickCubicVector_sub_norm_sq B hs hn]
    have hlow := hN N le_rfl
    have hhigh := hN n hn
    rw [Real.dist_eq] at hlow hhigh
    change 6 * (cubicSum (fun i => B i.1 i.2.1 i.2.2 ^ 2) n -
      cubicSum (fun i => B i.1 i.2.1 i.2.2 ^ 2) N) < ε ^ 2
    linarith [(abs_lt.mp hlow).1, (abs_lt.mp hhigh).2]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, hw, tendsto_nhds_unique (hw.norm.pow 2) ?_⟩
  exact hmass.congr fun n => (wickCubicVector_norm_sq B hs n).symm

/-- The mixed inner product of two finite prefixes on the common Gaussian space. -/
theorem wickCubicVector_inner (A B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B) (n : ℕ) :
    ⟪wickCubicVector A n, wickCubicVector B n⟫_ℝ =
      6 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i.val j.val k.val * B i.val j.val k.val) := by
  calc
    _ = ∫ x, wickCubicPrefix A n x * wickCubicPrefix B n x ∂gaussLaw 0 := by
      have hm : Measurable (fun x => wickCubicPrefix A n x * wickCubicPrefix B n x) :=
        (wickCubic_measurable _).mul (wickCubic_measurable _)
      rw [L2.inner_def, ← integral_coords hm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [wickCubicVector_ae A n, wickCubicVector_ae B n] with x hx hy
      simp only [hx, hy, Function.comp_apply, RCLike.inner_apply, RCLike.conj_to_real]
      exact mul_comm _ _
    _ = _ := wickCubic_inner _ _ ⟨fun i j k => hs.1 i.val j.val k.val,
      fun i j k => hs.2 i.val j.val k.val⟩

/-- The Gaussian cubic map scales coefficient inner products by six in
the countable limit. Both limits use the same countable standard Gaussian law. -/
theorem wickCubicVector_limit_inner (A B : ℕ → ℕ → ℕ → ℝ) (hs : CubicSymmetric B)
    (hA : Summable (fun u : ℕ × ℕ × ℕ => A u.1 u.2.1 u.2.2 ^ 2))
    (hB : Summable (fun u : ℕ × ℕ × ℕ => B u.1 u.2.1 u.2.2 ^ 2))
    {u v : Lp ℝ 2 law}
    (hu : Tendsto (wickCubicVector A) atTop (𝓝 u))
    (hv : Tendsto (wickCubicVector B) atTop (𝓝 v)) :
    ⟪u, v⟫_ℝ = 6 * (∑' i : ℕ × ℕ × ℕ, A i.1 i.2.1 i.2.2 * B i.1 i.2.1 i.2.2) := by
  let f (i : ℕ × ℕ × ℕ) := A i.1 i.2.1 i.2.2 * B i.1 i.2.1 i.2.2
  have hf : Summable f := (hA.add hB).of_norm_bounded fun i => by
    let a := A i.1 i.2.1 i.2.2
    let b := B i.1 i.2.1 i.2.2
    change ‖a * b‖ ≤ a ^ 2 + b ^ 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have h := (cubicSum_tendsto f hf).const_mul 6
  exact tendsto_nhds_unique (hu.inner hv) (h.congr fun n => (wickCubicVector_inner A B hs n).symm)

end QG.Scalar.Laboratory
