import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! Finite occupation counts for `sp:V:bose` and `sp:V:fillbin`. The upper bound uses the
box partition as in `sp:IV:coefficient` and `sp:III:gibbs`. The lower bound keeps the
actual prices of every mode within each supplied bin. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Binding

variable {ι : Type*} [Fintype ι]

/-- The price of the whole occupation tuple. -/
def occupationPrice (price : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i, price i * (k i : ℝ)

private def occupationBox (price : ι → ℝ) (W : ℝ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset (fun i => Finset.range (⌊W / price i⌋₊ + 1))

/-- Enumerate every affordable occupation tuple at positive prices. -/
def affordableOccupations (price : ι → ℝ) (W : ℝ) : Finset (ι → ℕ) := by
  classical
  exact (occupationBox price W).filter fun k => occupationPrice price k ≤ W

/-- The finite enumeration retains every configuration obeying the price cap. -/
theorem mem_affordableOccupations {price : ι → ℝ} {W : ℝ} {k : ι → ℕ}
    (hp : ∀ i, 0 < price i) :
    k ∈ affordableOccupations price W ↔ occupationPrice price k ≤ W := by
  classical
  rw [affordableOccupations, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [occupationBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  apply Nat.le_floor
  apply (le_div_iff₀ (hp i)).2
  rw [mul_comm]
  exact (Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (Nat.cast_nonneg _))
    (Finset.mem_univ i)).trans h

/-- Lower one-mode prices bound the true price on every occupation tuple. -/
theorem occupationPrice_mono {lo hi : ι → ℝ} (h : ∀ i, lo i ≤ hi i) (k : ι → ℕ) :
    occupationPrice lo k ≤ occupationPrice hi k :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg _)

/-- The enumeration at the cube minima contains the true affordable configurations. -/
theorem affordableOccupations_subset_of_price_le {lo hi : ι → ℝ} (hlo : ∀ i, 0 < lo i)
    (h : ∀ i, lo i ≤ hi i) (W : ℝ) :
    affordableOccupations hi W ⊆ affordableOccupations lo W := by
  intro k hk
  have hhi (i : ι) := (hlo i).trans_le (h i)
  exact (mem_affordableOccupations hlo).2 ((occupationPrice_mono h k).trans
    ((mem_affordableOccupations hhi).1 hk))

/-- The product of the single-mode Bose partition functions. -/
def bosonicPartition (price : ι → ℝ) (β : ℝ) : ℝ :=
  ∏ i, (1 - Real.exp (-(β * price i)))⁻¹

private theorem bosonicGeometric_lt_one {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    Real.exp (-(β * p)) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hp))

private theorem sum_occupationBox_le_partition {price : ι → ℝ} {β W : ℝ}
    (hp : ∀ i, 0 < price i) (hβ : 0 < β) :
    (∑ k ∈ occupationBox price W, Real.exp (-(β * occupationPrice price k))) ≤
      bosonicPartition price β := by
  classical
  unfold occupationBox bosonicPartition
  let t (i : ι) := Finset.range (⌊W / price i⌋₊ + 1)
  let x (i : ι) := Real.exp (-(β * price i))
  change (∑ k ∈ Fintype.piFinset t, Real.exp (-(β * occupationPrice price k))) ≤
    ∏ i, (1 - x i)⁻¹
  calc
    _ = ∑ k ∈ Fintype.piFinset t, ∏ i, x i ^ k i := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [occupationPrice, x, ← Real.exp_nat_mul, ← Real.exp_sum, ← Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∏ i, ∑ j ∈ t i, x i ^ j := (Finset.prod_univ_sum t (fun i j => x i ^ j)).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => ?_) ?_
      · exact pow_nonneg (Real.exp_nonneg _) _
      · intro i _
        have hs := hasSum_geometric_of_lt_one (Real.exp_nonneg _) (bosonicGeometric_lt_one hβ (hp i))
        exact (hs.summable.sum_le_tsum (t i) (fun j _ => pow_nonneg (Real.exp_nonneg _) j)).trans_eq
          hs.tsum_eq

/-- Exponential occupation counting at positive mode prices and inverse temperature. -/
theorem affordableOccupations_card_le {price : ι → ℝ} {β W : ℝ}
    (hp : ∀ i, 0 < price i) (hβ : 0 < β) :
    ((affordableOccupations price W).card : ℝ) ≤
      Real.exp (β * W) * bosonicPartition price β := by
  classical
  calc
    _ = ∑ _k ∈ affordableOccupations price W, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ affordableOccupations price W,
        Real.exp (β * W) * Real.exp (-(β * occupationPrice price k)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have h := (mem_affordableOccupations hp).1 hk
      linarith [mul_le_mul_of_nonneg_left h hβ.le]
    _ = Real.exp (β * W) * ∑ k ∈ affordableOccupations price W,
        Real.exp (-(β * occupationPrice price k)) := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (β * W) * ∑ k ∈ occupationBox price W,
        Real.exp (-(β * occupationPrice price k)) := by
      apply mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_occupationBox_le_partition hp hβ) (Real.exp_nonneg _)

/-- The logarithmic ceiling used in the Bose box argument. -/
theorem affordableOccupations_log_card_le {price : ι → ℝ} {β W : ℝ}
    (hp : ∀ i, 0 < price i) (hβ : 0 < β) (hW : 0 ≤ W) :
    Real.log ((affordableOccupations price W).card : ℝ) ≤
      β * W + ∑ i, -Real.log (1 - Real.exp (-(β * price i))) := by
  classical
  have hvac : (fun _ : ι => (0 : ℕ)) ∈ affordableOccupations price W :=
    (mem_affordableOccupations hp).2 (by simpa [occupationPrice] using hW)
  have hcard : 0 < ((affordableOccupations price W).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hvac⟩)
  have hden (i : ι) := sub_pos.mpr (bosonicGeometric_lt_one hβ (hp i))
  have hZ : 0 < bosonicPartition price β := Finset.prod_pos fun i _ => inv_pos.mpr (hden i)
  have h := Real.log_le_log hcard (affordableOccupations_card_le (W := W) hp hβ)
  rwa [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp, bosonicPartition,
    Real.log_prod (fun i _ => inv_ne_zero (hden i).ne'), Finset.sum_congr rfl
      (fun i _ => Real.log_inv (1 - Real.exp (-(β * price i))))] at h

section Bins

variable {J : Type*} [Fintype J] {Mode : J → Type*} [∀ j, Fintype (Mode j)]

private def groupedOccupationEmbedding (m : J → ℕ) :
    (∀ j, Sym (Mode j) (m j)) ↪ ((Σ j, Mode j) → ℕ) := by
  classical
  refine ⟨fun v i => (Sym.equivNatSumOfFintype (Mode i.1) (m i.1) (v i.1)).1 i.2, ?_⟩
  intro u v h
  funext j
  apply (Sym.equivNatSumOfFintype (Mode j) (m j)).injective
  apply Subtype.ext
  funext i
  exact congrFun h ⟨j, i⟩

/-- All disjoint-bin occupancies with the prescribed population in every bin. -/
def groupedFillingOccupations (m : J → ℕ) : Finset ((Σ j, Mode j) → ℕ) := by
  classical
  exact Finset.univ.map (groupedOccupationEmbedding (Mode := Mode) m)

/-- The construction gives precisely the requested bin totals. -/
theorem mem_groupedFillingOccupations {m : J → ℕ} {k : (Σ j, Mode j) → ℕ} :
    k ∈ groupedFillingOccupations m ↔ ∀ j, ∑ i : Mode j, k ⟨j, i⟩ = m j := by
  classical
  rw [groupedFillingOccupations, Finset.mem_map]
  constructor
  · rintro ⟨v, -, rfl⟩ j
    exact (Sym.equivNatSumOfFintype (Mode j) (m j) (v j)).2
  · intro h
    let v (j : J) := (Sym.equivNatSumOfFintype (Mode j) (m j)).symm
      ⟨fun i => k ⟨j, i⟩, h j⟩
    refine ⟨v, Finset.mem_univ _, ?_⟩
    funext i
    change (Sym.equivNatSumOfFintype (Mode i.1) (m i.1) (v i.1)).1 i.2 = k i
    simp [v]

/-- Stars and bars applied separately to every bin. -/
theorem groupedFilling_card (m : J → ℕ) :
    (groupedFillingOccupations (Mode := Mode) m).card =
      ∏ j, (Fintype.card (Mode j) + m j - 1).choose (m j) := by
  classical
  rw [groupedFillingOccupations, Finset.card_map, Finset.card_univ, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Sym.card_sym_eq_choose (m j)

/-- Both bin endpoints bound the price of each whole tuple in the filling. -/
theorem groupedFilling_price_bounds {m : J → ℕ} {k : (Σ j, Mode j) → ℕ}
    (hk : k ∈ groupedFillingOccupations m) {price : (Σ j, Mode j) → ℝ} {lo hi : J → ℝ}
    (hlo : ∀ j i, lo j ≤ price ⟨j, i⟩) (hhi : ∀ j i, price ⟨j, i⟩ ≤ hi j) :
    (∑ j, lo j * (m j : ℝ)) ≤ occupationPrice price k ∧
      occupationPrice price k ≤ ∑ j, hi j * (m j : ℝ) := by
  classical
  have htotal := mem_groupedFillingOccupations.1 hk
  have hcast (j : J) : ∑ i : Mode j, (k ⟨j, i⟩ : ℝ) = (m j : ℝ) := by
    exact_mod_cast htotal j
  unfold occupationPrice
  rw [Fintype.sum_sigma]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [← hcast j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo j i) (Nat.cast_nonneg _)
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [← hcast j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi j i) (Nat.cast_nonneg _)

/-- The upper price guard certifies affordability on the entire filling. -/
theorem groupedFilling_subset_affordable {m : J → ℕ} {price : (Σ j, Mode j) → ℝ} {hi : J → ℝ}
    {W : ℝ} (hp : ∀ i, 0 < price i) (hhi : ∀ j i, price ⟨j, i⟩ ≤ hi j)
    (hGuard : ∑ j, hi j * (m j : ℝ) ≤ W) :
    groupedFillingOccupations m ⊆ affordableOccupations price W := by
  intro k hk
  apply (mem_affordableOccupations hp).2
  exact ((groupedFilling_price_bounds hk (lo := fun _ => 0)
    (fun j i => (hp ⟨j, i⟩).le) hhi).2).trans hGuard

/-- The exact sum at the upper price endpoint certifies a constructive lower count. -/
theorem groupedFilling_lowerCount {m : J → ℕ} {price : (Σ j, Mode j) → ℝ} {hi : J → ℝ} {W : ℝ}
    (hp : ∀ i, 0 < price i) (hhi : ∀ j i, price ⟨j, i⟩ ≤ hi j)
    (hGuard : ∑ j, hi j * (m j : ℝ) ≤ W) :
    (∏ j, (Fintype.card (Mode j) + m j - 1).choose (m j)) ≤ (affordableOccupations price W).card := by
  rw [← groupedFilling_card m]
  exact Finset.card_le_card (groupedFilling_subset_affordable hp hhi hGuard)

/-- Round the prescribed mean occupation down to a bin population. -/
def roundedBinPopulation (mean : J → ℝ) (j : J) : ℕ :=
  ⌊(Fintype.card (Mode j) : ℝ) * mean j⌋₊

/-- Rounding down preserves a budget at nonnegative upper bin prices. -/
theorem roundedBinPopulation_price_le (mean hi : J → ℝ)
    (hMean : ∀ j, 0 ≤ mean j) (hHi : ∀ j, 0 ≤ hi j) :
    (∑ j, hi j * (roundedBinPopulation (Mode := Mode) mean j : ℝ)) ≤
      ∑ j, hi j * ((Fintype.card (Mode j) : ℝ) * mean j) := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hHi j)
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hMean j))

end Bins

end QG.Scalar.Binding
