import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Scalar.Fields.Occupation.FockSector
import Mathlib.Algebra.Order.Floor.Semiring

/-! The hard filling charge and its finite spectral mesh on the canonical Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexOrder
open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Binding.PrivateMesh

variable {c : Constants} {b : Radius} {n : ℕ}

/-- The hard charge of the filling energy. Other frequency bands contribute zero. -/
def price (p : Body.Calibration b) (c : Constants) (a : ℝ) (k : Shell n) : ℝ :=
  Body.charge p true (a * Body.bandSum c k (Body.filling a))

/-- The same measurable, permutation-invariant symbol is used on every spin component. -/
def observable (p : Body.Calibration b) (c : Constants) (a : ℝ) :
    QG.Boson.ShellObservable ℝ where
  value _ := price p c a
  measurable n := by
    unfold price Body.charge
    have hfill := RowTablePrice.measurable_bandSum c (n := n) (I := Body.filling a)
      measurableSet_Icc
    exact measurable_const.mul ((measurable_const.mul hfill).pow_const (3 / 8 : ℝ))
  perm n τ k := by
    have hsum : Body.bandSum c (k ∘ τ) (Body.filling a) = Body.bandSum c k (Body.filling a) :=
      Equiv.sum_comp τ (fun i =>
        if frequency c (k i) ∈ Body.filling a then frequency c (k i) else 0)
    simp only [price, hsum]

/-- The physical spectral resolution at scale `a`. -/
def spectrum (p : Body.Calibration b) (x : Realized c) (a : ℝ) : Spectrum x.H :=
  (observable p c a).spectral (RowTableSpectrum.sectors x)

/-- Every measurable spectral projection multiplies the canonical shell wave by its indicator. -/
theorem wave_event (p : Body.Calibration b) (x : Realized c) (a : ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n ((spectrum p x a).P U v) k =
      if price p c a k ∈ U then x.F.wave n v k else 0 :=
  (observable p c a).spectral_event (RowTableSpectrum.sectors x) U hU n v

/-- The exterior index and the indices of the mesh on the closed finite interval.
The final in-band cell is a singleton when its left endpoint equals the upper endpoint. -/
abbrev MeshIndex (a : ℝ) := Option (Fin (⌊4 * a * Real.exp a⌋₊ + 1))

def cell (a : ℝ) : MeshIndex a → Set ℝ
  | none => (Set.Icc 0 (4 * a))ᶜ
  | some j => Set.Icc 0 (4 * a) ∩
      (fun s : ℝ => s * Real.exp a) ⁻¹' Set.Ico (j.val : ℝ) ((j.val : ℝ) + 1)

theorem cell_measurable (a : ℝ) (i : MeshIndex a) : MeasurableSet (cell a i) := by
  cases i with
  | none => exact measurableSet_Icc.compl
  | some j => exact measurableSet_Icc.inter (measurableSet_Ico.preimage
      (measurable_id.mul_const (Real.exp a)))

theorem card_meshIndex (a : ℝ) :
    Fintype.card (MeshIndex a) ≤ ⌈4 * a * Real.exp a⌉₊ + 2 := by
  simpa only [Fintype.card_option, Fintype.card_fin, Nat.add_assoc] using
    Nat.add_le_add_right (Nat.floor_le_ceil (4 * a * Real.exp a)) 2

/-- Every real number belongs to exactly one cell, including both endpoints of the band. -/
theorem existsUnique_cell (a s : ℝ) : ∃! i : MeshIndex a, s ∈ cell a i := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) (4 * a)
  · have hs₀ : 0 ≤ s * Real.exp a := mul_nonneg hs.1 (Real.exp_nonneg a)
    have hscaled : s * Real.exp a ≤ 4 * a * Real.exp a :=
      mul_le_mul_of_nonneg_right hs.2 (Real.exp_nonneg a)
    let j : Fin (⌊4 * a * Real.exp a⌋₊ + 1) :=
      ⟨⌊s * Real.exp a⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hscaled)⟩
    refine ⟨some j, ⟨hs, Nat.floor_le hs₀, Nat.lt_floor_add_one _⟩, ?_⟩
    rintro (_ | i) hi
    · exact (hi hs).elim
    · exact congrArg some (Fin.ext (Nat.floor_eq_on_Ico i.val _ hi.2).symm)
  · refine ⟨none, hs, ?_⟩
    rintro (_ | i) hi
    · rfl
    · exact (hs hi.1).elim

theorem cell_nonempty {a : ℝ} (ha : 0 < a) (i : MeshIndex a) : (cell a i).Nonempty := by
  cases i with
  | none =>
      refine ⟨-1, fun hs => ?_⟩
      linarith [hs.1]
  | some j =>
      let s : ℝ := (j.val : ℝ) / Real.exp a
      have he : 0 < Real.exp a := Real.exp_pos a
      have hscaled : s * Real.exp a = j.val := div_mul_cancel₀ _ he.ne'
      have htop : (j.val : ℝ) ≤ 4 * a * Real.exp a :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le (by positivity))
      refine ⟨s, ⟨⟨div_nonneg (Nat.cast_nonneg _) he.le, (div_le_iff₀ he).mpr htop⟩, ?_⟩⟩
      change (j.val : ℝ) ≤ s * Real.exp a ∧ s * Real.exp a < (j.val : ℝ) + 1
      rw [hscaled]
      exact ⟨le_rfl, lt_add_one _⟩

/-- The diameter of any cell inside the band is bounded by one mesh step. -/
theorem cell_width (a : ℝ) (j : Fin (⌊4 * a * Real.exp a⌋₊ + 1)) {s t : ℝ}
    (hs : s ∈ cell a (some j)) (ht : t ∈ cell a (some j)) :
    |s - t| ≤ Real.exp (-a) := by
  have hs' : (j.val : ℝ) ≤ s * Real.exp a ∧ s * Real.exp a < (j.val : ℝ) + 1 := hs.2
  have ht' : (j.val : ℝ) ≤ t * Real.exp a ∧ t * Real.exp a < (j.val : ℝ) + 1 := ht.2
  rw [Real.exp_neg, ← one_div]
  apply (le_div_iff₀ (Real.exp_pos a)).mpr
  calc
    _ = |s * Real.exp a - t * Real.exp a| := by
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos a)]
    _ ≤ 1 := abs_le.mpr ⟨by linarith [hs'.1, ht'.2], by linarith [hs'.2, ht'.1]⟩

/-- The bounded projector associated to one mesh cell. -/
def projection (p : Body.Calibration b) (x : Realized c) (a : ℝ) (i : MeshIndex a) :
    Op x.H :=
  (spectrum p x a).P (cell a i)

theorem projection_wave (p : Body.Calibration b) (x : Realized c) (a : ℝ)
    (i : MeshIndex a) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (projection p x a i v) k =
      if price p c a k ∈ cell a i then x.F.wave n v k else 0 :=
  wave_event p x a (cell_measurable a i) n v

theorem projection_isProjection (p : Body.Calibration b) (x : Realized c) (a : ℝ)
    (i : MeshIndex a) : Body.project (projection p x a i) := by
  refine ⟨(spectrum p x a).symm _ (cell_measurable a i), ?_⟩
  simpa only [Set.inter_self, projection] using
    ((spectrum p x a).inter _ _ (cell_measurable a i) (cell_measurable a i)).symm

theorem projection_nonneg (p : Body.Calibration b) (x : Realized c) (a : ℝ)
    (i : MeshIndex a) : 0 ≤ projection p x a i := by
  have hi := projection_isProjection p x a i
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  exact (ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint
    (show IsIdempotentElem (projection p x a i) from hi.2)).mpr hi.1

theorem sum_projection (p : Body.Calibration b) (x : Realized c) (a : ℝ) :
    (∑ i, projection p x a i) = 1 := by
  ext v
  rw [sum_apply, one_apply_eq_self]
  let S := RowTableSpectrum.sectors x
  apply S.ext
  intro n
  have hw : ∀ᵐ k ∂volume, ∀ i : MeshIndex a,
      x.F.wave n (projection p x a i v) k =
        if price p c a k ∈ cell a i then x.F.wave n v k else 0 :=
    ae_all_iff.mpr fun i => projection_wave p x a i n v
  filter_upwards [QG.Scalar.Fields.wave_sum S Finset.univ (fun i => projection p x a i v) n,
    hw] with k hsum hproj
  rw [hsum, Finset.sum_apply]
  obtain ⟨i, hi, hunique⟩ := existsUnique_cell a (price p c a k)
  rw [Finset.sum_eq_single i]
  · simpa only [S, RowTableSpectrum.sectors, ite_eq_left hi] using hproj i
  · intro j _ hj
    have hnot : price p c a k ∉ cell a j := fun hm => hj (hunique j hm)
    simpa only [S, RowTableSpectrum.sectors, ite_eq_right hnot] using hproj j
  · simp

end QG.Scalar.Binding.PrivateMesh
