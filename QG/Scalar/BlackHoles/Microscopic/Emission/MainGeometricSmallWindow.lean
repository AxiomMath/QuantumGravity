import QG.Scalar.BlackHoles.Binding.Pressure.GeometricRanks
import QG.Scalar.BlackHoles.Evaporation.Observations.FactorialMoments
import QG.Scalar.BlackHoles.Records.Memory.PeakConcentration

/-! The full independent geometric last block and its uniform small-window estimate. -/

noncomputable section

open Set QG.Scalar.Binding QG.Scalar.Evaporation QG.Scalar.Records
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic.MainGeometricSmallWindow

/-- Survival parameter of a geometric occupation of mean μ. -/
def meanParameter (μ : ℝ) : ℝ := μ / (1 + μ)

private theorem meanParameter_mem {μ : ℝ} (hμ : 0 ≤ μ) : meanParameter μ ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hμ (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem one_sub_meanParameter {μ : ℝ} (hμ : 0 ≤ μ) :
    1 - meanParameter μ = 1 / (1 + μ) := by
  unfold meanParameter
  field_simp
  ring

/-- The specified parameter has the exact first moment μ for the literal geometric law. -/
theorem hasSum_geometric_mean {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (fun k : ℕ => (k : ℝ) * geometricOccupationWeight (meanParameter μ) k) μ := by
  have h := meanParameter_mem hμ
  have hm : meanParameter μ / (1 - meanParameter μ) = μ := by
    rw [one_sub_meanParameter hμ]
    unfold meanParameter
    field_simp
  simpa [hm] using geometricOccupation_factorial_moment h.1 h.2 1

/-- Mass at a full vector of independent occupations of common mean μ. -/
abbrev blockWeight {n : ℕ} (μ : ℝ) (x : Fin n → ℕ) : ℝ :=
  geometricProductWeight (fun _ => meanParameter μ) x

/-- The product law is normalized on the full count alphabet. -/
theorem hasSum_blockWeight {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (blockWeight (n := n) μ) 1 :=
  hasSum_geometricProductWeight (fun _ => meanParameter_mem hμ)

/-- Probability of an event under the full independent geometric product. -/
def blockProbability {n : ℕ} (μ : ℝ) (event : (Fin n → ℕ) → Prop) : ℝ :=
  ∑' x, if event x then blockWeight μ x else 0

/-- One common lower bound for both the zero and one probabilities on the mean band. -/
def weightFloor (μlo μhi : ℝ) : ℝ := (μlo / (1 + μlo)) / (1 + μhi)

/-- The atom bound prefactor determined by the positive compact band of means. -/
def atomConstant (μlo μhi : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (weightFloor μlo μhi / Real.pi ^ 2)) / (2 * Real.pi)

private theorem weightFloor_pos {μlo μhi : ℝ} (hlo : 0 < μlo) (hhi : μlo ≤ μhi) :
    0 < weightFloor μlo μhi := by
  have : 0 < μhi := hlo.trans_le hhi
  unfold weightFloor
  positivity

private theorem geometric_zero_one_ge {μlo μhi μ : ℝ} (hlo : 0 < μlo)
    (hμ : μ ∈ Icc μlo μhi) :
    weightFloor μlo μhi ≤ geometricOccupationWeight (meanParameter μ) 0 ∧
      weightFloor μlo μhi ≤ geometricOccupationWeight (meanParameter μ) 1 := by
  have hμ₀ := hlo.le.trans hμ.1
  have hμhi := hμ₀.trans hμ.2
  have hq := meanParameter_mem hμ₀
  have hbase : 1 / (1 + μhi) ≤ 1 - meanParameter μ := by
    rw [one_sub_meanParameter hμ₀]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hμ.2])
  have hqlo : meanParameter μlo ≤ meanParameter μ := by
    have hanti : 1 / (1 + μ) ≤ 1 / (1 + μlo) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hμ.1])
    rw [← one_sub_meanParameter hμ₀, ← one_sub_meanParameter hlo.le] at hanti
    linarith only [hanti]
  have hfloor : weightFloor μlo μhi ≤ meanParameter μ * (1 - meanParameter μ) := by
    calc
      _ = meanParameter μlo * (1 / (1 + μhi)) := by simp [weightFloor, meanParameter, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul hqlo hbase (by positivity) hq.1
  constructor
  · simp only [geometricOccupationWeight, pow_zero, mul_one]
    exact hfloor.trans (mul_le_of_le_one_left (sub_nonneg.mpr hq.2.le) hq.2.le)
  · simpa only [geometricOccupationWeight, pow_one, mul_comm] using hfloor

/-- Lift the existing finite-window bound to the full product by putting each
finite test set of count vectors inside a large finite rectangle. -/
private theorem countable_window_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ → ℝ)
    (hp : ∀ i k, 0 ≤ p i k) (hprob : ∀ i, HasSum (p i) 1)
    {a c r v : ℝ} (ha : 0 < a) (h₀ : ∀ i, a ≤ p i 0) (h₁ : ∀ i, a ≤ p i 1)
    (hc : 0 < c) (hr : 0 ≤ r) :
    (∑' x : Fin n → ℕ, if |v + c * (∑ i, (x i : ℝ))| ≤ r then ∏ i, p i (x i) else 0) ≤
      (2 * r / c + 1) * (Real.sqrt (Real.pi / ((n : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi)) := by
  let f (x : Fin n → ℕ) := if |v + c * (∑ i, (x i : ℝ))| ≤ r then ∏ i, p i (x i) else 0
  have hf (x : Fin n → ℕ) : 0 ≤ f x := by
    dsimp only [f]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hp i (x i)
    · exact le_rfl
  apply Real.tsum_le_of_sum_le hf
  intro A
  let K := A.sup fun x => Finset.univ.sup x
  let e : (Fin n → Fin (K + 2)) ↪ (Fin n → ℕ) :=
    ⟨fun x i => (x i).val, fun x y h => funext fun i => Fin.ext (congrFun h i)⟩
  have hsub : A ⊆ Finset.univ.map e := by
    intro x hx
    have hxK (i : Fin n) : x i ≤ K :=
      (Finset.le_sup (f := x) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun y => Finset.univ.sup y) hx)
    let y : Fin n → Fin (K + 2) := fun i => ⟨x i, (hxK i).trans_lt (by omega)⟩
    exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩
  let q (i : Fin n) (k : Fin (K + 2)) := p i k.val
  have hsum (i : Fin n) : ∑ k, q i k ≤ 1 := by
    change (∑ k : Fin (K + 2), p i k.val) ≤ 1
    rw [Fin.sum_univ_eq_sum_range, ← (hprob i).tsum_eq]
    exact (hprob i).summable.sum_le_tsum _ (fun k _ => hp i k)
  calc
    _ ≤ ∑ x ∈ Finset.univ.map e, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
    _ = ∑ y, f (e y) := Finset.sum_map _ _ _
    _ ≤ _ := occupationProduct_window_le hn q (fun i k => hp i k.val) hsum ha
      (fun i => h₀ i) (fun i => h₁ i) hc hr

/-- The full, identically distributed geometric product has the specified
window bound, uniform in the center and the positive mean band. -/
theorem block_centered_window_le {n : ℕ} (hn : 0 < n) {μlo μhi μ : ℝ} (hlo : 0 < μlo)
    (hμ : μ ∈ Icc μlo μhi) {c r v : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    blockProbability (n := n) μ (fun x => |v + c * (∑ i, (x i : ℝ))| ≤ r) ≤
      (2 * r / c + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ)) := by
  let a := weightFloor μlo μhi
  have ha : 0 < a := weightFloor_pos hlo (hμ.1.trans hμ.2)
  have hq := meanParameter_mem (hlo.le.trans hμ.1)
  have hweight := geometric_zero_one_ge hlo hμ
  have h := countable_window_le hn (fun _ => geometricOccupationWeight (meanParameter μ))
    (fun _ k => mul_nonneg (sub_nonneg.mpr hq.2.le) (pow_nonneg hq.1 k))
    (fun _ => hasSum_geometricOccupationWeight hq.1 hq.2) ha (fun _ => hweight.1)
    (fun _ => hweight.2) hc hr (v := v)
  have hfactor : Real.sqrt (Real.pi / ((n : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi) =
      atomConstant μlo μhi / Real.sqrt (n : ℝ) := by
    rw [show Real.pi / ((n : ℝ) * a / Real.pi ^ 2) =
      (Real.pi / (a / Real.pi ^ 2)) / (n : ℝ) by ring, Real.sqrt_div (by positivity)]
    change _ = (Real.sqrt (Real.pi / (a / Real.pi ^ 2)) / (2 * Real.pi)) / Real.sqrt (n : ℝ)
    ring
  rw [hfactor] at h
  exact h

/-- Every atom of the sum of `n` independent identical geometric counts. -/
theorem block_atom_le {n : ℕ} (hn : 0 < n) {μlo μhi μ : ℝ} (hlo : 0 < μlo)
    (hμ : μ ∈ Icc μlo μhi) (m : ℕ) :
    blockProbability (n := n) μ (fun x => (∑ i, x i) = m) ≤
      atomConstant μlo μhi / Real.sqrt (n : ℝ) := by
  have h := block_centered_window_le (v := -(m : ℝ)) (r := 0) (c := 1) hn hlo hμ zero_lt_one le_rfl
  have he : (fun x : Fin n → ℕ => |-(m : ℝ) + (1 : ℝ) * (∑ i, (x i : ℝ))| ≤ 0) =
      (fun x => (∑ i, x i) = m) := by
    funext x
    apply propext
    rw [one_mul, ← Nat.cast_sum]
    constructor
    · intro hx
      have hu := (le_abs_self _).trans hx
      have hl := (neg_le_abs _).trans hx
      have hcast : ((∑ i, x i : ℕ) : ℝ) = (m : ℝ) := by linarith only [hu, hl]
      exact_mod_cast hcast
    · intro hx
      simp [hx]
  rw [he] at h
  simpa only [mul_zero, zero_div, zero_add, one_mul] using h

/-- Uniform bound for an arbitrary closed real interval after an affine map.
The width factor uses only the positive lower bound on the absolute slope. -/
theorem block_affine_interval_le {n : ℕ} (hn : 0 < n) {μlo μhi μ : ℝ} (hlo : 0 < μlo)
    (hμ : μ ∈ Icc μlo μhi) {slopeMin slope offset left right : ℝ}
    (hmin : 0 < slopeMin) (hslope : slopeMin ≤ |slope|) (hinterval : left ≤ right) :
    blockProbability (n := n) μ (fun x => offset + slope * (∑ i, (x i : ℝ)) ∈ Icc left right) ≤
      ((right - left) / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ)) := by
  let r := (right - left) / 2
  let v := offset - (left + right) / 2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hinterval) (by norm_num)
  have hpos : 0 < |slope| := hmin.trans_le hslope
  have he : (fun x : Fin n → ℕ => offset + slope * (∑ i, (x i : ℝ)) ∈ Icc left right) =
      (fun x => |v + slope * (∑ i, (x i : ℝ))| ≤ r) := by
    funext x
    apply propext
    rw [mem_Icc, abs_le]
    dsimp only [r, v]
    constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hw : blockProbability (n := n) μ (fun x => |v + slope * (∑ i, (x i : ℝ))| ≤ r) ≤
      (2 * r / |slope| + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ)) := by
    by_cases hs : 0 ≤ slope
    · rw [abs_of_nonneg hs] at hpos ⊢
      exact block_centered_window_le hn hlo hμ hpos hr
    · have hs' := lt_of_not_ge hs
      rw [abs_of_neg hs'] at hpos ⊢
      have h := block_centered_window_le (v := -v) hn hlo hμ hpos hr
      simpa only [neg_mul, ← neg_add, abs_neg] using h
  rw [he]
  apply hw.trans
  have hwidth : 2 * r = right - left := by unfold r; ring
  rw [hwidth]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (sub_nonneg.mpr hinterval) hmin hslope) le_rfl)
    (by unfold atomConstant; positivity)

end QG.Scalar.Microscopic.MainGeometricSmallWindow
