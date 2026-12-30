import QG.Spectral.Powers

/-! Graph prices for uniform families of quadratures and their normalized
complex linear combinations. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.PlanePrice

open ScalarModel Spectral Recognition

variable {H : Hilbert} {E : Spectrum H} {ι : Type} {v u : H.E} {m n : ℕ} {b c : ℝ}

/-- Each output order has one higher input order and price for every axis. -/
def FieldOrders (E : Spectrum H) (Q : ι → Spectrum H) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ i v b, E.graphBound n v b →
      ∃ u, Graph (Q i).operator v u ∧ E.graphBound m u (C*b)

theorem bound_nonneg (h : E.graphBound m v b) : 0 ≤ b := by
  obtain ⟨z, _, hz⟩ := h
  exact (norm_nonneg z).trans hz

theorem bound_enlarge (h : E.graphBound m v b) (hbc : b ≤ c) : E.graphBound m v c := by
  obtain ⟨z, hz, hb⟩ := h
  exact ⟨z, hz, hb.trans hbc⟩

theorem bound_lower (hE : E.nonnegative) (h : m ≤ n) (hv : E.graphBound n v b) :
    E.graphBound m v b := by
  obtain ⟨z, hz, hb⟩ := hv
  exact bound_enlarge (powerMono hE (Nat.cast_le.mpr h) hz) hb

theorem bound_add (hv : E.graphBound m v b) (hu : E.graphBound m u c) :
    E.graphBound m (v + u) (b + c) := by
  obtain ⟨y, hy, hY⟩ := hv
  obtain ⟨z, hz, hZ⟩ := hu
  exact ⟨y + z, graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hy) (graphMem.mp hz)),
    (norm_add_le _ _).trans (add_le_add hY hZ)⟩

theorem bound_smul (σ : ℂ) (hv : E.graphBound m v b) :
    E.graphBound m (σ • v) (‖σ‖ * b) := by
  obtain ⟨y, hy, hY⟩ := hv
  exact ⟨σ • y, graphMem.mpr ((E.power m).graph.smul_mem σ (graphMem.mp hy)),
    (norm_smul σ y).trans_le (mul_le_mul_of_nonneg_left hY (norm_nonneg σ))⟩

theorem bound_sum (s : Finset ι) (f : ι → H.E) (C : ι → ℝ)
    (h : ∀ i ∈ s, E.graphBound m (f i) (C i)) :
    E.graphBound m (∑ i ∈ s, f i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, graphMem.mpr (E.power m).graph.zero_mem, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact bound_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- The two phases `±I` select the lowering and raising operators. -/
def combine (σ : ℂ) (u v : H.E) : H.E :=
  (Real.sqrt 2)⁻¹ • (u + σ • v)

theorem combination_prices {Q P : ι → Spectrum H}
    (hE : E.nonnegative) (hQ : FieldOrders E Q) (hP : FieldOrders E P) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ i v b, E.graphBound n v b → ∃ u w,
        Graph (Q i).operator v u ∧ Graph (P i).operator v w ∧
          ∀ σ : ℂ, ‖σ‖ = 1 → E.graphBound m (combine σ u w) (C*b) := by
  obtain ⟨nQ, hnQ, CQ, hCQ, HQ⟩ := hQ m
  obtain ⟨nP, hnP, CP, hCP, HP⟩ := hP m
  have hC : 1 ≤ CQ + CP := by linarith
  refine ⟨max nQ nP, hnQ.trans (le_max_left _ _), CQ + CP, hC, ?_⟩
  intro i v b hv
  obtain ⟨u, hu, hBu⟩ := HQ i v b (bound_lower hE (le_max_left _ _) hv)
  obtain ⟨w, hw, hBw⟩ := HP i v b (bound_lower hE (le_max_right _ _) hv)
  refine ⟨u, w, hu, hw, fun σ hσ => ?_⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hi : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hs).mpr (by simpa only [one_mul] using
      (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num))
  have hW := bound_smul σ hBw
  rw [hσ, one_mul] at hW
  have hSum := bound_add hBu hW
  have hScaled := bound_smul ((Real.sqrt 2)⁻¹ : ℝ) hSum
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)] at hScaled
  rw [← add_mul] at hScaled
  change E.graphBound m (combine σ u w) _ at hScaled
  exact bound_enlarge hScaled (mul_le_of_le_one_left
    (mul_nonneg (zero_le_one.trans hC) (bound_nonneg hv)) hi)

end QG.Scalar.Measurements.Laboratory.PlanePrice
