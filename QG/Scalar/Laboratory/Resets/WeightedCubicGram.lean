import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteEnergyGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Masked cubic Gram estimate from single-fixed-leg graph and scalar bounds. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

/-- The finite reset tensor retains exactly the entries meeting the reset prefix. -/
def resetMask (T : ℕ → ℕ → ℕ → ℝ) (m i a d : ℕ) : ℝ :=
  if i < m ∨ a < m ∨ d < m then T i a d else 0

private theorem whiteEnergy_sum_le {hbar C : ℝ} (b : WhiteBasis)
    (he : ∀ i : ℕ, b i ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (hprefix : WhitePrefixGraphBound (whiteGraphWeight hbar) b C) (n : ℕ)
    (u : whiteWeightedDomain (whiteGraphWeight hbar)) :
    ‖∑ i ∈ Finset.range n, ⟪b i, u.val⟫_ℝ • whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2 ≤
      C ^ 2 * whiteGraphSize (whiteGraphWeight hbar) u ^ 2 := by
  obtain ⟨hp, hb⟩ := hprefix n u
  let x : whiteWeightedDomain (whiteGraphWeight hbar) :=
    ∑ i ∈ Finset.range n, ⟪b i, u.val⟫_ℝ • ⟨b i, he i⟩
  have hx : x = ⟨project b n u.val, hp⟩ := by
    apply Subtype.ext
    simp only [x, Submodule.coe_sum, Submodule.coe_smul, project, assemble, readout]
    exact (Fin.sum_univ_eq_sum_range (fun i => ⟪b i, u.val⟫_ℝ • b i) n).symm
  have hle : ‖whiteEnergyMap hbar x‖ ≤ C * whiteGraphSize (whiteGraphWeight hbar) u := by
    apply (whiteEnergyMap_le x).trans
    rw [hx]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  rw [← mul_pow, ← show whiteEnergyMap hbar x =
      ∑ i ∈ Finset.range n, ⟪b i, u.val⟫_ℝ • whiteEnergyMap hbar ⟨b i, he i⟩ by
    simp only [x, map_sum, map_smul]]
  exact pow_le_pow_left₀ (norm_nonneg _) hle _

private theorem whiteEnergy_head_le {hbar : ℝ} {m n : ℕ} (b : WhiteBasis)
    (he : ∀ i : ℕ, b i ∈ whiteWeightedDomain (whiteGraphWeight hbar)) (T : ℕ → ℕ → ℕ → ℝ)
    (a d : ℕ) (ha : ¬ a < m) (hd : ¬ d < m) :
    ‖∑ i ∈ Finset.range n, resetMask T m i a d • whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2 ≤
      (∑ i ∈ Finset.range m, ‖whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2) *
        ∑ i ∈ Finset.range m, T i a d ^ 2 := by
  let s := (Finset.range n).filter (fun i => i < m)
  let e (i : ℕ) := whiteEnergyMap hbar ⟨b i, he i⟩
  have hs : s ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hmask : (∑ i ∈ Finset.range n, resetMask T m i a d • e i) =
      ∑ i ∈ s, T i a d • e i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i < m <;> simp [resetMask, ha, hd, hi]
  change ‖∑ i ∈ Finset.range n, resetMask T m i a d • e i‖ ^ 2 ≤ _
  rw [hmask]
  calc
    _ ≤ (∑ i ∈ s, ‖e i‖ * |T i a d|) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul, Real.norm_eq_abs, mul_comm] using
        (norm_sum_le s (fun i => T i a d • e i))
    _ ≤ (∑ i ∈ s, ‖e i‖ ^ 2) * ∑ i ∈ s, T i a d ^ 2 := by
      simpa only [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖e i‖) (fun i => |T i a d|)
    _ ≤ _ := mul_le_mul
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A single-fixed-leg graph bound and a single-fixed-leg scalar bound
control the full Gram uniformly over every finite prefix. -/
theorem weightedResetCubicGram_of_slices {hbar C : ℝ} (hh : 0 ≤ hbar) (b : WhiteBasis)
    (he : ∀ i : ℕ, b i ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (_hC : 0 ≤ C) (hprefix : WhitePrefixGraphBound (whiteGraphWeight hbar) b C)
    (T : ℕ → ℕ → ℕ → ℝ) (m : ℕ) (t : ℝ)
    (hT₁ : ∀ i a d, T i a d = T a i d) (hT₂ : ∀ i a d, T i a d = T i d a)
    (u : Fin m → ℕ → whiteWeightedDomain (whiteGraphWeight hbar))
    (hu : ∀ a : Fin m, ∀ i d : ℕ, ⟪b i, (u a d).val⟫_ℝ = T a.val i d)
    (G S : Fin m → ℝ)
    (hG : ∀ a : Fin m, ∀ n : ℕ, ∑ d ∈ Finset.range n,
      whiteGraphSize (whiteGraphWeight hbar) (u a d) ^ 2 ≤ G a)
    (hS : ∀ a : Fin m, ∀ n : ℕ, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      T a.val j k ^ 2 ≤ S a) :
    ∀ n : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b hbar i j *
        ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n,
          resetMask T m i.val a.val d.val * resetMask T m j.val a.val d.val : ℝ) : ℂ)).re ≤
      18 * t ^ 2 * (2 * C ^ 2 * (∑ a : Fin m, G a) +
        (∑ i ∈ Finset.range m, ‖whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2) *
          (∑ a : Fin m, S a)) := by
  classical
  intro n
  rw [cylinderEnergyGram_rows b hh (fun i => he i.val) _ t]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F (a d i : ℕ) := resetMask T m i a d • whiteEnergyMap hbar ⟨b i, he i⟩
  change (∑ a : Fin n, ∑ d : Fin n, ‖∑ i : Fin n, F a.val d.val i.val‖ ^ 2) ≤ _
  let J (a d : ℕ) := ‖∑ i ∈ Finset.range n, F a d i‖ ^ 2
  have hconvert : (∑ a : Fin n, ∑ d : Fin n, ‖∑ i : Fin n, F a.val d.val i.val‖ ^ 2) =
      ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, J a d := by
    calc
      _ = ∑ a : Fin n, ∑ d : Fin n, J a.val d.val := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro d _
        rw [Fin.sum_univ_eq_sum_range (F a.val d.val) n]
      _ = ∑ a : Fin n, ∑ d ∈ Finset.range n, J a.val d := by
        exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (J a.val) n
      _ = _ := Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.range n, J a d) n
  rw [hconvert]
  dsimp only [J, F]
  let M := ∑ i ∈ Finset.range m, ‖whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2
  let R (a d : ℕ) := if ha : a < m then
    whiteGraphSize (whiteGraphWeight hbar) (u ⟨a, ha⟩ d) ^ 2 else 0
  have hR (a d : ℕ) : 0 ≤ R a d := by unfold R; split <;> positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (a d : ℕ) :
      ‖∑ i ∈ Finset.range n, resetMask T m i a d • whiteEnergyMap hbar ⟨b i, he i⟩‖ ^ 2 ≤
        C ^ 2 * R a d + C ^ 2 * R d a + M * ∑ i ∈ Finset.range m, T i a d ^ 2 := by
    have hbase : 0 ≤ M * ∑ i ∈ Finset.range m, T i a d ^ 2 := by positivity
    by_cases ha : a < m
    · have h := whiteEnergy_sum_le b he hprefix n (u ⟨a, ha⟩ d)
      simp only [hu] at h
      have hm (i : ℕ) : resetMask T m i a d = T a i d := by
        rw [resetMask, ite_eq_left (Or.inr (Or.inl ha)), hT₁ i a d]
      simp only [hm]
      apply h.trans
      have hrd := mul_nonneg (sq_nonneg C) (hR d a)
      simp only [R, dite_eq_left ha] at hrd ⊢
      linarith
    by_cases hd : d < m
    · have h := whiteEnergy_sum_le b he hprefix n (u ⟨d, hd⟩ a)
      simp only [hu] at h
      have hm (i : ℕ) : resetMask T m i a d = T d i a := by
        rw [resetMask, ite_eq_left (Or.inr (Or.inr hd)), hT₂ i a d, hT₁ i d a]
      simp only [hm, R, dite_eq_right ha, dite_eq_left hd, mul_zero, zero_add]
      exact h.trans (le_add_of_nonneg_right hbase)
    simpa only [R, dite_eq_right ha, dite_eq_right hd, mul_zero, zero_add] using
      whiteEnergy_head_le b he T a d ha hd
  have hRs (a : ℕ) :
      (∑ d ∈ Finset.range n, R a d) ≤ if ha : a < m then G ⟨a, ha⟩ else 0 := by
    by_cases ha : a < m
    · simpa only [R, dite_eq_left ha] using hG ⟨a, ha⟩ n
    · simp [R, ha]
  have hb (a : Fin m) : 0 ≤ G a := by simpa using hG a 0
  have htotal : (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, R a d) ≤ ∑ a : Fin m, G a := by
    calc
      _ ≤ ∑ a ∈ Finset.range n, if ha : a < m then G ⟨a, ha⟩ else 0 :=
        Finset.sum_le_sum fun a _ => hRs a
      _ = ∑ a ∈ (Finset.range n).filter (fun a => a < m),
          if ha : a < m then G ⟨a, ha⟩ else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a < m <;> simp [ha]
      _ ≤ ∑ a ∈ Finset.range m, if ha : a < m then G ⟨a, ha⟩ else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun a ha _ => by
            simpa only [dite_eq_left (Finset.mem_range.mp ha)] using
              hb (⟨a, Finset.mem_range.mp ha⟩ : Fin m))
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range (fun a => if ha : a < m then G ⟨a, ha⟩ else 0) m]
        simp only [dite_eq_left (Fin.isLt _)]
  have htail :
      (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range m, T i a d ^ 2) ≤
        ∑ a : Fin m, S a := by
    have heq : (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range m, T i a d ^ 2) =
        ∑ i ∈ Finset.range m, ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2 := by
      simp_rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range m)]
    rw [heq, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, T i a d ^ 2) m]
    exact Finset.sum_le_sum (fun a _ => hS a n)
  calc
    _ ≤ ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n,
        (C ^ 2 * R a d + C ^ 2 * R d a + M * ∑ i ∈ Finset.range m, T i a d ^ 2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => hpoint a d
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htranspose : (∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, R d a) =
          ∑ a ∈ Finset.range n, ∑ d ∈ Finset.range n, R a d := Finset.sum_comm
      rw [htranspose]
      have h₁ := mul_le_mul_of_nonneg_left htotal (sq_nonneg C)
      have h₂ := mul_le_mul_of_nonneg_left htail hM
      dsimp only [M] at h₂ ⊢
      linarith

end QG.Scalar.Laboratory
