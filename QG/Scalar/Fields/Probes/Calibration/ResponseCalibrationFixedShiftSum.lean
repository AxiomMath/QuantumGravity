import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularDiagonal

/-! Summation on the actual annular count-shift graph. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

/-- One signed row couples count vectors with the same survivor counts. -/
def responseCalibrationFixedShift {J : Type*} (P Q : J → ℕ)
    (n n' : J → ℕ) : Prop := ∀ a, n a + Q a = n' a + P a

private def countShiftLeft {J : Type*} (P Q : J → ℕ) :
    {u : (J → ℕ) × (J → ℕ) // responseCalibrationFixedShift P Q u.1 u.2} ↪ (J → ℕ) :=
  ⟨fun u => u.val.1, by
      rintro ⟨⟨x, y⟩, hx⟩ ⟨⟨z, w⟩, hz⟩ h
      change x = z at h
      subst z
      apply Subtype.ext
      change (x, y) = (x, w)
      refine Prod.ext rfl (funext fun a => ?_)
      exact Nat.add_right_cancel ((hx a).symm.trans (hz a))⟩

private def countShiftRight {J : Type*} (P Q : J → ℕ) :
    {u : (J → ℕ) × (J → ℕ) // responseCalibrationFixedShift P Q u.1 u.2} ↪ (J → ℕ) :=
  ⟨fun u => u.val.2, by
      rintro ⟨⟨x, y⟩, hx⟩ ⟨⟨z, w⟩, hz⟩ h
      change y = w at h
      subst w
      apply Subtype.ext
      change (x, y) = (z, y)
      refine Prod.ext (funext fun a => ?_) rfl
      exact Nat.add_right_cancel ((hx a).trans (hz a).symm)⟩

/-- Sum a complex matrix on the actual fixed shift. The endpoint masses
may already contain the physical gate, which need not be scalar on a
count sector. Set the supplemental scalar factor to one in that case. -/
theorem responseCalibration_fixedShift_matrix_sum {J : Type*}
    (P Q : J → ℕ) (E : Finset (J → ℕ))
    (g a m : (J → ℕ) → ℝ) (F : (J → ℕ) → (J → ℕ) → ℂ)
    (ha : ∀ n, 0 ≤ a n) (hm : ∀ n, 0 ≤ m n)
    (hZero : ∀ n ∈ E, ∀ n' ∈ E, ¬ responseCalibrationFixedShift P Q n n' → F n n' = 0)
    (h₁ : ∀ n ∈ E, ∀ n' ∈ E, responseCalibrationFixedShift P Q n n' →
      ‖F n n'‖ ≤ m n * (Real.sqrt (a n) * Real.sqrt (a n')))
    (h₂ : ∀ n ∈ E, ∀ n' ∈ E, responseCalibrationFixedShift P Q n n' →
      ‖F n n'‖ ≤ m n' * (Real.sqrt (a n) * Real.sqrt (a n'))) :
    ‖∑ u ∈ E ×ˢ E, ((g u.1 * g u.2 : ℝ) : ℂ) * F u.1 u.2‖ ≤
      ∑ n ∈ E, g n ^ 2 * a n * m n := by
  classical
  let pred (u : (J → ℕ) × (J → ℕ)) := responseCalibrationFixedShift P Q u.1 u.2
  let A := (E ×ˢ E).subtype pred
  have hMem (u : {u // pred u}) (hu : u ∈ A) : u.val.1 ∈ E ∧ u.val.2 ∈ E :=
    Finset.mem_product.mp (Finset.mem_subtype.mp hu)
  have hLeft : A.map (countShiftLeft P Q) ⊆ E := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hn
    exact (hMem u hu).1
  have hRight : A.map (countShiftRight P Q) ⊆ E := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hn
    exact (hMem u hu).2
  have hSum := responseCalibration_annularShift_sum A E (countShiftLeft P Q) (countShiftRight P Q)
    hLeft hRight g a m (fun u => ‖F u.val.1 u.val.2‖) ha hm
    (fun u hu => h₁ _ (hMem u hu).1 _ (hMem u hu).2 u.property)
    (fun u hu => h₂ _ (hMem u hu).1 _ (hMem u hu).2 u.property)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ hSum
  let f (u : (J → ℕ) × (J → ℕ)) := |g u.1| * |g u.2| * ‖F u.1 u.2‖
  simp only [abs_mul]
  change (∑ u ∈ E ×ˢ E, f u) ≤ ∑ d ∈ (E ×ˢ E).subtype pred, f d.val
  rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  refine le_of_eq (Finset.sum_congr rfl fun u hu => ?_)
  by_cases h : pred u
  · exact (ite_eq_left h).symm
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hu
    rw [ite_eq_right h, show f u = 0 by simp [f, hZero _ h₁ _ h₂ h]]

end QG.Scalar.Fields
