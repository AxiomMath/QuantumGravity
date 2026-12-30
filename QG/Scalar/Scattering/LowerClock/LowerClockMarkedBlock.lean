import QG.Scalar.Scattering.LowerClock.LowerClockMarkedContraction

/-! The absolute Cartesian contraction bound summed over the three marked slots. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

variable {c : Constants} {x : Realized c}

private theorem MarkedCartesianBound.zero (D : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    MarkedCartesianBound c (fun _ => 0) D R := by
  intro n u v hu hv hcut ρ F
  simp [F]
  positivity

private theorem MarkedCartesianBound.sum {ι : Type*} (s : Finset ι)
    (K : ι → Shell 2 × Shell 3 → ℂ) (D : ℝ) (R : ι → ℝ)
    (h : ∀ a ∈ s, MarkedCartesianBound c (K a) D (R a)) :
    MarkedCartesianBound c (fun z => ∑ a ∈ s, K a z) D (∑ a ∈ s, R a) := by
  intro n u v hu hv hcut ρ F
  let L (z : Shell n × (Shell 2 × Shell 3)) :=
    conj ((jac c z.2.2 : ℂ) * v (z.1, c.hbar⁻¹ • z.2.2))
  let G (z : Shell n × (Shell 2 × Shell 3)) :=
    (jac c z.2.1 : ℂ) * u (z.1, c.hbar⁻¹ • z.2.1)
  let f (a : ι) (z : Shell n × (Shell 2 × Shell 3)) := L z * K a z.2 * G z
  have he : F = fun z => ∑ a ∈ s, f a z := by
    funext z
    simp only [F, f, L, G, Finset.mul_sum, Finset.sum_mul]
  have hi (a) (ha : a ∈ s) : Integrable (f a) ρ := (h a ha n u v hu hv hcut).1
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  calc
    _ ≤ ∫ z, ∑ a ∈ s, ‖f a z‖ ∂ρ :=
      integral_mono (integrable_finsetSum _ hi).norm
        (integrable_finsetSum _ (fun a ha => (hi a ha).norm)) (fun _ => norm_sum_le _ _)
    _ = ∑ a ∈ s, ∫ z, ‖f a z‖ ∂ρ := integral_finsetSum _ (fun a ha => (hi a ha).norm)
    _ ≤ _ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha => (h a ha n u v hu hv hcut).2

/-- The whole marked (2\)-to-(3\) block inherits the rate of its three
slots, with a single constant for both band families and all spins. -/
theorem lowerClock_weightedMark_cartesian_contraction
    (p : Packets x) (d : Data) (A : CollisionData) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹),
      ∀ (o : Bool) (k : ℕ) (i : Spins 2) (j : Spins 3),
        let t := if o then D / c.mass else c.vertex * D
        MarkedCartesianBound c
          (fun z => weightedMark A c o (d.angular k) z.1 z.2 i j) D
          (3 * C * Real.sqrt (t^5) / ((k : ℝ) + 1)^2) := by
  obtain ⟨C, hC, hc⟩ := lowerClock_originalMark_cartesian_contraction p d A hA
  obtain ⟨E, hE, he⟩ := lowerClock_addedMark_cartesian_contraction p d A hS
  let B := max C E
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro D hD o k i j t
  let Q := B * Real.sqrt (t^5) / ((k : ℝ) + 1)^2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have mono {K : Shell 2 × Shell 3 → ℂ} {R : ℝ} (h : MarkedCartesianBound c K D R)
      (hR : R ≤ Q) : MarkedCartesianBound c K D Q := by
    intro n u v hu hv hcut ρ F
    obtain ⟨hi, hb⟩ := h n u v hu hv hcut
    exact ⟨hi, hb.trans (by gcongr)⟩
  let K (a : Fin 3) (z : Shell 2 × Shell 3) :=
    (d.angular k (markDistance o z.1 z.2 a) : ℂ) * markEntry A c o z.1 z.2 i j a
  have hslot (a : Fin 3) : MarkedCartesianBound c (K a) D Q := by
    cases o
    · have H := he D ⟨hD.1, hD.2.trans_le (min_le_right _ _)⟩ k a i j
      have hK (z) : K a z = (d.angular k (hardDistance z.1 z.2 a) : ℂ) *
          addedMarkSlot A c z.1 z.2 a i j := by
        unfold K markDistance markEntry addedMarkSlot
        cases j a <;> rfl
      rw [show K a = _ from funext hK]
      apply mono H
      change E * Real.sqrt ((c.vertex * D)^5) / ((k : ℝ) + 1)^2 ≤
        B * Real.sqrt ((c.vertex * D)^5) / ((k : ℝ) + 1)^2
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (sq_nonneg _)
    · have H (b e : Axis) := hc D ⟨hD.1, hD.2.trans_le (min_le_left _ _)⟩ k a b e
      cases ha : j a with
      | inr sp =>
        have hz (z) : K a z = 0 := by simp [K, markEntry, ha]
        rw [show K a = _ from funext hz]
        exact MarkedCartesianBound.zero D hQ
      | inl pol =>
        obtain ⟨b, e⟩ := pol
        by_cases hs : allScalar i ∧ (∀ b, b ≠ a → j b = sc)
        · have hK (z) : K a z = ((d.angular k (originalDistance z.1 z.2 a) *
                originalMark A c z.1 z.2 a b e : ℝ) : ℂ) := by
            simp only [K, markDistance, markEntry, ha, ite_eq_left hs, ↓reduceIte, Complex.ofReal_mul]
          rw [show K a = _ from funext hK]
          apply mono (H b e)
          change C * Real.sqrt ((D / c.mass)^5) / ((k : ℝ) + 1)^2 ≤
            B * Real.sqrt ((D / c.mass)^5) / ((k : ℝ) + 1)^2
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (sq_nonneg _)
        · have hz (z) : K a z = 0 := by simp only [K, markEntry, ha, ite_eq_right hs, ↓reduceIte, mul_zero]
          rw [show K a = _ from funext hz]
          exact MarkedCartesianBound.zero D hQ
  have hs := MarkedCartesianBound.sum Finset.univ K D (fun _ => Q) (fun a _ => hslot a)
  have hR : (∑ _a : Fin 3, Q) = 3 * B * Real.sqrt (t^5) / ((k : ℝ) + 1)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Q]
    ring
  rw [hR] at hs
  exact hs

end QG.Scalar.Scattering
