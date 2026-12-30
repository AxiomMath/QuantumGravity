import QG.Scalar.Integration.SlowRows.RegisteredSlowContactSum

/-! Bounded realization of the projected translated contact form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition QG.Spectral
open ContinuousLinearMap
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The unnormalized contact sum with projections at the two sharp
annular counts is the matrix element of a bounded operator between those
same ranges. -/
theorem slow_contact_block {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : hbar ≠ 0)
    (A : Op H) {ann : Set Space3} (ha : MeasurableSet ann) (M : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {B : ℝ}
    (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ B) (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ B)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let P (n : ℕ) := N.P {(n : ℝ)}
    let C := ‖A‖ * ((Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2)) *
      Real.sqrt ((M : ℝ)+3) * Real.sqrt M
    ∃ T : Op H, ‖T‖ ≤ C ∧ P (M+3) * T * P M = T ∧ ∀ u v,
      ⟪u, T v⟫_ℂ = ∑' m, ∫ b, ⟪countOuterRow S (m+3) hf (P (M+3) u) b,
        countMiddleTranslate S hbar A b (countOuterRow S m hg (P M v) b)⟫_ℂ := by
  intro N P C
  let L (m : ℕ) (b : Space3) := relativeEntry_countAnnihilation S (m+3)
    (relativeEntry_countProbe_memLp hf b)
  let R (m : ℕ) (b : Space3) := relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp hg b)
  let Q := countMiddleTranslate S hbar A
  let w (u v : H.E) (m : ℕ) (b : Space3) := ⟪L m b (P (M+3) u), Q b (R m b (P M v))⟫_ℂ
  let z (u v : H.E) (m : ℕ) := ∫ b, w u v m b
  let F (u v : H.E) := ∑' m, z u v m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (n : ℕ) (u : H.E) : P n (P n u) = P n u := by
    change (N.P {(n : ℝ)} * N.P {(n : ℝ)}) u = _
    rw [← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  have hContract (n : ℕ) (u : H.E) : ‖P n u‖ ≤ ‖u‖ := by
    change ‖N.P {(n : ℝ)} u‖ ≤ ‖u‖
    rw [← boundedInd N (measurableSet_singleton _), ← one_mul ‖u‖]
    exact (N.bounded (ind {(n : ℝ)})).le_of_opNorm_le
      (boundedNorm N (indBB (measurableSet_singleton _)) zero_le_one (fun x => by
        by_cases hx : x ∈ ({(n : ℝ)} : Set ℝ) <;> simp [ind, hx])) u
  have hRead (u v : H.E) : (∀ m, Integrable (w u v m)) ∧
      Summable (fun m => ‖z u v m‖) ∧ ‖F u v‖ ≤ C * ‖P (M+3) u‖ * ‖P M v‖ :=
    slow_contact_sum S hh A ha M hf hg hMf hMg hfAnn hgAnn (P (M+3) u) (P M v)
      (hP (M+3) u) (hP M v)
  have hInt (u v : H.E) (m : ℕ) := (hRead u v).1 m
  have hSum (u v : H.E) : Summable (z u v) := (hRead u v).2.1.of_norm
  have hBound (u v : H.E) : ‖F u v‖ ≤ C * ‖u‖ * ‖v‖ :=
    (hRead u v).2.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hContract _ _) hC)
      (hContract _ _) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
  let G : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F
      (fun u u' v => by
        have hz (m : ℕ) : z (u+u') v m = z u v m + z u' v m := by
          change (∫ b, w (u+u') v m b) = (∫ b, w u v m b) + ∫ b, w u' v m b
          rw [← integral_add (hInt u v m) (hInt u' v m)]
          simp only [w, map_add, inner_add_left]
        change (∑' m, z (u+u') v m) = (∑' m, z u v m) + ∑' m, z u' v m
        simp only [hz]
        exact (hSum u v).tsum_add (hSum u' v))
      (fun t u v => by
        change (∑' m, z (t • u) v m) = conj t * ∑' m, z u v m
        simp only [z, w, map_smul, inner_smul_left, integral_const_mul, tsum_mul_left])
      (fun u v v' => by
        have hz (m : ℕ) : z u (v+v') m = z u v m + z u v' m := by
          change (∫ b, w u (v+v') m b) = (∫ b, w u v m b) + ∫ b, w u v' m b
          rw [← integral_add (hInt u v m) (hInt u v' m)]
          simp only [w, map_add, inner_add_right]
        change (∑' m, z u (v+v') m) = (∑' m, z u v m) + ∑' m, z u v' m
        simp only [hz]
        exact (hSum u v).tsum_add (hSum u v'))
      (fun t u v => by
        change (∑' m, z u (t • v) m) = t * ∑' m, z u v m
        simp only [z, w, map_smul, inner_smul_right, integral_const_mul, tsum_mul_left])
  let T := (InnerProductSpace.continuousLinearMapOfBilin (G.mkContinuous₂ C hBound)).adjoint
  have hT (u v : H.E) : ⟪u, T v⟫_ℂ = F u v := by
    unfold T
    rw [adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v
  refine ⟨T, T.opNorm_le_bound hC ?_, ?_, hT⟩
  · intro v
    by_cases hZero : T v = 0
    · rw [hZero, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · have hb := hBound (T v) v
      rw [← hT, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hb
      exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hZero)
  · have hSelf : (P (M+3)).adjoint = P (M+3) := N.symm _ (measurableSet_singleton _)
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    change ⟪u, P (M+3) (T (P M v))⟫_ℂ = ⟪u, T v⟫_ℂ
    rw [← (P (M+3)).adjoint_inner_left, hSelf, hT, hT]
    simp only [F, z, w, hP]

end QG.Scalar.Integration.RegisteredSplitting
