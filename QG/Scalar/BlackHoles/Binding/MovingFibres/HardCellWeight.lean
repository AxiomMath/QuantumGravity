import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardSpinProfiles

/-! Weighted signed profiles from disjoint real weights within one hard shape band. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Binding.HardCellWeight

open MovingHardQuotient MovingHardSpinProfiles MovingSpinCover

/-- A family of bounded invariant weights in the first band of the hard reference.
Support and disjointness are required on normalized shapes. -/
structure CellWeights (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) where
  weight : ℕ → Shell (m + 2) → ℝ
  bound : ℝ
  weight_bound : ∀ q y, ‖weight q y‖ ≤ bound
  weight_measurable : ∀ q, Measurable (weight q)
  weight_invariant : ∀ q (g : Space3 ≃ₗᵢ[ℝ] Space3) (π : Equiv.Perm (Fin (m + 2))) y,
    weight q (fun i => g (y (π i))) = weight q y
  weight_supported : ∀ q y, y ∈ normalizedShapeSpace (m + 2) → weight q y ≠ 0 → y ∈ F.sets 0
  weight_disjoint : ∀ {q r}, q ≠ r → ∀ y, y ∈ normalizedShapeSpace (m + 2) →
    weight q y ≠ 0 → weight r y = 0
  squareMass_pos : ∀ q, 0 < ∫ y, weight q y ^ 2 ∂reference c hn

namespace CellWeights

variable {c : Constants} {m : ℕ} {hn : m + 2 = 8 ∨ m + 2 = 9} {F : Bands (m + 2)}
    (W : CellWeights c hn F)

/-- The real square integral before splitting into two orientations. -/
def squareMass (q : ℕ) : ℝ := ∫ y, W.weight q y ^ 2 ∂reference c hn

/-- One orientation of the nonzero part of the weight in the common band. -/
def side (q : ℕ) (s : Bool) : Set (Shell (m + 2)) :=
  MovingHardHanded.side hn F 0 s ∩ {y | W.weight q y ≠ 0}

private theorem side_measurable (q : ℕ) (s : Bool) : MeasurableSet (W.side q s) :=
  (MovingHardHanded.side_measurable hn F 0 s).inter
    ((measurableSet_singleton (0 : ℝ)).preimage (W.weight_measurable q)).compl

private theorem side_subset (q : ℕ) (s : Bool) : W.side q s ⊆ F.sets 0 :=
  inter_subset_left.trans (MovingHardHanded.side_subset hn F 0 s)

private theorem weight_neg (q : ℕ) (y : Shell (m + 2)) : W.weight q (-y) = W.weight q y :=
  W.weight_invariant q (LinearIsometryEquiv.neg ℝ (E := Space3)) (Equiv.refl _) y

private theorem side_act (q : ℕ) (s : Bool) (R : VacancyRotation)
    (π : Equiv.Perm (Fin (m + 2))) (y : Shell (m + 2)) :
    vacancyAct R π y ∈ W.side q s ↔ y ∈ W.side q s := by
  have hw : W.weight q (vacancyAct R π y) = W.weight q y := W.weight_invariant q R.val π y
  simp only [side, mem_inter_iff, mem_ofPred_eq, hw, MovingHardHanded.side_act]

private theorem side_neg (q : ℕ) (s : Bool) (y : Shell (m + 2)) :
    -y ∈ W.side q s ↔ y ∈ W.side q (!s) := by
  simp only [side, mem_inter_iff, mem_ofPred_eq, W.weight_neg, MovingHardHanded.side_neg]

private theorem sides_disjoint {q r : ℕ} {s t : Bool} (hst : (q, s) ≠ (r, t)) :
    Disjoint (W.side q s) (W.side r t) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  by_cases hqr : q = r
  · subst r
    have ht : t = !s := by cases s <;> cases t <;> simp_all
    subst t
    exact Set.disjoint_left.mp (MovingHardHanded.sides_disjoint hn F 0 s) hy.1 hz.1
  · exact hz.2 (W.weight_disjoint hqr y (F.subset 0 (W.side_subset q s hy)).1 hy.2)

private def density (q : ℕ) (y : Shell (m + 2)) : ℝ≥0∞ := ENNReal.ofReal (W.weight q y ^ 2)

private theorem density_measurable (q : ℕ) : Measurable (W.density q) :=
  ((W.weight_measurable q).pow_const 2).ennreal_ofReal

private def weightedMeasure (q : ℕ) : Measure (Shell (m + 2)) :=
  (reference c hn).withDensity (W.density q)

private theorem weightedMeasure_neg (q : ℕ) :
    Measure.map (fun y : Shell (m + 2) => -y) (W.weightedMeasure q) = W.weightedMeasure q := by
  ext S hS
  rw [Measure.map_apply measurable_neg hS, weightedMeasure, withDensity_apply _ (hS.preimage measurable_neg),
    withDensity_apply _ hS]
  have h := setLIntegral_map (μ := reference c hn) hS (W.density_measurable q) measurable_neg
  rw [MovingHardHanded.reference_neg c hn] at h
  simpa only [density, W.weight_neg] using h.symm

private theorem equal_side_mass (q : ℕ) :
    W.weightedMeasure q (W.side q true) = W.weightedMeasure q (W.side q false) := by
  have he : (fun y => -y) ⁻¹' W.side q true = W.side q false :=
    Set.ext (W.side_neg q true)
  rw [← he, ← Measure.map_apply measurable_neg (W.side_measurable q true), W.weightedMeasure_neg]

private theorem weightedMeasure_univ (q : ℕ) :
    W.weightedMeasure q univ = ENNReal.ofReal (W.squareMass q) := by
  rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, squareMass]
  let _ := reference_probability c hn
  have hi : Integrable (fun y => W.weight q y ^ 2) (reference c hn) := by
    refine Integrable.of_bound ((W.weight_measurable q).pow_const 2).aestronglyMeasurable
      (W.bound ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (W.weight q y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (W.weight_bound q y) 2
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)).symm

private theorem weightedMeasure_support (q : ℕ) :
    ∀ᵐ y ∂W.weightedMeasure q, y ∈ W.side q true ∪ W.side q false := by
  rw [weightedMeasure, ae_withDensity_iff (W.density_measurable q)]
  filter_upwards [reference_support c hn] with y hy hd
  have hw : W.weight q y ≠ 0 := fun he => hd (by simp [density, he])
  have hyF := W.weight_supported q y hy.1 hw
  rw [← MovingHardHanded.sides_union hn F 0 true] at hyF
  exact hyF.elim (fun h => Or.inl ⟨h, hw⟩) (fun h => Or.inr ⟨h, hw⟩)

private theorem half_mass (q : ℕ) :
    W.weightedMeasure q (W.side q true) = ENNReal.ofReal (W.squareMass q) / 2 := by
  have htotal : W.weightedMeasure q (W.side q true ∪ W.side q false) = W.weightedMeasure q univ := by
    rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem (W.weightedMeasure_support q)]
  have hdouble : W.weightedMeasure q univ = 2 * W.weightedMeasure q (W.side q true) := by
    rw [← htotal, measure_union (W.sides_disjoint (by simp)) (W.side_measurable q false),
      ← W.equal_side_mass, two_mul]
  calc
    _ = W.weightedMeasure q (W.side q true) * (2 * (2 : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (W.weightedMeasure q (W.side q true)) 2, ← hdouble,
      W.weightedMeasure_univ, div_eq_mul_inv]

private theorem weighted_haar (q : ℕ) :
    Measure.map MovingHardQuotient.frame ((W.weightedMeasure q).restrict (W.side q true)) =
      W.weightedMeasure q (W.side q true) • vacancySO3Haar := by
  let μ := reference c hn
  let S := W.side q true
  let w := S.indicator (W.density q)
  have hw : Measurable w := (W.density_measurable q).indicator (W.side_measurable q true)
  have hb (y : Shell (m + 2)) : w y ≤ ENNReal.ofReal (W.bound ^ 2) := by
    by_cases hy : y ∈ S
    · change S.indicator (W.density q) y ≤ _
      rw [indicator_of_mem hy, density]
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs (W.weight q y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (W.weight_bound q y) 2
    · simp [w, hy]
  have hrot (R : VacancyRotation) (y : Shell (m + 2)) :
      w (vacancyShellIsometry R.val (m + 2) y) = w y := by
    change w (vacancyAct R (Equiv.refl _) y) = w y
    have he : W.weight q (vacancyAct R (Equiv.refl _) y) = W.weight q y :=
      W.weight_invariant q R.val (Equiv.refl _) y
    simp only [w, indicator_apply, S, W.side_act, density, he]
  have hν : (μ.withDensity w).restrict (F.sets 0) =
      (W.weightedMeasure q).restrict S := by
    change (μ.withDensity (S.indicator (W.density q))).restrict (F.sets 0) =
      (μ.withDensity (W.density q)).restrict S
    rw [withDensity_indicator (W.side_measurable q true),
      ← restrict_withDensity (W.side_measurable q true), Measure.restrict_restrict (F.measurable 0),
      Set.inter_eq_right.mpr (W.side_subset q true)]
  have hmass : (∫⁻ y in F.sets 0, w y ∂μ) = W.weightedMeasure q S := by
    calc
      _ = ((μ.withDensity w).restrict (F.sets 0)) univ := by
        rw [Measure.restrict_apply_univ, withDensity_apply _ (F.measurable 0)]
      _ = _ := by rw [hν, Measure.restrict_apply_univ]
  rw [← hmass, ← hν]
  exact band_weighted_haar c hn F 0 hw ENNReal.ofReal_lt_top hb hrot

/-- The actual squared weight determines both normalization and the Haar marginal. -/
def signedBands : SignedBands (reference c hn) where
  side := W.side
  side_measurable := W.side_measurable
  side_disjoint := W.sides_disjoint
  side_act := W.side_act
  side_neg := W.side_neg
  frame := MovingHardQuotient.frame
  frame_measurable := MovingHardQuotient.frame_measurable m
  frame_act := fun {q} {y} hy R => MovingHardQuotient.frame_act hn (W.side_subset q true hy) R
    (Equiv.refl _)
  frame_perm := fun {q} {y} hy π => MovingHardQuotient.frame_perm hn (W.side_subset q true hy) π
  weight := W.weight
  weightBound := W.bound
  weight_bound := W.weight_bound
  weight_measurable := W.weight_measurable
  weight_act := fun q R π y => W.weight_invariant q R.val π y
  weight_neg := W.weight_neg
  positive_mass := fun q => by
    change 0 < W.weightedMeasure q (W.side q true)
    rw [W.half_mass]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (W.squareMass_pos q)).ne' (by norm_num)
  frame_haar := W.weighted_haar
  neg_measure := MovingHardHanded.reference_neg c hn

theorem signedBands_mass (q : ℕ) :
    W.signedBands.mass q = ENNReal.ofReal (W.squareMass q) / 2 :=
  W.half_mass q

theorem signedBands_mass_toReal (q : ℕ) :
    (W.signedBands.mass q).toReal = W.squareMass q / 2 := by
  have hq : 0 ≤ W.squareMass q := le_of_lt (W.squareMass_pos q)
  rw [W.signedBands_mass, ENNReal.toReal_div, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofNat]

theorem hard_mem_side {s : Bool} {q J i : ℕ} {y : Shell (m + 2)}
    (h : W.signedBands.hard s q J i y ≠ 0) : y ∈ W.side q s :=
  W.signedBands.hard_mem_side h

theorem hard_mem_patch {s : Bool} {q J i : ℕ} {y : Shell (m + 2)}
    (h : W.signedBands.hard s q J i y ≠ 0) : y ∈ MovingHardGeometry.patch (m + 2) :=
  F.subset 0 (W.side_subset q s (W.hard_mem_side h))

/-- On the positive orientation the hard value is the real weight times the spin column. -/
theorem hard_true (q J i : ℕ) (hi : i < 2 * J + 1) (y : Shell (m + 2)) :
    W.signedBands.hard true q J i y = (MovingHardHanded.side hn F 0 true).indicator
      (fun z => (W.weight q z : ℂ) * ↑(Real.sqrt ((2 * (J : ℝ) + 1) / (W.squareMass q / 2))) *
        descended J (MovingHardQuotient.frame z) ⟨i, hi⟩ 0) y := by
  by_cases hy : y ∈ MovingHardHanded.side hn F 0 true
  · by_cases hw : W.weight q y = 0
    · rw [indicator_of_mem hy, hw, Complex.ofReal_zero, zero_mul, zero_mul]
      by_contra h
      exact (W.hard_mem_side h).2 hw
    · rw [indicator_of_mem hy, W.signedBands.hard_true_of_mem q J i hi ⟨hy, hw⟩]
      rw [SignedBands.normalization, W.signedBands_mass_toReal]
      rfl
  · rw [indicator_of_notMem hy]
    by_contra h
    exact hy (W.hard_mem_side h).1

/-- The negative orientation uses the conjugated spin column at inverted momenta. -/
theorem hard_false (q J i : ℕ) (hi : i < 2 * J + 1) (y : Shell (m + 2)) :
    W.signedBands.hard false q J i y = (MovingHardHanded.side hn F 0 false).indicator
      (fun z => (W.weight q z : ℂ) * ↑(Real.sqrt ((2 * (J : ℝ) + 1) / (W.squareMass q / 2))) *
        conj (descended J (MovingHardQuotient.frame (-z)) ⟨i, hi⟩ 0)) y := by
  by_cases hy : y ∈ MovingHardHanded.side hn F 0 false
  · by_cases hw : W.weight q y = 0
    · rw [indicator_of_mem hy, hw, Complex.ofReal_zero, zero_mul, zero_mul]
      by_contra h
      exact (W.hard_mem_side h).2 hw
    · rw [indicator_of_mem hy, W.signedBands.hard_false_of_mem q J i hi ⟨hy, hw⟩]
      rw [SignedBands.normalization, W.signedBands_mass_toReal]
      rfl
  · rw [indicator_of_notMem hy]
    by_contra h
    exact hy (W.hard_mem_side h).1

end CellWeights

end QG.Scalar.Binding.HardCellWeight
