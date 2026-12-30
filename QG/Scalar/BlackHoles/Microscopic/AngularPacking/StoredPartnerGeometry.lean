import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

/-! Cartesian estimates for a rest-shape cutoff, with the actual total
momentum and energy held fixed on the angular orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges
open QG.Canonical.BodyPlacement
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredPartnerGeometry

open StoredPolygonCoordinates StoredPartnerRegularity
open PhysicalHardShellCutoffs (energy_perm)
open private momentum_perm from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

variable {n : ℕ} {c : Constants}

private def average (k : Shell n) : Space3 := (n : ℝ)⁻¹ • (∑ j, k j)

theorem average_norm (c : Constants) (k : Shell n) :
    c.length * ‖average k‖ = ‖Body.momentum c k‖ / n := by
  simp only [average, Body.momentum, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)), abs_of_pos (length_pos c)]
  ring

theorem centred_deviation (c : Constants) (k : Shell n) (j : Fin n) :
    |frequency c (k j) - frequency c (centred k j)| ≤ ‖Body.momentum c k‖ / n := by
  have h := abs_norm_sub_norm_le (k j) (centred k j)
  have hsub : k j - centred k j = average k := by unfold centred average; abel
  rw [hsub] at h
  calc
    _ = c.length * |‖k j‖ - ‖centred k j‖| := by
      rw [frequency, frequency, ← mul_sub, abs_mul, abs_of_pos (length_pos c)]
    _ ≤ c.length * ‖average k‖ := mul_le_mul_of_nonneg_left h (length_pos c).le
    _ = _ := average_norm c k

theorem radius_deviation (c : Constants) (hn : 0 < n) (k : Shell n) :
    |Body.energy c k - radius c k| ≤ ‖Body.momentum c k‖ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [radius, Finset.mul_sum]
  change |(∑ j, frequency c (k j)) - (∑ j, frequency c (centred k j))| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |frequency c (k j) - frequency c (centred k j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ‖Body.momentum c k‖ / n :=
      Finset.sum_le_sum fun j _ => centred_deviation c k j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem shape_norm_le_one (k : Shell n) (j : Fin n) : ‖shape k j‖ ≤ 1 := by
  let q := ∑ i, ‖centred k i‖
  have hle : ‖centred k j‖ ≤ q := Finset.single_le_sum (fun i _ => norm_nonneg (centred k i))
    (Finset.mem_univ j)
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => norm_nonneg (centred k i)
  change ‖q⁻¹ • centred k j‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq)]
  by_cases hz : q = 0
  · simp [hz]
  · rw [inv_mul_eq_div]
    exact (div_le_iff₀ (lt_of_le_of_ne hq (Ne.symm hz))).mpr (by simpa only [one_mul] using hle)

theorem centred_frequency (c : Constants) {k : Shell n} (h : radius c k ≠ 0) (j : Fin n) :
    frequency c (centred k j) = radius c k * ‖shape k j‖ := by
  let q := ∑ i, ‖centred k i‖
  have hq : q ≠ 0 := fun hz => h (show c.length * q = 0 by rw [hz, mul_zero])
  have hq₀ : 0 ≤ q := Finset.sum_nonneg fun i _ => norm_nonneg (centred k i)
  change c.length * ‖centred k j‖ = (c.length * q) * ‖q⁻¹ • centred k j‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq₀)]
  field_simp

theorem lab_rest_deviation (c : Constants) (hn : 0 < n) (k : Shell n)
    (h : radius c k ≠ 0) (j : Fin n) :
    |frequency c (k j) - Body.energy c k * ‖shape k j‖| ≤ 2 * ‖Body.momentum c k‖ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hP : ‖Body.momentum c k‖ / n ≤ ‖Body.momentum c k‖ :=
    div_le_self (norm_nonneg _) hn'
  have hrad := radius_deviation c hn k
  rw [abs_sub_comm] at hrad
  have hshape : |(radius c k - Body.energy c k) * ‖shape k j‖| ≤ ‖Body.momentum c k‖ := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg (shape k j))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shape_norm_le_one k j)).trans hrad
  have hleg := (centred_deviation c k j).trans hP
  rw [centred_frequency c h j] at hleg
  calc
    _ = |(frequency c (k j) - radius c k * ‖shape k j‖) +
      (radius c k - Body.energy c k) * ‖shape k j‖| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hleg, hshape])

theorem regular_of_momentum (c : Constants) (hn : 0 < n) {k : Shell n}
    (hk : ∀ j, ‖Body.momentum c k‖ / n < frequency c (k j)) : Regular c k := by
  have hm (j : Fin n) : ‖average k‖ < ‖k j‖ := by
    have h := hk j
    rw [← average_norm, frequency] at h
    exact lt_of_mul_lt_mul_left h (length_pos c).le
  have hK (j : Fin n) : k j ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hm j))
  have hC (j : Fin n) : centred k j ≠ 0 := by
    intro h
    have he : k j = average k := sub_eq_zero.mp h
    exact (lt_irrefl _ : ¬ ‖average k‖ < ‖average k‖) (by simpa only [he] using hm j)
  let q : ℝ := ∑ j, ‖centred k j‖
  have hq : 0 < q := Finset.sum_pos (fun j _ => norm_pos_iff.mpr (hC j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨hK, hC, mul_pos (length_pos c) hq, ?_⟩
  unfold StoredPartnerRegularity.slope
  apply Finset.sum_pos
  · intro j _
    have hnorm : 0 < ‖k j‖ := norm_pos_iff.mpr (hK j)
    have hinner : 0 < ⟪k j, centred k j⟫_ℝ := by
      change 0 < ⟪k j, k j - average k⟫_ℝ
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hc := (le_abs_self _).trans (abs_real_inner_le_norm (k j) (average k))
      have hx := mul_lt_mul_of_pos_left (hm j) hnorm
      nlinarith only [hc, hx]
    change 0 < ⟪k j, q⁻¹ • centred k j⟫_ℝ / ‖k j‖
    rw [real_inner_smul_right]
    exact div_pos (mul_pos (inv_pos.mpr hq) hinner) hnorm
  · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem centred_perm (k : Shell n) (π : Equiv.Perm (Fin n)) :
    centred (k ∘ π) = centred k ∘ π := by
  ext j i
  simp only [centred, Function.comp_apply, Equiv.sum_comp]

theorem radius_perm (c : Constants) (k : Shell n) (π : Equiv.Perm (Fin n)) :
    radius c (k ∘ π) = radius c k := by
  rw [radius, centred_perm, radius]
  exact congrArg (c.length * ·) (Equiv.sum_comp π (fun j => ‖centred k j‖))

theorem shape_perm (k : Shell n) (π : Equiv.Perm (Fin n)) :
    shape (k ∘ π) = shape k ∘ π := by
  unfold shape
  rw [centred_perm]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun j => ‖centred k j‖)]
  rfl

theorem halfDensity_perm (c : Constants) (k : Shell n) (π : Equiv.Perm (Fin n)) :
    EmissionProfile.halfDensity c (k ∘ π) = EmissionProfile.halfDensity c k := by
  change Real.sqrt (polygonDensity c _ (radius c (k ∘ π)) 1 _) = _
  rw [momentum_perm, radius_perm, shape_perm]
  have h (a : ℝ) : partnerPolygon c (Body.momentum c k) a 1 (shape k ∘ π) =
      partnerPolygon c (Body.momentum c k) a 1 (shape k) ∘ π := rfl
  unfold EmissionProfile.halfDensity polygonDensity
  simp_rw [h, energy_perm]
  rfl

theorem momentum_neg (c : Constants) (k : Shell n) :
    Body.momentum c (-k) = -Body.momentum c k := by
  simp only [Body.momentum, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

theorem energy_neg (c : Constants) (k : Shell n) :
    Body.energy c (-k) = Body.energy c k := by
  simp only [Body.energy, frequency, Pi.neg_apply, norm_neg]

theorem centred_neg (k : Shell n) : centred (-k) = -centred k := by
  funext j
  simp only [centred, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  abel

theorem radius_neg (c : Constants) (k : Shell n) : radius c (-k) = radius c k := by
  simp only [radius, centred_neg, Pi.neg_apply, norm_neg]

theorem shape_neg (k : Shell n) : shape (-k) = -shape k := by
  funext j
  simp only [shape, centred_neg, Pi.neg_apply, norm_neg, smul_neg]

theorem halfDensity_neg (c : Constants) (k : Shell n) :
    EmissionProfile.halfDensity c (-k) = EmissionProfile.halfDensity c k := by
  change Real.sqrt (polygonDensity c _ (radius c (-k)) 1 _) = _
  rw [momentum_neg, radius_neg, shape_neg]
  have hp (a : ℝ) : partnerPolygon c (-Body.momentum c k) a 1 (-shape k) =
      -partnerPolygon c (Body.momentum c k) a 1 (shape k) := by
    funext j
    ext i
    simp only [partnerPolygon, WithLp.ofLp_toLp, Pi.neg_apply, Matrix.one_mulVec]
    change (-(Body.momentum c k).ofLp i / n + a * -(shape k j).ofLp i) / c.length =
      -(((Body.momentum c k).ofLp i / n + a * (shape k j).ofLp i) / c.length)
    ring
  unfold EmissionProfile.halfDensity polygonDensity
  simp_rw [hp, energy_neg]
  rfl

end QG.Scalar.Microscopic.StoredPartnerGeometry
