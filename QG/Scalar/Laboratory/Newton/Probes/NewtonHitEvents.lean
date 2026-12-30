import QG.Scalar.Integration.LocalTests.RegisteredVisibleCarrier

/-! The one-leg profiles of the physical visible-carrier events. -/

noncomputable section

open MeasureTheory Metric Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open private outerVisibleBand outerVisibleBand_measurable outerVisibleSquare
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private event_Ici_eq_complement from QG.Scalar.Integration.LocalTests.RegisteredVisibleCarrier

set_option autoImplicit false

private abbrev HitRayClass (V : Set Space3) (P : Op completedHilbert → Prop) : Prop :=
  ∀ (A : ShellObservable ℝ) (h : Space3 → ℝ), Measurable h →
    (∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q) →
    ((∃ a, ∀ k ∈ V, h k = a) ∨ ∀ t : ℝ, ∀ᵐ k ∂volume, k ∈ V → h k ≠ t) →
    ∀ s, P ((A.spectral completedSectors).P (Iic s))

private def HitRayProfile (V : Set Space3) (A : ShellObservable ℝ) : Prop :=
  ∃ h : Space3 → ℝ, Measurable h ∧
    (∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q) ∧
    ((∃ a, ∀ k ∈ V, h k = a) ∨ ∀ t : ℝ, ∀ᵐ k ∂volume, k ∈ V → h k ≠ t)

private theorem hit_ray_lower {V : Set Space3} {P : Op completedHilbert → Prop}
    (ray : HitRayClass V P) {A : ShellObservable ℝ} (hA : HitRayProfile V A) (s : ℝ) :
    P ((A.spectral completedSectors).P (Iic s)) := by
  obtain ⟨h, hm, hAdd, hV⟩ := hA
  exact ray A h hm hAdd hV s

private def hitNegObservable (A : ShellObservable ℝ) : ShellObservable ℝ where
  value n k := -A.value n k
  measurable n := (A.measurable n).neg
  perm n π k := congrArg Neg.neg (A.perm n π k)

private theorem hit_ray_upper {V : Set Space3} {P : Op completedHilbert → Prop}
    (ray : HitRayClass V P) {A : ShellObservable ℝ} (hA : HitRayProfile V A) (s : ℝ) :
    P ((A.spectral completedSectors).P (Ici s)) := by
  have hEq : (A.spectral completedSectors).P (Ici s) =
      ((hitNegObservable A).spectral completedSectors).P (Iic (-s)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [A.spectral_event completedSectors (Ici s) measurableSet_Ici n v,
      (hitNegObservable A).spectral_event completedSectors (Iic (-s)) measurableSet_Iic n v]
      with k hPos hNeg
    rw [hPos, hNeg]
    simp only [hitNegObservable, mem_Ici, mem_Iic, neg_le_neg_iff]
  rw [hEq]
  obtain ⟨h, hm, hAdd, hV⟩ := hA
  refine ray (hitNegObservable A) (fun k => -h k) hm.neg ?_ ?_ (-s)
  · intro n p q
    change -A.value (1+n) (Fin.append p q) = -h (p 0) + -A.value n q
    rw [hAdd, neg_add]
  · rcases hV with ⟨a, ha⟩ | ha
    · exact Or.inl ⟨-a, fun k hk => congrArg Neg.neg (ha k hk)⟩
    · exact Or.inr fun t => (ha (-t)).mono fun k hNe hk hEq => hNe hk (neg_eq_iff_eq_neg.mp hEq)

private theorem hit_ray_strict_lower {V : Set Space3} {P : Op completedHilbert → Prop}
    (ray : HitRayClass V P) (compl : ∀ X, P X → P (1-X))
    {A : ShellObservable ℝ} (hA : HitRayProfile V A) (s : ℝ) :
    P ((A.spectral completedSectors).P (Iio s)) := by
  simpa only [event_Ici_eq_complement, sub_sub_cancel] using compl _ (hit_ray_upper ray hA s)

private theorem hit_sum_append (h : Space3 → ℝ) (n : ℕ) (p : Shell 1) (q : Shell n) :
    (∑ j : Fin (1+n), h ((Fin.append p q) j)) = h (p 0) + ∑ j : Fin n, h (q j) := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]

private theorem hit_frequency_ae_ne (c : Constants) (a : ℝ) :
    ∀ᵐ k : Space3 ∂volume, frequency c k ≠ a := by
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hSet : {k : Space3 | frequency c k = a} = sphere 0 (a / c.length) := by
    ext k
    change c.length * ‖k‖ = a ↔ k ∈ sphere 0 (a / c.length)
    rw [mem_sphere, dist_zero_right, eq_div_iff hLength.ne', mul_comm]
  exact ae_iff.mpr (by simpa only [not_not, hSet] using Measure.addHaar_sphere volume (0 : Space3) (a / c.length))

private theorem hit_visible_energy_profile (c : Constants) {V : Set Space3} (cut : ℝ)
    (hcut : ∀ k ∈ V, cut ≤ frequency c k) : HitRayProfile V (rareReturn_outerVisibleObservable c cut) := by
  let h (k : Space3) := if cut ≤ frequency c k then frequency c k else 0
  have hm : Measurable (frequency c) := measurable_const.mul continuous_norm.measurable
  refine ⟨h, hm.ite (measurableSet_le measurable_const hm) measurable_const, hit_sum_append h, Or.inr ?_⟩
  intro a
  exact (hit_frequency_ae_ne c a).mono fun k hNe hk => by simpa only [h, hcut k hk, ite_true] using hNe

private theorem hit_visible_square_profile (c : Constants) (i : ℕ) {V : Set Space3}
    (hV : V ⊆ outerVisibleBand c i) : HitRayProfile V (outerVisibleSquare c i) := by
  let h (k : Space3) := if k ∈ outerVisibleBand c i then frequency c k ^ 2 else 0
  have hm : Measurable (frequency c) := measurable_const.mul continuous_norm.measurable
  refine ⟨h, (hm.pow_const 2).ite (outerVisibleBand_measurable c i) measurable_const,
    hit_sum_append h, Or.inr ?_⟩
  intro a
  filter_upwards [hit_frequency_ae_ne c (Real.sqrt a)] with k hNe hk hEq
  have hNonneg : 0 ≤ frequency c k := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hSq : frequency c k ^ 2 = a := by simpa only [h, hV hk, ite_true] using hEq
  exact hNe (by rw [← hSq, Real.sqrt_sq hNonneg])

private theorem hit_visible_count_profile (c : Constants) (i : ℕ) {V : Set Space3}
    (hV : V ⊆ outerVisibleBand c i) :
    HitRayProfile V (relativeEntry_countBandNumber (outerVisibleBand c i) (outerVisibleBand_measurable c i)) := by
  let h (k : Space3) : ℝ := if k ∈ outerVisibleBand c i then 1 else 0
  refine ⟨h, measurable_const.ite (outerVisibleBand_measurable c i) measurable_const,
    hit_sum_append h, Or.inl ⟨1, fun k hk => ite_eq_left (hV hk)⟩⟩

end QG.Scalar.Laboratory
