import QG.Canonical.BlackHoles.MovingProduct
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyLegMargin

/-! Eight- and nine-leg hard shape geometry on the physical small-recoil cone. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open scoped BigOperators ENNReal Classical

namespace QG.Scalar.Binding.MovingHardGeometry

/-- A near-equal normalized centred shape meets the frozen physical hard-leg
interval throughout the full one-percent recoil cone. -/
theorem hardLeg {n : ℕ} (hn : n = 8 ∨ n = 9) (c : Constants) (k : Shell n)
    (he : shape k ∈ vacancyNearEqual n)
    (hcone : ‖Body.momentum c k‖ < Body.energy c k / 100) (i : Fin n) :
    frequency c (k i) / Body.energy c k ∈ Ioo (1/10 : ℝ) (15/100) := by
  let N : ℝ := n
  let M : Space3 := N⁻¹ • ∑ j, k j
  let s := ∑ j, ‖centred k j‖
  let E := ∑ j, ‖k j‖
  have hN : 0 < N := by rcases hn with h | h <;> simp [N, h]
  have hNrange : 8 ≤ N ∧ N ≤ 9 := by rcases hn with h | h <;> norm_num [N, h]
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hEn : Body.energy c k = c.length * E := by
    simp only [Body.energy, frequency, Finset.mul_sum, E]
  have hp : ‖∑ j, k j‖ < E / 100 := by
    change ‖c.length • ∑ j, k j‖ < Body.energy c k / 100 at hcone
    rw [hEn, norm_smul, Real.norm_of_nonneg hL.le, mul_div_assoc] at hcone
    exact lt_of_mul_lt_mul_left hcone hL.le
  have hE : 0 < E := by linarith only [hp, norm_nonneg (∑ j, k j)]
  have hM : N * ‖M‖ < E / 100 := by
    rw [show ‖M‖ = N⁻¹ * ‖∑ j, k j‖ by
      simp only [M, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]]
    rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hsum : (∑ _ : Fin n, ‖M‖) = N * ‖M‖ := by
    simp [N, nsmul_eq_mul]
  have hlo : E ≤ s + N * ‖M‖ := by
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [centred, sub_add_cancel, M, N] using norm_add_le (centred k j) M
  have hhi : s ≤ E + N * ‖M‖ := by
    rw [← hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => norm_sub_le (k j) M
  have hclose : |s - E| ≤ E / 100 :=
    abs_le.mpr ⟨by linarith only [hlo, hM], by linarith only [hhi, hM]⟩
  have hs : 0 < s := by linarith only [(abs_le.mp hclose).1, hE]
  have hk : k i = s • shape k i + M := by
    have hcent : s • shape k i = centred k i := by
      change s • s⁻¹ • centred k i = centred k i
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [hcent]
    exact (sub_add_cancel _ _).symm
  have hiUpper : ‖k i‖ ≤ s * ‖shape k i‖ + ‖M‖ := by
    nth_rewrite 1 [hk]
    simpa only [norm_smul, Real.norm_of_nonneg hs.le] using norm_add_le (s • shape k i) M
  have hiLower : s * ‖shape k i‖ ≤ ‖k i‖ + ‖M‖ := by
    have hsub : k i - M = s • shape k i := by nth_rewrite 1 [hk]; rw [add_sub_cancel_right]
    simpa only [hsub, norm_smul, Real.norm_of_nonneg hs.le] using norm_sub_le (k i) M
  have hiSmall : (99 / 100 : ℝ) < N * ‖shape k i‖ := by
    rw [mul_comm]
    exact (div_lt_iff₀ hN).1 (he i).1
  have hiBig : N * ‖shape k i‖ < (101 / 100 : ℝ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hN).1 (he i).2
  have hleft : s * (99 / 100 : ℝ) ≤ N * ‖k i‖ + N * ‖M‖ := by
    calc
      _ ≤ s * (N * ‖shape k i‖) := mul_le_mul_of_nonneg_left hiSmall.le hs.le
      _ = N * (s * ‖shape k i‖) := by ring
      _ ≤ N * (‖k i‖ + ‖M‖) := mul_le_mul_of_nonneg_left hiLower hN.le
      _ = _ := mul_add _ _ _
  have hright : N * ‖k i‖ ≤ s * (101 / 100 : ℝ) + N * ‖M‖ := by
    calc
      _ ≤ N * (s * ‖shape k i‖ + ‖M‖) := mul_le_mul_of_nonneg_left hiUpper hN.le
      _ = s * (N * ‖shape k i‖) + N * ‖M‖ := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hiBig.le hs.le) _
  have hleft' : (9701 / 10000 : ℝ) * E ≤ N * ‖k i‖ := by
    linarith only [hleft, (abs_le.mp hclose).1, hM]
  have hright' : N * ‖k i‖ ≤ (10301 / 10000 : ℝ) * E := by
    linarith only [hright, (abs_le.mp hclose).2, hM]
  rw [mem_Ioo, frequency, hEn, mul_div_mul_left _ _ hL.ne',
    lt_div_iff₀ hE, div_lt_iff₀ hE]
  constructor
  · apply (mul_lt_mul_iff_of_pos_left hN).mp
    have hlin := mul_le_mul_of_nonneg_right hNrange.2
      (mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) hE.le)
    linarith only [hlin, hleft', hE]
  · apply (mul_lt_mul_iff_of_pos_left hN).mp
    have hlin := mul_le_mul_of_nonneg_right hNrange.1
      (mul_nonneg (by norm_num : 0 ≤ (15/100:ℝ)) hE.le)
    linarith only [hlin, hright', hE]

open private RawCertificate lengthSq rawShape normalized totalLength rawShape_sum rawShape_norm_sq
  rawShape_total_bound rawShape_orientation norm_normalized normalized_sum normalized_total
  orientation_smul orientation_independent vacancyNearEqual_seed isOpen_forall_finite isOpen_imp
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyShape

open private coareaLength_pos vacancyRestRate_continuous vacancyRestAtEnergy_hits
  vacancyRestAtEnergy_measurable vacancyRestDensity_single_measurable
  vacancyDirection_shape vacancyMovingAtTotals_sections vacancyMovingDensity_sections
  vacancyMovingSlope_eq_deriv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-- The strict hard-shape conditions before imposing zero sum and unit total
length. All labelled quadruples are required to be affine-independent. -/
def regular (n : ℕ) : Set (Shell n) :=
  {y | Pairwise (fun i j => ‖y i‖ ≠ ‖y j‖) ∧
    ∀ a : Fin 4 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)}

theorem regular_isOpen (n : ℕ) : IsOpen (regular n) := by
  have hNorm : IsOpen {y : Shell n | Pairwise (fun i j => ‖y i‖ ≠ ‖y j‖)} := by
    apply isOpen_forall_finite
    intro i
    apply isOpen_forall_finite
    intro j
    apply isOpen_imp
    exact (isClosed_eq (continuous_apply i).norm (continuous_apply j).norm).isOpen_compl
  have hAffine : IsOpen {y : Shell n |
      ∀ a : Fin 4 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)} := by
    apply isOpen_forall_finite
    intro a
    apply isOpen_imp
    exact isOpen_setOfPred_affineIndependent.preimage
      (f := fun y : Shell n => y ∘ a) (continuous_pi fun i => continuous_apply (a i))
  exact hNorm.inter hAffine

/-- The open hard-shape region within the normalized centred configuration space. -/
def patch (n : ℕ) : Set (Shell n) :=
  normalizedShapeSpace n ∩ (vacancyNearEqual n ∩ regular n)

theorem patch_relative_open (n : ℕ) :
    ∃ U, IsOpen U ∧ patch n = normalizedShapeSpace n ∩ U :=
  ⟨_, (vacancyNearEqual_isOpen n).inter (regular_isOpen n), rfl⟩

theorem patch_measurable (n : ℕ) : MeasurableSet (patch n) :=
  (normalizedShapeSpace_closed n).measurableSet.inter
    ((vacancyNearEqual_isOpen n).inter (regular_isOpen n)).measurableSet

theorem hardCount (a : QG.Canonical.MovingProduct.Cell) : a.hardCount = 8 ∨ a.hardCount = 9 := by
  cases h : a.parity <;> simp [QG.Canonical.MovingProduct.Cell.hardCount, h]

/-- The hard region gives the exact frozen shape predicate of a moving cell. -/
theorem patch_hardShape {a : QG.Canonical.MovingProduct.Cell} {y : Shell a.hardCount}
    (hy : y ∈ patch a.hardCount) : QG.Canonical.MovingProduct.hardShape (a := a) y := by
  have h4 : 4 ≤ a.hardCount := by rcases hardCount a with h | h <;> simp [h]
  let i := Fin.castLEEmb h4
  exact ⟨hy.1.1, hy.1.2, hy.2.2.1, ⟨i, i.injective, hy.2.2.2 i i.injective⟩⟩

private theorem shape_preimage_measurable {n : ℕ} {S : Set (Shell n)}
    (hS : ∃ V, IsOpen V ∧ S = normalizedShapeSpace n ∩ V) :
    MeasurableSet (shape ⁻¹' S) := by
  obtain ⟨V, hV, rfl⟩ := hS
  exact (vacancyShape_measurable _)
    ((normalizedShapeSpace_closed _).measurableSet.inter hV.measurableSet)

private theorem restDirection_region (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (n + 1))}
    (hS : ∃ V, IsOpen V ∧ S = normalizedShapeSpace (n + 1) ∩ V)
    (hne : S.Nonempty) :
    IsOpen (vacancyRestAtEnergy c d ⁻¹' (shape ⁻¹' S)) ∧
      (vacancyRestAtEnergy c d ⁻¹' (shape ⁻¹' S)).Nonempty := by
  let q : VacancyDirection n → Shell n := fun u => (d / vacancyRestRate c u) • u.val
  let U := q ⁻¹' vacancyRestBand c 0 (d + 1) S
  have hq : Continuous q :=
    (continuous_const.div (vacancyRestRate_continuous c n)
      (fun u => (vacancyRestRate_pos c u).ne')).smul continuous_subtype_val
  constructor
  · have hpre : vacancyRestAtEnergy c d ⁻¹' (shape ⁻¹' S) = U := by
      ext u
      change shape (vacancyRestAtEnergy c d u) ∈ S ↔
        Body.energy c (vacancyRestClose (q u)) ∈ Ioo 0 (d + 1) ∧ _
      change _ ↔ Body.energy c (vacancyRestAtEnergy c d u) ∈ _ ∧ _
      rw [(vacancyRestAtEnergy_totals c hd.le u).1]
      exact ⟨fun h => ⟨⟨hd, by linarith⟩, h⟩, And.right⟩
    rw [hpre]
    exact (vacancyRestBand_isOpen c le_rfl hS).preimage hq
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨V, _, hSV⟩ := hS
    have hN : y ∈ normalizedShapeSpace (n + 1) := (hSV.subset hy).1
    obtain ⟨u, hu⟩ := vacancyRestAtEnergy_hits c d hN
    refine ⟨u, ?_⟩
    change shape (vacancyRestAtEnergy c d u) ∈ S
    have hrep : (fun i => (d / c.length) • y i) = vacancyMoved c 0 (d / c.length) y := by
      funext i
      simp only [vacancyMoved, vacancyCentre, smul_zero, zero_add]
    rw [hu, hrep, vacancyMoved_shape c 0 (div_pos hd (coareaLength_pos c)) hN]
    exact hy

/-- A nonempty relatively open normalized shape set has positive conditional
measure at any positive rest energy. -/
theorem restFibre_shape_pos (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (n + 1))}
    (hS : ∃ V, IsOpen V ∧ S = normalizedShapeSpace (n + 1) ∩ V)
    (hne : S.Nonempty) : 0 < vacancyRestFibre c d (shape ⁻¹' S) := by
  have ⟨hU, hUn⟩ := restDirection_region c hd hS hne
  have hμ : (vacancyDirectionMeasure n).IsOpenPosMeasure :=
    inferInstanceAs ((volume : Measure (Shell n)).toSphere.IsOpenPosMeasure)
  rw [vacancyRestFibre, Measure.map_apply (vacancyRestAtEnergy_measurable c n d)
    (shape_preimage_measurable hS), withDensity_apply _ hU.measurableSet,
    setLIntegral_pos_iff (vacancyRestDensity_single_measurable c n d)]
  apply (hU.measure_pos (vacancyDirectionMeasure n) hUn).trans_le (measure_mono ?_)
  intro u hu
  refine ⟨ne_of_gt ?_, hu⟩
  rw [vacancyRestDensity, ENNReal.ofReal_pos]
  exact div_pos (pow_pos (div_pos hd (vacancyRestRate_pos c u)) _) (vacancyRestRate_pos c u)

/-- Every nonempty relatively open near-equal hard patch has positive physical
conditional measure at each total in the full one-percent recoil cone. -/
theorem fibre_shape_pos (c : Constants) {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9)
    {z : ℝ × Space3} (hz : ‖z.2‖ < z.1 / 100) {S : Set (Shell (n + 1))}
    (hS : ∃ V, IsOpen V ∧ S = normalizedShapeSpace (n + 1) ∩ V)
    (hne : S.Nonempty) (hnear : S ⊆ vacancyNearEqual (n + 1)) :
    0 < vacancyMovingFibre c z (shape ⁻¹' S) := by
  have hd : 0 < z.1 := by linarith only [hz, norm_nonneg z.2]
  have ht : ‖z.2‖ < z.1 := by linarith only [hz, hd]
  let U := vacancyRestAtEnergy c z.1 ⁻¹' (shape ⁻¹' S)
  have ⟨hU, hUn⟩ := restDirection_region c hd hS hne
  have hpre (u : VacancyDirection n) : shape (vacancyMovingAtTotals c z u) ∈ S ↔ u ∈ U := by
    obtain ⟨y, hy, s, t, hs, htr, hr, hm⟩ := vacancyDirection_shape c z ht u
    change _ ↔ shape (vacancyRestAtEnergy c z.1 u) ∈ S
    rw [hr, hm, vacancyMoved_shape c 0 hs hy, vacancyMoved_shape c z.2 htr hy]
  have hD (u : VacancyDirection n) (hu : u ∈ U) : 0 < vacancyMovingDensity c z u := by
    let k := vacancyMovingAtTotals c z u
    have hk : vacancyTotals c k = z := vacancyMovingAtTotals_eq c ht u
    have hcone : ‖Body.momentum c k‖ < Body.energy c k / 100 := by
      change ‖(vacancyTotals c k).2‖ < (vacancyTotals c k).1 / 100
      rwa [hk]
    have hlegs (i : Fin (n + 1)) : k i ≠ 0 := by
      have hi := (hardLeg hn c k (hnear ((hpre u).mpr hu)) hcone i).1
      intro hi0
      rw [hi0, frequency, norm_zero, mul_zero, zero_div] at hi
      norm_num at hi
    rw [vacancyMovingDensity, ite_eq_left ⟨ht, hlegs⟩, ENNReal.ofReal_pos]
    obtain ⟨hR, hE⟩ := vacancyMovingRadius_spec c ht u
    rw [vacancyMovingAtTotals, vacancyMovingSlope_eq_deriv c z.2 _ _ hlegs]
    apply div_pos (pow_pos hR _)
    apply lt_of_lt_of_le (div_pos (sub_pos.mpr ht) hR)
    have hderiv := vacancyMovingEnergy_deriv_ge c z.2 (vacancyRestClose u.val) hR hlegs
    rwa [hE] at hderiv
  have hEquiv : vacancyMovingAtTotals c z ⁻¹' (shape ⁻¹' S) = U := Set.ext hpre
  have hμ : (vacancyDirectionMeasure n).IsOpenPosMeasure :=
    inferInstanceAs ((volume : Measure (Shell n)).toSphere.IsOpenPosMeasure)
  rw [vacancyMovingFibre, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (vacancyMovingAtTotals_sections c z) (shape_preimage_measurable hS), hEquiv,
    withDensity_apply _ hU.measurableSet]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (coareaLength_pos c) _))).ne' ?_
  apply ne_of_gt
  rw [setLIntegral_pos_iff (vacancyMovingDensity_sections (n := n) c z)]
  apply (hU.measure_pos (vacancyDirectionMeasure n) hUn).trans_le (measure_mono ?_)
  exact fun u hu => ⟨(hD u hu).ne', hu⟩

private def eightRaw : Fin 8 → Fin 3 → ℤ :=
  ![![999, -60, -20], ![771, 632, 12], ![41, 1002, 18], ![-560, 800, -196],
    ![-960, 168, -224], ![-748, -642, 156], ![81, -972, 216], ![376, -928, 38]]

private def nineRaw : Fin 9 → Fin 3 → ℤ :=
  ![![998, -29, 34], ![876, 479, 72], ![162, 969, 202], ![-496, 860, 80],
    ![-960, 224, 168], ![-924, -328, 216], ![-540, -835, -72], ![222, -972, -44],
    ![662, -368, -656]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem eightRaw_cert : RawCertificate eightRaw := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem nineRaw_cert : RawCertificate nineRaw := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def eightLengths : Fin 8 → ℕ := ![1001, 997, 1003, 996, 1000, 998, 999, 1002]
private def nineLengths : Fin 9 → ℕ := ![999, 1001, 1003, 996, 1000, 1004, 997, 998, 1002]

private theorem eightLengths_sq : ∀ i, lengthSq (eightRaw i) = (eightLengths i : ℤ)^2 := by decide
private theorem nineLengths_sq : ∀ i, lengthSq (nineRaw i) = (nineLengths i : ℤ)^2 := by decide

private theorem raw_norm_eq {n : ℕ} {v : Fin n → Fin 3 → ℤ} {L : Fin n → ℕ}
    (h : ∀ i, lengthSq (v i) = (L i : ℤ)^2) (i : Fin n) :
    ‖rawShape v i‖ = L i := by
  have hs := rawShape_norm_sq v i
  rw [h i, Int.cast_pow, Int.cast_natCast] at hs
  exact le_antisymm (le_of_sq_le_sq hs.le (Nat.cast_nonneg _))
    (le_of_sq_le_sq hs.ge (norm_nonneg _))

/-- The explicit normalized eight-leg shape. -/
def eight : Shell 8 := normalized (rawShape eightRaw)

/-- The explicit normalized nine-leg shape. -/
def nine : Shell 9 := normalized (rawShape nineRaw)

private theorem raw_mem_patch {n : ℕ} (hn : 0 < n) {v : Fin n → Fin 3 → ℤ}
    (h : RawCertificate v) : normalized (rawShape v) ∈ patch n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := (mul_pos hn' (by norm_num : (0:ℝ) < 996)).trans_le (rawShape_total_bound h).1
  refine ⟨⟨normalized_sum (rawShape_sum h), normalized_total hL⟩, vacancyNearEqual_seed hn h, ?_⟩
  constructor
  · intro i j hij he
    rw [norm_normalized hL, norm_normalized hL, div_left_inj' hL.ne'] at he
    have hs := congrArg (fun u : ℝ => u ^ 2) he
    rw [rawShape_norm_sq, rawShape_norm_sq] at hs
    exact (h.2.2.1 i j hij).1 (by exact_mod_cast hs)
  · intro a ha
    apply orientation_independent
    change vacancyOrientation (fun i => (totalLength (rawShape v))⁻¹ • rawShape v (a i)) ≠ 0
    rw [orientation_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hL.ne')) (rawShape_orientation h a ha)

theorem eight_mem_patch : eight ∈ patch 8 := raw_mem_patch (by decide) eightRaw_cert

theorem nine_mem_patch : nine ∈ patch 9 := raw_mem_patch (by decide) nineRaw_cert

private theorem rational_coordinates {n : ℕ} {v : Fin n → Fin 3 → ℤ} {d : ℕ}
    (ht : totalLength (rawShape v) = d) :
    ∃ q : Fin n → Fin 3 → ℚ, ∀ i j, (normalized (rawShape v) i).ofLp j = (q i j : ℝ) := by
  refine ⟨fun i j => (v i j : ℚ) / d, fun i j => ?_⟩
  simp [normalized, ht, PiLp.smul_apply, rawShape, div_eq_inv_mul]

theorem eight_rational :
    ∃ q : Fin 8 → Fin 3 → ℚ, ∀ i j, (eight i).ofLp j = (q i j : ℝ) := by
  apply rational_coordinates (d := 7996)
  unfold totalLength
  simp only [raw_norm_eq eightLengths_sq]
  exact_mod_cast (show (∑ i, eightLengths i) = 7996 by decide)

theorem nine_rational :
    ∃ q : Fin 9 → Fin 3 → ℚ, ∀ i j, (nine i).ofLp j = (q i j : ℝ) := by
  apply rational_coordinates (d := 9000)
  unfold totalLength
  simp only [raw_norm_eq nineLengths_sq]
  exact_mod_cast (show (∑ i, nineLengths i) = 9000 by decide)

theorem patch_nonempty {n : ℕ} (hn : n = 8 ∨ n = 9) : (patch n).Nonempty := by
  rcases hn with rfl | rfl
  · exact ⟨eight, eight_mem_patch⟩
  · exact ⟨nine, nine_mem_patch⟩

/-- The concrete hard patch has positive mass on every physical fibre of
either allowed count throughout the full one-percent recoil cone. -/
theorem patch_fibre_pos (c : Constants) {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9)
    {z : ℝ × Space3} (hz : ‖z.2‖ < z.1 / 100) :
    0 < vacancyMovingFibre c z (shape ⁻¹' patch (n + 1)) :=
  fibre_shape_pos c hn hz (patch_relative_open _) (patch_nonempty hn) fun _ hy => hy.2.1

end QG.Scalar.Binding.MovingHardGeometry
