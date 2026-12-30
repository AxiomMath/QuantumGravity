import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Volume V, neutrality at polynomial cost. Quantitative mass for a product neighborhood
in the physical rotation group and translation space. -/

noncomputable section

open QG.ScalarModel Set MeasureTheory Metric
open QG.Scalar.Binding.PressureFillingMomentumBump QG.Scalar.Binding.PressureFillingMomentumTrace
open QG.Scalar.Binding.PressureFillingNeutralSpectral
open scoped Matrix ENNReal Convolution InnerProductSpace FourierTransform

namespace QG.Scalar.Binding.PressureFillingNeutralNeighbourhood

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Entries" => Fin 3 → Fin 3 → ℝ

private def entries (g : VacancySO3) : Entries := fun i j => g.val i j

private theorem entries_measurable : Measurable entries :=
  (Matrix.ofMeasurableEquiv (Fin 3) (Fin 3) ℝ).symm.measurable.comp measurable_subtype_coe

/-- Entrywise maximum-distance neighborhood of the identity rotation. -/
def rotationNeighbourhood (a : ℝ) : Set VacancySO3 :=
  {g | ‖entries g - (fun i j => (1 : Mat) i j)‖ < a}

theorem rotationNeighbourhood_measurable (a : ℝ) : MeasurableSet (rotationNeighbourhood a) :=
  measurableSet_lt (entries_measurable.sub_const _).norm measurable_const

private theorem rotation_entry_bound (g : VacancySO3) (i j : Fin 3) : |g.val i j| ≤ 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  have hcol : ∑ k, (g.val k j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrArg (fun A : Mat => A j j) h
  have hle : (g.val i j) ^ 2 ≤ 1 := hcol ▸
    Finset.single_le_sum (f := fun k => (g.val k j) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).mp hle

open scoped Matrix.Norms.Elementwise in
private theorem rotation_norm_bound (g : VacancySO3) : ‖entries g‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun i j => rotation_entry_bound g i j

open scoped Matrix.Norms.Elementwise in
private theorem left_mul_matrix_bound (g : VacancySO3) (A : Mat) : ‖g.val * A‖ ≤ 3 * ‖A‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc
    _ ≤ ∑ k, |g.val i k * A k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, ‖A‖ := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (rotation_entry_bound g i k) |>.trans
        (Matrix.norm_entry_le_entrywise_sup_norm A)
    _ = _ := by simp

open scoped Matrix.Norms.Elementwise in
private theorem near_of_common_center {a : ℝ} {A : Entries} {g h : VacancySO3}
    (hg : dist A (entries g) < a / 6) (hh : dist A (entries h) < a / 6) :
    g⁻¹ * h ∈ rotationNeighbourhood a := by
  have he : (g⁻¹ * h).val - (1 : Mat) = (g⁻¹).val * (h.val - g.val) := by
    rw [Matrix.mul_sub]
    have hm : (g⁻¹).val * g.val = (1 : Mat) := congrArg Subtype.val (inv_mul_cancel g)
    rw [hm]
    rfl
  change ‖(g⁻¹ * h).val - (1 : Mat)‖ < a
  rw [he]
  have hsum : ‖h.val - g.val‖ ≤ dist A (entries h) + dist A (entries g) := by
    rw [Matrix.norm_def]
    change ‖entries h - entries g‖ ≤ _
    rw [← dist_eq_norm]
    exact dist_triangle_left (entries h) (entries g) A
  exact (left_mul_matrix_bound g⁻¹ _).trans_lt (by linarith)

private theorem matrix_finrank : Module.finrank ℝ Entries = 9 := by
  change Module.finrank ℝ Mat = 9
  simp [Module.finrank_matrix]

/-- Normalized SO(3) Haar mass at least `(a/12)^9` for `0 < a ≤ 1`.
The exponent comes from the nine ambient entries. Integrating the incidence
of ambient balls with the group gives the bound without choosing coordinates
on the group or changing its Haar measure. -/
theorem rotationNeighbourhood_mass {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (a / 12) ^ 9 ≤ vacancySO3Haar.real (rotationNeighbourhood a) := by
  let S : Set (Entries × VacancySO3) := {p | dist p.1 (entries p.2) < a / 6}
  let W := ball (0 : Entries) 2
  let μ : Measure Entries := volume
  let ν := μ.restrict W
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_fst.dist (entries_measurable.comp measurable_snd)) measurable_const
  have hcut (g : VacancySO3) : ball (entries g) (a / 6) ⊆ W := by
    intro A hA
    rw [mem_ball] at hA
    change dist A (0 : Entries) < 2
    have h := dist_triangle A (entries g) (0 : Entries)
    rw [dist_zero_right, dist_zero_right] at h
    rw [dist_zero_right]
    linarith [rotation_norm_bound g]
  have hsection (A : Entries) : vacancySO3Haar (Prod.mk A ⁻¹' S) ≤
      vacancySO3Haar (rotationNeighbourhood a) := by
    by_cases hex : (Prod.mk A ⁻¹' S).Nonempty
    · obtain ⟨g, hg⟩ := hex
      calc
        _ ≤ vacancySO3Haar ((fun h => g⁻¹ * h) ⁻¹' rotationNeighbourhood a) :=
          measure_mono fun h hh => near_of_common_center hg hh
        _ = _ := measure_preimage_mul vacancySO3Haar _ _
    · rw [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
      exact zero_le
  have hfirst : (ν.prod vacancySO3Haar) S = μ (ball (0 : Entries) (a / 6)) := by
    rw [Measure.prod_apply_symm hS]
    have hsection' (g : VacancySO3) : ν ((fun x => (x,g)) ⁻¹' S) =
        μ (ball 0 (a / 6)) := by
      change μ.restrict W (ball (entries g) (a / 6)) = _
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (hcut g),
        μ.addHaar_ball_of_pos _ (by positivity : 0 < a / 6),
        μ.addHaar_ball_of_pos _ (by positivity : 0 < a / 6)]
    simp only [hsection', lintegral_const, vacancySO3Haar_univ, mul_one]
  have hle : μ (ball (0 : Entries) (a / 6)) ≤
      vacancySO3Haar (rotationNeighbourhood a) * μ (ball 0 2) := by
    rw [← hfirst, Measure.prod_apply hS]
    exact (lintegral_mono hsection).trans_eq (by rw [lintegral_const, Measure.restrict_apply_univ])
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_lt_top.ne) hle
  have hm : 0 < μ.real (ball (0 : Entries) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : Entries) zero_lt_one).ne'
      measure_ball_lt_top.ne
  simp only [μ.addHaar_ball_of_pos _ (by positivity : 0 < a / 6),
    μ.addHaar_ball_of_pos _ (by norm_num : (0 : ℝ) < 2), matrix_finrank,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ (a / 6) ^ 9 by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (2 : ℝ) ^ 9 by positivity)] at hreal
  have hscale : (a / 6) ^ 9 ≤ vacancySO3Haar.real (rotationNeighbourhood a) * 2 ^ 9 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    convert hreal using 1 <;> simp only [measureReal_def] <;> ac_rfl
  calc
    (a / 12) ^ 9 = (a / 6) ^ 9 / (2 : ℝ) ^ 9 := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hscale

private theorem space3Volume_ball {b : ℝ} (hb : 0 < b) :
    (volume : Measure Space3).real (ball 0 b) =
      b ^ 3 * (volume : Measure Space3).real (ball 0 1) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume _ hb, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hb.le _)]

private theorem space3Volume_unit_pos : 0 < (volume : Measure Space3).real (ball 0 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space3) zero_lt_one).ne'
    measure_ball_lt_top.ne

private theorem bump_on_halfradius {r : ℝ} (hr : 0 < r) {x : Space3} (hx : ‖x‖ ≤ r / 2) :
    Real.exp (-2) ≤ momentumBump r x := by
  rw [momentumBump_formula hr]
  simp only [hx.trans_lt (half_lt_self hr), ↓reduceIte, Real.exp_le_exp]
  have ha : ‖x‖ / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  have hb : 0 ≤ ‖x‖ / r := div_nonneg (norm_nonneg _) hr.le
  have hs := pow_le_pow_left₀ hb ha 2
  rw [le_div_iff₀ (by nlinarith : 0 < 1 - (‖x‖ / r) ^ 2)]
  nlinarith

/-- The actual convolution weight is bounded below uniformly on the ball of
radius `r/4`. The coefficient is cubic in the bump radius. -/
theorem momentumWeight_on_quarterradius {r : ℝ} (hr : 0 < r) {x : Space3}
    (hx : ‖x‖ ≤ r / 4) :
    Real.exp (-2) ^ 2 * (r / 4) ^ 3 * (volume : Measure Space3).real (ball 0 1) ≤
      momentumWeight r x := by
  let f := fun y => momentumBump r y * momentumBump r (x - y)
  have hI : Integrable f volume :=
    (momentumBump_hasCompactSupport hr).convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (momentumBump_integrable hr).locallyIntegrable
      (momentumBump_smooth r).continuous x
  have hf : ∀ y, 0 ≤ f y := fun y => mul_nonneg (momentumBump_nonneg r y) (momentumBump_nonneg r _)
  have hlow : ∀ y ∈ ball (0 : Space3) (r / 4), Real.exp (-2) ^ 2 ≤ f y := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    have h₁ : ‖y‖ ≤ r / 2 := by linarith
    have h₂ : ‖x - y‖ ≤ r / 2 := (norm_sub_le _ _).trans (by linarith)
    rw [pow_two]
    exact mul_le_mul (bump_on_halfradius hr h₁) (bump_on_halfradius hr h₂)
      (Real.exp_pos _).le (momentumBump_nonneg _ _)
  change _ ≤ ∫ y, f y
  calc
    _ = ∫ _y in ball (0 : Space3) (r / 4), Real.exp (-2) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, space3Volume_ball (by positivity : 0 < r / 4)]
      ring
    _ ≤ ∫ y in ball (0 : Space3) (r / 4), f y :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hI.integrableOn
        measurableSet_ball hlow
    _ ≤ _ := setIntegral_le_integral hI (ae_of_all _ hf)

/-- Entrywise rotation radius `a` and Euclidean translation radius `b`. -/
def motionNeighbourhood (a b : ℝ) : Set (VacancySO3 × Space3) :=
  rotationNeighbourhood a ×ˢ ball (0 : Space3) b

theorem motionNeighbourhood_measurable (a b : ℝ) : MeasurableSet (motionNeighbourhood a b) :=
  (rotationNeighbourhood_measurable a).prod measurableSet_ball

/-- A lower bound for the weight of the product neighborhood. This retains the
three independent factors from Haar measure, translation volume and the
convolution window. -/
def neighbourhoodWeight (r a b : ℝ) : ℝ :=
  Real.exp (-2) ^ 2 * (r / 4) ^ 3 * (a / 12) ^ 9 * b ^ 3 *
    ((volume : Measure Space3).real (ball 0 1)) ^ 2

theorem neighbourhoodWeight_pos {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    0 < neighbourhoodWeight r a b := by
  unfold neighbourhoodWeight
  have hV := space3Volume_unit_pos
  positivity

theorem neighbourhoodWeight_le_integral {r a b : ℝ} (hr : 0 < r)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ r / 4) :
    neighbourhoodWeight r a b ≤
      ∫ q in motionNeighbourhood a b, momentumWeight r q.2
        ∂(vacancySO3Haar.prod volume) := by
  let V := (volume : Measure Space3).real (ball 0 1)
  let B := Real.exp (-2) ^ 2 * (r / 4) ^ 3 * V
  have hB : 0 ≤ B := by
    have hV : 0 < V := space3Volume_unit_pos
    dsimp only [B]
    positivity
  have hU := momentumWeight_identityMass vacancySO3Haar hr (c := B) (δ := b)
    (fun x hx => momentumWeight_on_quarterradius hr ((mem_ball_zero_iff.mp hx).le.trans hb₁))
    (rotationNeighbourhood_measurable a)
  rw [space3Volume_ball hb] at hU
  change _ ≤ ∫ q in rotationNeighbourhood a ×ˢ ball (0 : Space3) b, momentumWeight r q.2
    ∂(vacancySO3Haar.prod volume)
  calc
    neighbourhoodWeight r a b = B * (a / 12) ^ 9 * (b ^ 3 * V) := by
      unfold neighbourhoodWeight B V
      ring
    _ ≤ _ := le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rotationNeighbourhood_mass ha ha₁) hB)
        (by exact mul_nonneg (pow_nonneg hb.le _) space3Volume_unit_pos.le)) hU

/-- Inverse-polynomial radii `a/K^m`, `b/K^n` cost the explicit exponent
`9m + 3n` at fixed bump radius. -/
theorem neighbourhoodWeight_inversePowers (r a b K : ℝ) (m n : ℕ) :
    neighbourhoodWeight r (a / K ^ m) (b / K ^ n) =
      neighbourhoodWeight r a b / K ^ (9 * m + 3 * n) := by
  unfold neighbourhoodWeight
  rw [show a / K ^ m / 12 = (a / 12) / K ^ m by ring, div_pow (a / 12) (K ^ m) 9, div_pow b (K ^ n) 3,
    ← pow_mul, ← pow_mul, mul_comm m 9, mul_comm n 3, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

section Trace

variable {c : Constants} (X : Realized c) {ι : Type*} [Fintype ι]

private theorem diagonal_ge_half (v w : X.H.E) (hv : ‖v‖ = 1) (hw : ‖w - v‖ ≤ 1 / 2) :
    1 / 2 ≤ (⟪v,w⟫_ℂ).re := by
  have hnorm := (Complex.abs_re_le_norm ⟪v,w - v⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [hv, one_mul] at hnorm
  have hRe : (⟪v,w - v⟫_ℂ).re = (⟪v,w⟫_ℂ).re - (⟪v,v⟫_ℂ).re := by
    rw [inner_sub_right]
    rfl
  rw [hRe] at hnorm
  have hself : (⟪v,v⟫_ℂ).re = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
    change (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 at h
    simpa only [hv, one_pow] using h
  linarith [(abs_le.mp (hnorm.trans hw)).1]

/-- A columnwise bound on the combined unitary offset gives the required
near-identity lower bound for the normalized trace. -/
theorem rotationTrace_ge_half [Nonempty ι] (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    (q : VacancySO3 × Space3)
    (h : ∀ i, ‖rotation X q.1 (translation X q.2 (v i)) - v i‖ ≤ 1 / 2) :
    1 / 2 ≤ rotationTrace X v q := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    1 / 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => diagonal_ge_half X (v i) _ (hv i) (h i)) (inv_nonneg.mpr hn.le)

open scoped Matrix.Norms.Elementwise in
/-- The remaining column inputs are ordinary offset bounds for the true
rotation and translation on each vector. Their prices add on the product
neighborhood because the rotation is unitary. -/
theorem rotationTrace_ge_half_of_offsets [Nonempty ι] (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hprice : A * a + B * b ≤ 1 / 2)
    (hRot : ∀ g ∈ rotationNeighbourhood a, ∀ i,
      ‖rotation X g (v i) - v i‖ ≤ A * ‖g.val - (1 : Mat)‖)
    (hTrans : ∀ z ∈ ball (0 : Space3) b, ∀ i,
      ‖translation X z (v i) - v i‖ ≤ B * ‖z‖)
    (q : VacancySO3 × Space3) (hq : q ∈ motionNeighbourhood a b) :
    1 / 2 ≤ rotationTrace X v q := by
  apply rotationTrace_ge_half X v hv q
  intro i
  have hra : ‖q.1.val - (1 : Mat)‖ ≤ a := (show ‖q.1.val - (1 : Mat)‖ < a from hq.1).le
  have hrb : ‖q.2‖ ≤ b := (mem_ball_zero_iff.mp hq.2).le
  let w := rotation X q.1 (translation X q.2 (v i))
  let u := rotation X q.1 (v i)
  have hunit : ‖w - u‖ = ‖translation X q.2 (v i) - v i‖ := by
    dsimp only [w, u]
    rw [← (rotation X q.1).map_sub, (rotation X q.1).norm_map]
  change ‖w - v i‖ ≤ _
  calc
    ‖w - v i‖ = ‖(w - u) + (u - v i)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - u‖ + ‖u - v i‖ := norm_add_le _ _
    _ ≤ B * b + A * a := by
      rw [hunit]
      exact add_le_add ((hTrans _ hq.2 i).trans (mul_le_mul_of_nonneg_left hrb hB))
        ((hRot _ hq.1 i).trans (mul_le_mul_of_nonneg_left hra hA))
    _ ≤ _ := by simpa only [add_comm] using hprice

/-- The polynomial Haar and spatial mass supply the lower bound in the
original momentum spectral law. The negative trace error is paid against
the full translation weight. A quarter of the explicit neighborhood weight
suffices to pay it and leaves the same lower bound on the spectral mass. -/
theorem rotationTrace_spectral_of_neighbourhood (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    {r a b ε : ℝ} (hr : 0 < r) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ r / 4)
    (hε : 0 ≤ ε) (hneg : ∀ q, ‖q.2‖ < 2 * r → -ε ≤ rotationTrace X v q)
    (hlarge : ∀ q ∈ motionNeighbourhood a b, 1 / 2 ≤ rotationTrace X v q)
    (herror : ε * (∫ z, momentumWeight r z) ≤ neighbourhoodWeight r a b / 4) :
    let w := fun k => ‖𝓕 (fun x => (momentumBump r x : ℂ)) k‖ ^ 2
    let ρ := singletMomentumLaw X v
    let D := ∫ k, w k ∂ρ
    let N := ∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k ∂ρ
    neighbourhoodWeight r a b / 4 ≤ D ∧ N / D ≤ 2 * (324 * r⁻¹ ^ 2) := by
  intro w ρ D N
  let L := neighbourhoodWeight r a b / 4
  have hL : 0 < L := div_pos (neighbourhoodWeight_pos hr ha hb) (by norm_num)
  have hball := neighbourhoodWeight_le_integral hr ha ha₁ hb hb₁
  have hsmall : L ≤ (1 / 2) * (∫ q in motionNeighbourhood a b, momentumWeight r q.2
      ∂(vacancySO3Haar.prod volume)) - ε * (∫ z, momentumWeight r z) := by
    dsimp only [L]
    linarith
  have h := rotationTrace_spectral_normalized X v hv hr hε hneg
    (motionNeighbourhood_measurable a b) hlarge hL hsmall
  change L ≤ D ∧ N / D ≤ 324 * r⁻¹ ^ 2 + ε * (324 * r⁻¹ ^ 2) * (∫ z, momentumWeight r z) / D at h
  refine ⟨h.1, h.2.trans ?_⟩
  let C := 324 * r⁻¹ ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD := hL.trans_le h.1
  have herr : ε * C * (∫ z, momentumWeight r z) / D ≤ C := by
    apply (div_le_iff₀ hD).mpr
    calc
      ε * C * (∫ z, momentumWeight r z) = C * (ε * (∫ z, momentumWeight r z)) := by ring
      _ ≤ C * D := mul_le_mul_of_nonneg_left (herror.trans h.1) hC
  change C + ε * C * (∫ z, momentumWeight r z) / D ≤ 2 * C
  linarith

end Trace

end QG.Scalar.Binding.PressureFillingNeutralNeighbourhood
