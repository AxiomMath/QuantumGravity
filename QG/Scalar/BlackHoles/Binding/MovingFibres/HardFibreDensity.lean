import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
import QG.Canonical.BlackHoles.ReserveFibre

/-! A physical half-density is obtained by cancelling the moving radial
Jacobian against the unit-energy rest fibre. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (centred shape)
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Binding.HardFibreDensity

open private vacancyRadialPower vacancyMovingSlope vacancyMovingSlope_eq_deriv
  vacancyDirection_shape vacancyMovingAtTotals_sections vacancyMovingDensity_sections
  lintegral_vacancyMovingFibre coareaLength_pos coareaEnergy_eq coareaEnergy_continuous
  vacancyRestDensity_single_measurable vacancyRestAtEnergy_measurable vacancyRestClose_smul
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-- Energy of the centred tuple without a change of normalization. -/
def centredEnergy (c : Constants) {n : ℕ} (k : Shell (n + 1)) : ℝ :=
  Body.energy c (centred k)

/-- Derivative of physical energy along the ray through the centred tuple
at its current scale. It is independent of the labelled polar chart. -/
def radialDerivative (c : Constants) {n : ℕ} (k : Shell (n + 1)) : ℝ :=
  c.length * ∑ i, ⟪k i, centred k i⟫_ℝ / ‖k i‖

/-- Ratio of the rest unit-energy angular density to the physical moving
fibre density, including the three Cartesian momentum coordinates. -/
def jacobianCorrection (c : Constants) {n : ℕ} (k : Shell (n + 1)) : ℝ :=
  c.length ^ 3 * radialDerivative c k / (centredEnergy c k) ^ (vacancyRadialPower n + 1)

private theorem centred_moved (c : Constants) {n : ℕ} (p : Space3)
    (t : ℝ) (y : Shell (n + 1)) (hy : ∑ i, y i = 0) :
    centred (vacancyMoved c p t y) = t • y := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs : ∑ i, vacancyMoved c p t y i = ((n + 1 : ℕ) : ℝ) • vacancyCentre c p n := by
    simp only [vacancyMoved, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.smul_sum, hy, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  funext i
  change vacancyMoved c p t y i - (((n + 1 : ℕ) : ℝ))⁻¹ •
    (∑ j, vacancyMoved c p t y j) = t • y i
  rw [hs, smul_smul, inv_mul_cancel₀ hn, one_smul]
  exact add_sub_cancel_left _ _

private theorem derivative_atTotals {c : Constants} {n : ℕ} (z : ℝ × Space3)
    (u : VacancyDirection n) :
    radialDerivative c (vacancyMovingAtTotals c z u) =
      vacancyMovingRadius c z u * vacancyMovingSlope c (vacancyRestClose u.val)
        (vacancyMovingAtTotals c z u) := by
  let t := vacancyMovingRadius c z u
  let y := vacancyRestClose u.val
  have hy : ∑ i, y i = 0 := vacancyRestClose_sum u.val
  unfold radialDerivative vacancyMovingSlope
  rw [show centred (vacancyMovingAtTotals c z u) = t • y from centred_moved c z.2 t y hy]
  simp only [Pi.smul_apply, real_inner_smul_right, mul_div_assoc, ← Finset.mul_sum]
  ring

private theorem energy_atTotals {c : Constants} {n : ℕ} (z : ℝ × Space3)
    (u : VacancyDirection n) (hz : ‖z.2‖ < z.1) :
    centredEnergy c (vacancyMovingAtTotals c z u) =
      vacancyMovingRadius c z u * vacancyRestRate c u := by
  let t := vacancyMovingRadius c z u
  let y := vacancyRestClose u.val
  have ht : 0 < t := (vacancyMovingRadius_spec c hz u).1
  unfold centredEnergy
  rw [show centred (vacancyMovingAtTotals c z u) = t • y from
    centred_moved c z.2 t y (vacancyRestClose_sum u.val)]
  change Body.energy c (t • y) = t * Body.energy c y
  simp only [coareaEnergy_eq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le, ← Finset.mul_sum]
  ring

/-- The moving fibre Jacobian cancels pointwise at every nondegenerate
physical momentum tuple of fixed total in the interior cone. -/
theorem correction_times_density {c : Constants} {n : ℕ} (z : ℝ × Space3)
    (u : VacancyDirection n) (hz : ‖z.2‖ < z.1)
    (hlegs : ∀ i, vacancyMovingAtTotals c z u i ≠ 0) :
    ENNReal.ofReal ((c.length ^ 3)⁻¹) * vacancyMovingDensity c z u *
      ENNReal.ofReal (jacobianCorrection c (vacancyMovingAtTotals c z u)) =
    vacancyRestDensity c 1 u := by
  let t := vacancyMovingRadius c z u
  let y := vacancyRestClose u.val
  let D := vacancyMovingSlope c y (vacancyMovingAtTotals c z u)
  let A := vacancyRestRate c u
  have hL : 0 < c.length := coareaLength_pos c
  have ht : 0 < t := (vacancyMovingRadius_spec c hz u).1
  have hA : 0 < A := vacancyRestRate_pos c u
  have hD : 0 < D := by
    have h := vacancyMovingEnergy_deriv_ge c z.2 y ht hlegs
    rw [(vacancyMovingRadius_spec c hz u).2] at h
    have hEq : D = deriv (vacancyMovingEnergy c z.2 y) t :=
      vacancyMovingSlope_eq_deriv c z.2 y t hlegs
    rw [hEq]
    exact (div_pos (sub_pos.mpr hz) ht).trans_le h
  rw [vacancyMovingDensity, ite_eq_left (show ‖z.2‖ < z.1 ∧
    ∀ i, vacancyMovingAtTotals c z u i ≠ 0 from ⟨hz, hlegs⟩), jacobianCorrection,
    derivative_atTotals, energy_atTotals z u hz, vacancyRestDensity]
  change ENNReal.ofReal ((c.length ^ 3)⁻¹) * ENNReal.ofReal (t ^ vacancyRadialPower n / D) *
      ENNReal.ofReal (c.length ^ 3 * (t * D) / (t * A) ^ (vacancyRadialPower n + 1)) =
    ENNReal.ofReal ((1 / A) ^ vacancyRadialPower n / A)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (c.length ^ 3)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (c.length ^ 3)⁻¹ * (t ^ vacancyRadialPower n / D))]
  congr 1
  rw [mul_pow, pow_succ t, pow_succ A, div_pow, one_pow]
  field_simp [hL.ne', D, A, hD.ne', hA.ne', ht.ne']


theorem correction_measurable (c : Constants) (n : ℕ) :
    Measurable (jacobianCorrection c (n := n)) := by
  have hsum : Continuous (fun k : Shell (n + 1) => ∑ i, k i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous (centred (n := n + 1)) :=
    continuous_pi fun i => (continuous_apply i).sub (hsum.const_smul (((n + 1 : ℕ) : ℝ)⁻¹))
  have hd : Measurable (radialDerivative c (n := n)) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    have hi : Continuous (fun k : Shell (n + 1) => k i) := continuous_apply i
    exact ((hi.inner (hi.comp hc)).measurable).div hi.norm.measurable
  exact (measurable_const.mul hd).div
    (((coareaEnergy_continuous c _).comp hc).measurable.pow_const _)

private theorem correction_isometry_perm {c : Constants} {n : ℕ}
    (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin (n + 1))) (k : Shell (n + 1)) :
    jacobianCorrection c (fun i => g (k (e i))) = jacobianCorrection c k := by
  have hc : centred (fun i => g (k (e i))) = fun i => g (centred k (e i)) := by
    funext i
    simp only [centred, map_sub, map_smul, map_sum]
    rw [Equiv.sum_comp e (fun j => g (k j))]
  unfold jacobianCorrection radialDerivative centredEnergy
  rw [coareaEnergy_eq, coareaEnergy_eq, hc]
  simp only [g.inner_map_map, g.norm_map, Equiv.sum_comp e (fun i => ‖centred k i‖),
    Equiv.sum_comp e (fun i => ⟪k i, centred k i⟫_ℝ / ‖k i‖)]

/-- Input for the hard tuple cut on the full recoil cone. Its open regular
patch and leg bounds can be supplied independently of the disintegration. -/
structure Patch (c : Constants) (n : ℕ) where
  shapes : Set (Shell (n + 1))
  measurable : MeasurableSet shapes
  invariant : ∀ (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin (n + 1))) y,
    (fun i => g (y (e i))) ∈ shapes ↔ y ∈ shapes
  legs : ∀ k, shape k ∈ shapes → ‖Body.momentum c k‖ < Body.energy c k / 100 →
    ∀ i, frequency c (k i) / Body.energy c k ∈ Ioo (1/10 : ℝ) (15/100)
  mass_pos : 0 < vacancyRestFibre c 1 (shape ⁻¹' shapes)

namespace Patch

variable {c : Constants} {n : ℕ} (P : Patch c n)

private def restShape : Measure (Shell (n + 1)) :=
  Measure.map shape ((vacancyRestFibre c 1).restrict (shape ⁻¹' P.shapes))

private def mass : ℝ≥0∞ := vacancyRestFibre c 1 (shape ⁻¹' P.shapes)

private theorem mass_lt_top : P.mass < ⊤ :=
  (measure_mono (subset_univ _)).trans_lt (vacancyRestFibre_univ_lt_top c (by norm_num))

private def hardCut : Set (Shell (n + 1)) :=
  {k | shape k ∈ P.shapes ∧ ‖Body.momentum c k‖ < Body.energy c k / 100}

private theorem hardCut_measurable : MeasurableSet P.hardCut :=
  (P.measurable.preimage (vacancyShape_measurable _)).inter
    (measurableSet_lt ((measurable_snd.comp (vacancyTotals_measurable c n.succ)).norm)
      ((measurable_fst.comp (vacancyTotals_measurable c n.succ)).div_const _))

/-- Normalized real square root of the physical Jacobian correction. -/
def halfDensity : Shell (n + 1) → ℝ :=
  P.hardCut.indicator fun k => Real.sqrt (jacobianCorrection c k / P.mass.toReal)

theorem halfDensity_measurable : Measurable P.halfDensity :=
  (Real.continuous_sqrt.measurable.comp ((correction_measurable c n).div_const _)).indicator
    P.hardCut_measurable

theorem halfDensity_nonneg (k : Shell (n + 1)) : 0 ≤ P.halfDensity k :=
  Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) k

open private vacancyFrameShape_isometry_perm from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

theorem halfDensity_isometry_perm (g : Space3 ≃ₗᵢ[ℝ] Space3)
    (e : Equiv.Perm (Fin (n + 1))) (k : Shell (n + 1)) :
    P.halfDensity (fun i => g (k (e i))) = P.halfDensity k := by
  have hz : vacancyTotals c (fun i => g (k (e i))) =
      vacancyIsometryTotals g (vacancyTotals c k) := by
    change vacancyTotals c (vacancyShellIsometry g _ (k ∘ e)) = _
    rw [vacancyTotals_isometry, vacancyTotals_perm]
  have ho : (fun i => g (k (e i))) ∈ P.hardCut ↔ k ∈ P.hardCut := by
    change (_ ∧ ‖(vacancyTotals c (fun i => g (k (e i)))).2‖ <
      (vacancyTotals c (fun i => g (k (e i)))).1 / 100) ↔ _
    rw [hz, vacancyFrameShape_isometry_perm, P.invariant]
    change (_ ∧ ‖g (Body.momentum c k)‖ < Body.energy c k / 100) ↔ _
    rw [g.norm_map]
    rfl
  unfold halfDensity
  by_cases h : k ∈ P.hardCut
  · rw [indicator_of_mem (ho.mpr h), indicator_of_mem h, correction_isometry_perm]
  · rw [indicator_of_notMem (ho.not.mpr h), indicator_of_notMem h]

theorem halfDensity_legs {k : Shell (n + 1)} (hk : 0 < P.halfDensity k) :
    ∀ i, frequency c (k i) / Body.energy c k ∈ Ioo (1/10 : ℝ) (15/100) := by
  by_cases h : k ∈ P.hardCut
  · exact P.legs k h.1 h.2
  · rw [halfDensity, indicator_of_notMem h] at hk
    exact (lt_irrefl 0 hk).elim

private theorem sqrt_sq_ofReal (x : ℝ) :
    ENNReal.ofReal (Real.sqrt x ^ 2) = ENNReal.ofReal x := by
  by_cases h : 0 ≤ x
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_pow (by decide),
      ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

private theorem restShape_uncut (z : ℝ × Space3) (hz : ‖z.2‖ < z.1)
    (u : VacancyDirection n) :
    shape (vacancyMovingAtTotals c z u) = shape (vacancyRestAtEnergy c 1 u) := by
  obtain ⟨y, hy, s, t, hs, ht, hrest, hmove⟩ := vacancyDirection_shape c z hz u
  have hd : 0 < z.1 := (norm_nonneg _).trans_lt hz
  have hr : vacancyRestAtEnergy c 1 u = z.1⁻¹ • vacancyRestAtEnergy c z.1 u := by
    simp only [vacancyRestAtEnergy, vacancyRestClose_smul, smul_smul, one_div]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  rw [hmove, vacancyMoved_shape c z.2 ht hy, hr, hrest]
  have he : z.1⁻¹ • vacancyMoved c 0 s y = vacancyMoved c 0 (z.1⁻¹ * s) y := by
    funext i
    simp [vacancyMoved, vacancyCentre, Pi.smul_apply, smul_smul]
  rw [he, vacancyMoved_shape c 0 (mul_pos (inv_pos.mpr hd) hs) hy]

private theorem weightedAtTotals (z : ℝ × Space3) (hz : ‖z.2‖ < z.1 / 100)
    (F : Shell (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ k, ENNReal.ofReal (P.halfDensity k ^ 2) * F (shape k) ∂vacancyMovingFibre c z) =
      P.mass⁻¹ * ∫⁻ k in shape ⁻¹' P.shapes, F (shape k) ∂vacancyRestFibre c (n := n) 1 := by
  have hz' : ‖z.2‖ < z.1 := by linarith [norm_nonneg z.2]
  have hMass : 0 < P.mass.toReal := ENNReal.toReal_pos P.mass_pos.ne' P.mass_lt_top.ne
  let G : Shell (n + 1) → ℝ≥0∞ := (shape ⁻¹' P.shapes).indicator (F ∘ shape)
  have hG : Measurable G :=
    (hF.comp (vacancyShape_measurable _)).indicator (P.measurable.preimage (vacancyShape_measurable _))
  have hW : Measurable (fun k : Shell (n + 1) =>
      ENNReal.ofReal (P.halfDensity k ^ 2) * F (shape k)) :=
    (P.halfDensity_measurable.pow_const 2).ennreal_ofReal.mul (hF.comp (vacancyShape_measurable _))
  rw [lintegral_vacancyMovingFibre c z hW]
  have hJ : Measurable (fun u : VacancyDirection n => vacancyMovingDensity c z u *
      (ENNReal.ofReal (P.halfDensity (vacancyMovingAtTotals c z u) ^ 2) *
        F (shape (vacancyMovingAtTotals c z u)))) :=
    (vacancyMovingDensity_sections c z).mul (hW.comp (vacancyMovingAtTotals_sections c z))
  rw [← lintegral_const_mul _ hJ]
  change _ = P.mass⁻¹ * ∫⁻ k in shape ⁻¹' P.shapes, (F ∘ shape) k ∂vacancyRestFibre c (n := n) 1
  have hU : Measurable (fun u : VacancyDirection n => G (vacancyRestAtEnergy c 1 u)) :=
    hG.comp (vacancyRestAtEnergy_measurable c n 1)
  have hR : Measurable (fun u : VacancyDirection n =>
      vacancyRestDensity c 1 u * G (vacancyRestAtEnergy c 1 u)) :=
    (vacancyRestDensity_single_measurable c n 1).mul hU
  rw [← lintegral_indicator (P.measurable.preimage (vacancyShape_measurable _)),
    vacancyRestFibre, lintegral_map hG (vacancyRestAtEnergy_measurable c n 1),
    lintegral_withDensity_eq_lintegral_mul _ (vacancyRestDensity_single_measurable c n 1) hU]
  change _ = P.mass⁻¹ * ∫⁻ u, vacancyRestDensity c 1 u * G (vacancyRestAtEnergy c 1 u)
    ∂vacancyDirectionMeasure n
  rw [← lintegral_const_mul _ hR]
  apply lintegral_congr
  intro u
  let k := vacancyMovingAtTotals c z u
  have hTotals : vacancyTotals c k = z := vacancyMovingAtTotals_eq c hz' u
  have hCone : ‖Body.momentum c k‖ < Body.energy c k / 100 := by
    change ‖(vacancyTotals c k).2‖ < (vacancyTotals c k).1 / 100
    rwa [hTotals]
  have hShape := restShape_uncut (c := c) z hz' u
  change shape k = shape (vacancyRestAtEnergy c 1 u) at hShape
  change ENNReal.ofReal ((c.length ^ 3)⁻¹) * (vacancyMovingDensity c z u *
    (ENNReal.ofReal (P.halfDensity k ^ 2) * F (shape k))) =
    P.mass⁻¹ * (vacancyRestDensity c 1 u * G (vacancyRestAtEnergy c 1 u))
  by_cases hk : shape k ∈ P.shapes
  · have hGk : G (vacancyRestAtEnergy c 1 u) = F (shape k) := by
      have hR : shape (vacancyRestAtEnergy c 1 u) ∈ P.shapes := hShape ▸ hk
      change (shape ⁻¹' P.shapes).indicator (F ∘ shape) (vacancyRestAtEnergy c 1 u) = F (shape k)
      rw [indicator_of_mem (show vacancyRestAtEnergy c 1 u ∈ shape ⁻¹' P.shapes from hR),
        Function.comp_apply, ← hShape]
    have hlegs (i : Fin (n + 1)) : k i ≠ 0 := by
      intro h0
      have h := (P.legs k hk hCone i).1
      norm_num [h0, frequency] at h
    rw [hGk, halfDensity, indicator_of_mem (show k ∈ P.hardCut from ⟨hk, hCone⟩),
      sqrt_sq_ofReal, ENNReal.ofReal_div_of_pos hMass,
      ENNReal.ofReal_toReal P.mass_lt_top.ne]
    calc
      _ = P.mass⁻¹ * ((ENNReal.ofReal ((c.length ^ 3)⁻¹) * vacancyMovingDensity c z u *
          ENNReal.ofReal (jacobianCorrection c k)) * F (shape k)) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := by
        change P.mass⁻¹ * ((ENNReal.ofReal ((c.length ^ 3)⁻¹) * vacancyMovingDensity c z u *
          ENNReal.ofReal (jacobianCorrection c (vacancyMovingAtTotals c z u))) * F (shape k)) = _
        rw [correction_times_density z u hz' hlegs]
  · have hGk : G (vacancyRestAtEnergy c 1 u) = 0 := by
      exact indicator_of_notMem (fun h => hk (hShape.symm ▸ h)) _
    rw [hGk, halfDensity, indicator_of_notMem (show k ∉ P.hardCut from fun h => hk h.1)]
    simp

/-- Restrict the unit-energy angular law to the same regular hard patch
and divide by its finite positive mass. -/
def reference : Measure (Shell (n + 1)) :=
  P.mass⁻¹ • P.restShape

theorem reference_normalized : P.reference univ = 1 := by
  rw [reference, Measure.smul_apply, smul_eq_mul, restShape,
    Measure.map_apply (vacancyShape_measurable _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel P.mass_pos.ne' P.mass_lt_top.ne

/-- Every eligible hard fibre yields the identical normalized shape law. -/
theorem fixedShape (d : ℝ) (p : Space3) (hz : ‖p‖ < d / 100) :
    Measure.map shape ((vacancyMovingFibre c (d, p)).withDensity
      (fun k => ENNReal.ofReal (P.halfDensity k ^ 2))) = P.reference := by
  apply Measure.ext
  intro S hS
  let F : Shell (n + 1) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one (μ := P.reference) hS]
  change ∫⁻ k, F k ∂Measure.map shape ((vacancyMovingFibre c (d, p)).withDensity
    (fun k => ENNReal.ofReal (P.halfDensity k ^ 2))) = ∫⁻ k, F k ∂P.reference
  have hFS : Measurable (fun k : Shell (n + 1) => F (shape k)) :=
    hF.comp (vacancyShape_measurable _)
  rw [lintegral_map hF (vacancyShape_measurable _),
    lintegral_withDensity_eq_lintegral_mul _ (P.halfDensity_measurable.pow_const 2).ennreal_ofReal hFS]
  change (∫⁻ k, ENNReal.ofReal (P.halfDensity k ^ 2) * F (shape k)
    ∂vacancyMovingFibre c (d, p)) = ∫⁻ k, F k ∂P.reference
  rw [P.weightedAtTotals (d, p) hz F hF, reference, lintegral_smul_measure,
    restShape, lintegral_map hF (vacancyShape_measurable _)]
  rfl

end Patch

private theorem graphMeasure (c : Constants) (n : ℕ) [NeZero n] :
    Measure.map (fun k : Shell (n + 1) => (vacancyTotals c k, k)) volume =
      (volume : Measure (ℝ × Space3)).bind
        (fun z => Measure.map (fun k : Shell (n + 1) => (z, k)) (vacancyMovingFibre c z)) := by
  let kernel := fun z : ℝ × Space3 =>
    Measure.map (fun k : Shell (n + 1) => (z, k)) (vacancyMovingFibre c z)
  have hkernel : Measurable kernel := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hm (z : ℝ × Space3) : Measurable (fun k : Shell (n + 1) => (z, k)) :=
      measurable_const.prodMk measurable_id
    simp_rw [kernel, Measure.map_apply (hm _) hS,
      ← lintegral_indicator_one ((hm _) hS)]
    let F : (ℝ × Space3) × Shell (n + 1) → ℝ≥0∞ := S.indicator (fun _ => 1)
    have hF : Measurable F := measurable_const.indicator hS
    change Measurable (fun z => ∫⁻ k, F (z, k) ∂vacancyMovingFibre c z)
    have hJ (z : ℝ × Space3) : Measurable (fun k : Shell (n + 1) => F (z, k)) := hF.comp (hm z)
    simp_rw [lintegral_vacancyMovingFibre c _ (hJ _)]
    exact measurable_const.mul (((vacancyMovingDensity_measurable c n).mul
      (hF.comp (measurable_fst.prodMk (vacancyMovingAtTotals_measurable c n)))).lintegral_prod_right')
  apply Measure.ext
  intro S hS
  let F : (ℝ × Space3) × Shell (n + 1) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS,
    ← lintegral_indicator_one (μ := (volume : Measure (ℝ × Space3)).bind kernel) hS]
  change ∫⁻ k, F k ∂Measure.map (fun k : Shell (n + 1) => (vacancyTotals c k, k)) volume =
    ∫⁻ k, F k ∂(volume : Measure (ℝ × Space3)).bind kernel
  have hm : Measurable (fun k : Shell (n + 1) => (vacancyTotals c k, k)) :=
    (vacancyTotals_measurable c _).prodMk measurable_id
  rw [lintegral_map hF hm,
    Measure.lintegral_bind hkernel.aemeasurable hF.aemeasurable,
    lintegral_vacancyPhysicalGraph c hF]
  apply lintegral_congr
  intro z
  change _ = ∫⁻ e, F e ∂Measure.map (fun k : Shell (n + 1) => (z, k)) (vacancyMovingFibre c z)
  exact (lintegral_map hF (show Measurable (fun k : Shell (n + 1) => (z, k)) from
    measurable_const.prodMk measurable_id)).symm

/-- The frozen physical Lebesgue disintegration and normalized hard-shape
law from any eligible regular patch at the same particle number. -/
def Patch.hardMeasure {c : Constants} {n : ℕ} [NeZero n] (P : Patch c n) :
    QG.Canonical.ReserveFibre.HardMeasure c (n + 1) where
  atTotals := vacancyMovingFibre c
  measurable := vacancyMovingFibre_measurable c n
  totals z := (vacancyMovingFibre_liesOver c n z).mono fun _ h =>
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  disintegration := graphMeasure c n
  reference := P.reference
  normalized := P.reference_normalized
  halfDensity := P.halfDensity
  measurableDensity := P.halfDensity_measurable
  nonnegative := P.halfDensity_nonneg
  permute e k := P.halfDensity_isometry_perm (LinearIsometryEquiv.refl ℝ _) e k
  rotate g k := P.halfDensity_isometry_perm g (Equiv.refl _) k
  patch _ := P.halfDensity_legs
  fixedShape := P.fixedShape

end QG.Scalar.Binding.HardFibreDensity
