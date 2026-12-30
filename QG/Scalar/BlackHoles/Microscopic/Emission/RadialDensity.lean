import QG.Canonical.BlackHoles.EmissionProfile
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameCoefficientMeasure

/-! Compare the actual pointwise coarea density of the free-leg radial
chart with the canonical polygon half-density. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.BindingRanges
open QG.Canonical
open QG.Scalar.Binding
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Microscopic

open private coareaLength_pos coareaEnergy_eq vacancyMovingSlope vacancyMovingSlope_eq_deriv
  vacancyMovingEnergy_contDiffAt vacancyRadialPower
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

private theorem centred_moved {n : ℕ} (c : Constants) (p : Space3) (b : ℝ)
    {y : Shell (n + 1)} (hy : ∑ i, y i = 0) :
    centred (vacancyMoved c p b y) = b • y := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hsum : ∑ i, vacancyMoved c p b y i = ((n + 1 : ℕ) : ℝ) • vacancyCentre c p n := by
    simp only [vacancyMoved, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.smul_sum, hy, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  funext i
  change vacancyMoved c p b y i - (((n + 1 : ℕ) : ℝ))⁻¹ •
    (∑ j, vacancyMoved c p b y j) = b • y i
  rw [hsum, smul_smul, inv_mul_cancel₀ hn, one_smul]
  exact add_sub_cancel_left _ _

private theorem shape_moved_scaled {n : ℕ} (c : Constants) (p : Space3) {R : ℝ}
    (hr : 0 < R) {y : Shell (n + 1)} (hy : ∑ i, y i = 0)
    (ha : 0 < ∑ i, ‖y i‖) :
    BindingRanges.shape (vacancyMoved c p R y) = (∑ i, ‖y i‖)⁻¹ • y := by
  have hcenter := centred_moved c p R hy
  have hs : ∑ i, ‖centred (vacancyMoved c p R y) i‖ = R * ∑ i, ‖y i‖ := by
    rw [hcenter]
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, Finset.mul_sum]
  unfold BindingRanges.shape
  rw [hs, hcenter]
  funext i
  simp only [Pi.smul_apply, smul_smul]
  congr 1
  field_simp [hr.ne', ha.ne']

/-- The factor used in the comparison of densities can be evaluated from
the full shape, independently of the physical energy and momentum. -/
theorem restRate_eq_fullShape (c : Constants) {n : ℕ} {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    vacancyRestRate c u = c.length /
      ‖fun i : Fin n => BindingRanges.shape (vacancyMovingAtTotals c z u) i.castSucc‖ := by
  let y := vacancyRestClose u.val
  let a := ∑ i, ‖y i‖
  have hr := (vacancyMovingRadius_spec c hz u).1
  have hrate : vacancyRestRate c u = c.length * a := coareaEnergy_eq c y
  have hpos : 0 < c.length * a := hrate ▸ vacancyRestRate_pos c u
  have ha : 0 < a := pos_of_mul_pos_right hpos (coareaLength_pos c).le
  have hshape : BindingRanges.shape (vacancyMovingAtTotals c z u) = a⁻¹ • y :=
    shape_moved_scaled c z.2 hr (vacancyRestClose_sum u.val) ha
  have hfree : (fun i : Fin n => BindingRanges.shape (vacancyMovingAtTotals c z u) i.castSucc) =
      a⁻¹ • u.val := by
    rw [hshape]
    funext i
    simp only [Pi.smul_apply, y, vacancyRestClose, Fin.snoc_castSucc]
  have hu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  rw [hrate, hfree, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hu, mul_one,
    div_inv_eq_mul]

private theorem polygon_eq_moved {n : ℕ} (c : Constants) (p : Space3) (ρ : ℝ)
    (y : Shell (n + 1)) {a : ℝ} (ha : a ≠ 0) :
    BodyPlacement.partnerPolygon c p ρ 1 (a⁻¹ • y) =
      vacancyMoved c p (ρ / (c.length * a)) y := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext i j
  change ((p j / ((n + 1 : ℕ) : ℝ) + ρ * (1 : Mat3).mulVec ((a⁻¹ • y) i) j) / c.length) =
    ((((n + 1 : ℕ) : ℝ) * c.length)⁻¹) * p j + (ρ / (c.length * a)) * y i j
  rw [Matrix.one_mulVec]
  change ((p j / ((n + 1 : ℕ) : ℝ) + ρ * (a⁻¹ * y i j)) / c.length) = _
  field_simp [(coareaLength_pos c).ne', ha, hn]

/-- In the regular timelike radial chart the squared canonical half-density
is the pointwise free-leg density times a factor depending only on the
direction and the particle count. -/
theorem halfDensity_sq_atTotals (c : Constants) {n : ℕ} (hn : 0 < n)
    {z : ℝ × Space3} (hz : ‖z.2‖ < z.1) (u : VacancyDirection n)
    (hlegs : ∀ i, vacancyMovingAtTotals c z u i ≠ 0) :
    (EmissionProfile.halfDensity c (vacancyMovingAtTotals c z u)) ^ 2 =
      vacancyRestRate c u ^ (3 * n) * (vacancyMovingDensity c z u).toReal := by
  let y := vacancyRestClose u.val
  let a := ∑ i, ‖y i‖
  let R := vacancyMovingRadius c z u
  let k := vacancyMovingAtTotals c z u
  let A := c.length * a
  have hp : 0 < A := by
    change 0 < c.length * ∑ i, ‖y i‖
    rw [← coareaEnergy_eq]
    exact vacancyRestRate_pos c u
  have ha : 0 < a := pos_of_mul_pos_right hp (coareaLength_pos c).le
  obtain ⟨hr, hval⟩ := vacancyMovingRadius_spec c hz u
  have hcenter : centred k = R • y := centred_moved c z.2 R (vacancyRestClose_sum u.val)
  have hs : ∑ i, ‖centred k i‖ = R * a := by
    rw [hcenter]
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ R from hr.le), Finset.mul_sum, a]
  have hy : BindingRanges.shape k = a⁻¹ • y :=
    shape_moved_scaled c z.2 hr (vacancyRestClose_sum u.val) ha
  have hm : Body.momentum c k = z.2 := congrArg Prod.snd (vacancyMovingAtTotals_eq c hz u)
  have he : (fun s => Body.energy c (BodyPlacement.partnerPolygon c z.2 s 1 (BindingRanges.shape k))) =
      (fun s => vacancyMovingEnergy c z.2 y (s / A)) := by
    funext s
    rw [hy, polygon_eq_moved c z.2 s y ha.ne']
    rfl
  have hρ : c.length * (∑ i, ‖centred k i‖) = A * R := by
    rw [hs]
    unfold A
    ring
  let slope := vacancyMovingSlope c y k
  have hD : HasDerivAt (vacancyMovingEnergy c z.2 y) slope R := by
    have hd := vacancyMovingEnergy_contDiffAt c z.2 y hlegs
    rw [show slope = deriv (vacancyMovingEnergy c z.2 y) R from
      vacancyMovingSlope_eq_deriv c z.2 y R hlegs]
    exact (hd.differentiableAt one_ne_zero).hasDerivAt
  have hslope : 0 < slope := by
    rw [hD.deriv.symm]
    exact (div_pos (sub_pos.mpr (hval ▸ hz)) hr).trans_le
      (vacancyMovingEnergy_deriv_ge c z.2 y hr hlegs)
  have hlin : HasDerivAt (fun s : ℝ => s / A) A⁻¹ (A * R) := by
    simpa only [div_eq_mul_inv, one_mul, id_eq] using (hasDerivAt_id (A * R)).mul_const A⁻¹
  have heval : A * R / A = R := by field_simp
  have hD' : HasDerivAt (vacancyMovingEnergy c z.2 y) slope (A * R / A) := heval.symm ▸ hD
  have hd' : deriv (fun s => vacancyMovingEnergy c z.2 y (s / A)) (A * R) = slope / A := by
    simpa only [Function.comp_def, div_eq_mul_inv] using (hD'.comp (A * R) hlin).deriv
  have hc : vacancyRestRate c u = A := coareaEnergy_eq c y
  change (EmissionProfile.halfDensity c k)^2 = _
  unfold EmissionProfile.halfDensity BodyPlacement.polygonDensity
  simp only [hm, hρ, he]
  rw [hd', Real.sq_sqrt (by positivity), hc, vacancyMovingDensity,
    ite_eq_left ⟨hz, hlegs⟩, vacancyRadialPower_eq, ENNReal.toReal_ofReal (by positivity)]
  change (A * R) ^ (3 * (n + 1) - 4) / (slope / A) = A ^ (3 * n) * (R ^ (3 * n - 1) / slope)
  have hpow : 3 * (n + 1) - 4 = 3 * n - 1 := by omega
  have hsucc : 3 * n = (3 * n - 1) + 1 := by omega
  have hA : A ^ (3 * n) = A ^ (3 * n - 1) * A :=
    (congrArg (fun j : ℕ => A ^ j) hsucc).trans (pow_succ A _)
  rw [hpow, mul_pow, hA]
  field_simp [hp.ne', hslope.ne']

/-- A pointwise inverse square-root density leaves only the factor that
depends on direction, for any coefficient at the actual physical point. -/
theorem halfDensity_pointwise_compensation (c : Constants) {n : ℕ} (hn : 0 < n)
    {z : VacancyTotals} (hz : ‖z.2‖ < z.1) (u : VacancyDirection n)
    (hlegs : ∀ i, vacancyMovingAtTotals c z u i ≠ 0) (f : ℂ) :
    (EmissionProfile.halfDensity c (vacancyMovingAtTotals c z u) : ℂ) *
        ((Real.sqrt ((vacancyMovingDensity c z u).toReal⁻¹) : ℂ) * f) =
      (Real.sqrt (vacancyRestRate c u ^ (3 * n)) : ℂ) * f := by
  let k := vacancyMovingAtTotals c z u
  let D := (vacancyMovingDensity c z u).toReal
  have hD : 0 < D := by
    obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c hz u
    have hSlope := vacancyMovingEnergy_deriv_ge c z.2 (vacancyRestClose u.val) hr hlegs
    rw [he] at hSlope
    change 0 < (vacancyMovingDensity c z u).toReal
    unfold vacancyMovingDensity
    rw [ite_eq_left ⟨hz, hlegs⟩, vacancyMovingAtTotals,
      vacancyMovingSlope_eq_deriv c z.2 _ _ hlegs]
    have h := div_pos (pow_pos hr (vacancyRadialPower n))
      ((div_pos (sub_pos.mpr hz) hr).trans_le hSlope)
    rw [ENNReal.toReal_ofReal h.le]
    exact h
  have hR : 0 ≤ vacancyRestRate c u ^ (3 * n) := pow_nonneg (vacancyRestRate_pos c u).le _
  have hhalf : EmissionProfile.halfDensity c k = Real.sqrt (vacancyRestRate c u ^ (3 * n) * D) := by
    have h := halfDensity_sq_atTotals c hn hz u hlegs
    rw [← h, Real.sqrt_sq (show 0 ≤ EmissionProfile.halfDensity c k from Real.sqrt_nonneg _)]
  change (EmissionProfile.halfDensity c k : ℂ) * ((Real.sqrt (D⁻¹) : ℂ) * f) = _
  rw [hhalf, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (mul_nonneg hR hD.le),
    mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]

/-- In the marginally normalized frame wave, the residual factor is exactly the square root
of the pointwise density divided by the marginal density, times the direction-only
normalization. -/
theorem frameWave_halfDensity_atTotals (c : Constants) {m : ℕ} {z : VacancyTotals}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection (m + 1)) {I : Set ℝ}
    {S : Set (Shell (m + 2))} (f : VacancyFrameCoordinates → ℂ)
    (hlegs : ∀ i, vacancyMovingAtTotals c z u i ≠ 0)
    (hk : vacancyMovingAtTotals c z u ∈ vacancyFrameStrip c I S) :
    let k := vacancyMovingAtTotals c z u
    (EmissionProfile.halfDensity c k : ℂ) * vacancyFrameWave c I S f k =
      (Real.sqrt ((vacancyRestRate c u ^ (3 * (m + 1)) * (vacancyMovingDensity c z u).toReal) /
        (vacancyFrameDensity c I S (vacancyFrameCoordinates c k)).toReal) : ℂ) *
        f (vacancyFrameCoordinates c k) := by
  let k := vacancyMovingAtTotals c z u
  dsimp only
  have hnonneg : 0 ≤ EmissionProfile.halfDensity c (vacancyMovingAtTotals c z u) :=
    Real.sqrt_nonneg _
  have hhalf : EmissionProfile.halfDensity c k =
      Real.sqrt (vacancyRestRate c u ^ (3 * (m + 1)) * (vacancyMovingDensity c z u).toReal) := by
    rw [← halfDensity_sq_atTotals c (Nat.succ_pos m) hz u hlegs,
      Real.sqrt_sq hnonneg]
  have hprod : 0 ≤ vacancyRestRate c u ^ (3 * (m + 1)) * (vacancyMovingDensity c z u).toReal :=
    mul_nonneg (pow_nonneg (vacancyRestRate_pos c u).le _) ENNReal.toReal_nonneg
  rw [vacancyFrameWave, indicator_of_mem hk, Function.comp_apply, vacancyFrameNormalize,
    hhalf, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hprod, div_eq_mul_inv]

end QG.Scalar.Microscopic
