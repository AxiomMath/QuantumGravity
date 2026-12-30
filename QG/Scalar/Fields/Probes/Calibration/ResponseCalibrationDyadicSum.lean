import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summation over the physical annuli of the calibration commutator. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition

/-- The half-open physical annulus obtained by scaling one unit annulus. -/
def responseCalibrationPhysicalAnnulus (s : ℝ) (j : ℕ) : Set Space3 :=
  {k | ‖r j • k‖ ∈ Ico s (2 * s)}

theorem responseCalibration_physicalAnnulus_measurable (s : ℝ) (j : ℕ) :
    MeasurableSet (responseCalibrationPhysicalAnnulus s j) := by
  have h : Measurable (fun k : Space3 => r j • k) := by fun_prop
  exact measurableSet_Ico.preimage h.norm

/-- As the physical radius runs over the dyadic grid, one fixed unit annulus
charges each momentum at most once. Adjacent windows share only an excluded
upper endpoint. -/
theorem responseCalibration_physicalAnnulus_disjoint (s : ℝ) :
    Pairwise (fun i j => Disjoint (responseCalibrationPhysicalAnnulus s i)
      (responseCalibrationPhysicalAnnulus s j)) := by
  have hOrder {i j : ℕ} (h : i < j) :
      Disjoint (responseCalibrationPhysicalAnnulus s i)
        (responseCalibrationPhysicalAnnulus s j) := by
    apply Set.disjoint_left.mpr
    intro k hi hj
    change s ≤ ‖r i • k‖ ∧ ‖r i • k‖ < 2 * s at hi
    change s ≤ ‖r j • k‖ ∧ ‖r j • k‖ < 2 * s at hj
    have hR (l : ℕ) : 0 < r l := by unfold r; positivity
    have hd : 2 * r i ≤ r j := by
      rw [show 2 * r i = r (i + 1) by simp [r, pow_succ, mul_comm]]
      exact pow_le_pow_right₀ (by norm_num) h
    rw [norm_smul, Real.norm_of_nonneg (hR i).le] at hi
    rw [norm_smul, Real.norm_of_nonneg (hR j).le] at hj
    have hBound := mul_le_mul_of_nonneg_right hd (norm_nonneg k)
    nlinarith only [hi.1, hj.2, hBound]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hOrder h
  · exact (hOrder h).symm

/-- The exact quantity `r xₛ²` summed over any finite set of physical radii
is bounded by free energy divided by ħ. This holds pointwise on the original
momentum list and uses the unchanged count at each radius. -/
theorem responseCalibration_physicalAnnulus_energySum (c : Constants) (s : ℝ)
    (A : Finset ℕ) (n : ℕ) (k : Shell n) :
    (∑ j ∈ A, s / r j *
      (relativeEntry_countBandNumber (responseCalibrationPhysicalAnnulus s j)
        (responseCalibration_physicalAnnulus_measurable s j)).value n k) ≤
      (freeTotal c.hbar k).1 / c.hbar := by
  classical
  have hRow (j : ℕ) : s / r j *
      (relativeEntry_countBandNumber (responseCalibrationPhysicalAnnulus s j)
        (responseCalibration_physicalAnnulus_measurable s j)).value n k =
        ∑ i : Fin n, if k i ∈ responseCalibrationPhysicalAnnulus s j then s / r j else 0 := by
    change s / r j * (∑ i : Fin n, if k i ∈ responseCalibrationPhysicalAnnulus s j
      then (1 : ℝ) else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : k i ∈ responseCalibrationPhysicalAnnulus s j <;> simp [hi]
  simp_rw [hRow]
  rw [Finset.sum_comm]
  have hFree : (freeTotal c.hbar k).1 / c.hbar = ∑ i : Fin n, ‖k i‖ := by
    rw [freeTotal_time, ← Finset.mul_sum, mul_div_cancel_left₀ _ c.quantum.ne']
  rw [hFree]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ∃ j ∈ A, k i ∈ responseCalibrationPhysicalAnnulus s j
  · obtain ⟨j, hj, hkj⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj (fun l _ hlj => ite_eq_right (fun hkl =>
      Set.disjoint_left.mp (responseCalibration_physicalAnnulus_disjoint s hlj) hkl hkj)),
      ite_eq_left hkj]
    have hr : 0 < r j := by unfold r; positivity
    apply (div_le_iff₀ hr).mpr
    have hs : s ≤ ‖r j • k i‖ := hkj.1
    simpa only [norm_smul, Real.norm_of_nonneg hr.le, mul_comm] using hs
  · calc
      _ = 0 := Finset.sum_eq_zero (fun j hj => ite_eq_right (fun hk => h ⟨j, hj, hk⟩))
      _ ≤ _ := norm_nonneg _

/-- The `e⁻ʲ` error in the commutator remains linear in the available
energy when summed over physical radii, even when many radii use one
stage. A stage pays the whole geometric progression of its active radii. -/
theorem responseCalibration_activeErrorSum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℕ) (stage : ℕ → ℕ) {E : ℝ}, 0 ≤ E →
      (∀ i ∈ A, r i ≤ (stage i : ℝ)^128 * E) →
      (∑ i ∈ A, r i * Real.exp (-(stage i : ℝ))) ≤ C * E := by
  classical
  let weight (j : ℕ) := 2 * ((j : ℝ)^128 * Real.exp (-(j : ℝ)))
  have hw (j : ℕ) : 0 ≤ weight j := by dsimp [weight]; positivity
  have hSummable : Summable weight := by
    have hRatio : ‖Real.exp (-1)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
      norm_num
    convert (summable_pow_mul_geometric_of_norm_lt_one 128 hRatio).mul_left (2 : ℝ) using 1
    ext j
    dsimp [weight]
    rw [← Real.exp_nat_mul, mul_neg_one]
  refine ⟨∑' j, weight j, tsum_nonneg hw, ?_⟩
  intro A stage E hE hAct
  have hGroup (j : ℕ) : (∑ i ∈ A.filter (fun i => stage i = j), r i)
      ≤ 2 * ((j : ℝ)^128 * E) := by
    let F := A.filter (fun i => stage i = j)
    by_cases hF : F.Nonempty
    · let M := F.max' hF
      have hM := Finset.mem_filter.mp (F.max'_mem hF)
      have hIncl : F ⊆ Finset.range (M+1) :=
        fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (F.le_max' i hi))
      calc
        (∑ i ∈ F, r i) ≤ ∑ i ∈ Finset.range (M+1), r i :=
          Finset.sum_le_sum_of_subset_of_nonneg hIncl (fun i _ _ => by unfold r; positivity)
        _ = 2 * r M - 1 := by
          have hGeom := geom_sum_mul (2 : ℝ) (M+1)
          simpa only [r, show (2 : ℝ) - 1 = 1 by norm_num, mul_one, one_mul, pow_succ, mul_comm] using hGeom
        _ ≤ 2 * ((j : ℝ)^128 * E) := by
          have hm := hAct M hM.1
          rw [hM.2] at hm
          linarith
    · change (∑ i ∈ F, r i) ≤ _
      rw [show F = ∅ from Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      positivity
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := A.image stage) (fun i hi => Finset.mem_image_of_mem stage hi)]
  calc
    _ ≤ ∑ j ∈ A.image stage, weight j * E := by
      apply Finset.sum_le_sum
      intro j _
      have hRow : (∑ i ∈ A.filter (fun i => stage i = j), r i * Real.exp (-(stage i : ℝ))) =
          (∑ i ∈ A.filter (fun i => stage i = j), r i) * Real.exp (-(j : ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [hRow]
      exact (mul_le_mul_of_nonneg_right (hGroup j) (Real.exp_nonneg _)).trans_eq (by dsimp [weight]; ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hSummable.sum_le_tsum _ (fun j _ => hw j)) hE

/-- The original `xₛ` assigned to the occupation of one annulus. -/
def responseCalibrationAnnularAmplitude {n : ℕ} (k : Shell n) (s : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (s * (relativeEntry_countBandNumber (responseCalibrationPhysicalAnnulus s j)
    (responseCalibration_physicalAnnulus_measurable s j)).value n k) / r j

/-- The squared annular amplitude charges the exact physical occupation. -/
theorem responseCalibration_annularAmplitude_sq {n : ℕ} (k : Shell n)
    {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    r j * responseCalibrationAnnularAmplitude k s j ^ 2 =
      s / r j * (relativeEntry_countBandNumber (responseCalibrationPhysicalAnnulus s j)
        (responseCalibration_physicalAnnulus_measurable s j)).value n k := by
  classical
  have hr : 0 < r j := by unfold r; positivity
  have hN : 0 ≤ (relativeEntry_countBandNumber (responseCalibrationPhysicalAnnulus s j)
      (responseCalibration_physicalAnnulus_measurable s j)).value n k := by
    change 0 ≤ ∑ i : Fin n, if k i ∈ responseCalibrationPhysicalAnnulus s j then (1 : ℝ) else 0
    apply Finset.sum_nonneg
    intro i _
    split <;> norm_num
  rw [responseCalibrationAnnularAmplitude, div_pow, Real.sq_sqrt (mul_nonneg hs hN)]
  field_simp

/-- The geometric weight on the unit dyadic radius `2^e`. -/
def responseCalibrationGeometricWeight (e : ℤ) : ℝ :=
  let s := (2 : ℝ)^e
  Real.sqrt (min s s⁻¹)

private theorem calibrationGeometricWeight_eq (e : ℤ) :
    responseCalibrationGeometricWeight e = Real.sqrt ((2 : ℝ)^e) * min 1 ((2 : ℝ)^e)⁻¹ := by
  let s := (2 : ℝ)^e
  have hs : 0 < s := by dsimp [s]; positivity
  change Real.sqrt (min s s⁻¹) = Real.sqrt s * min 1 s⁻¹
  by_cases h : s ≤ 1
  · have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr h
    rw [min_eq_left (h.trans hi), min_eq_left hi, mul_one]
  · have h' : 1 ≤ s := le_of_not_ge h
    have hi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h'
    rw [min_eq_right (hi.trans h'), min_eq_right hi, Real.sqrt_inv]
    have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp
    exact (Real.sq_sqrt hs.le).symm

/-- The square cap bounds the weighted energy numerator by the geometric
annulus sum that appears in the uniform energy commutator. -/
theorem responseCalibration_weightedCountEnergy_le (A : Finset ℤ) (x : ℤ → ℝ)
    {D : ℝ} (hx : ∀ e ∈ A, 0 ≤ x e)
    (hD : ∀ e ∈ A, Real.sqrt ((2 : ℝ)^e) * x e ≤ D) :
    (∑ e ∈ A, (2 : ℝ)^e * min 1 ((2 : ℝ)^e)⁻¹ * x e ^ 2) ≤
      D * (∑ e ∈ A, responseCalibrationGeometricWeight e * x e) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have hs : 0 ≤ (2 : ℝ)^e := by positivity
  calc
    _ = (Real.sqrt ((2 : ℝ)^e) * x e) * (responseCalibrationGeometricWeight e * x e) := by
      rw [calibrationGeometricWeight_eq]
      linear_combination
        -min 1 ((2 : ℝ)^e)⁻¹ * x e ^ 2 * (Real.sq_sqrt hs)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD e he)
      (mul_nonneg (Real.sqrt_nonneg _) (hx e he))

/-- The square of the unit taper on the lower edge of a dyadic annulus. -/
def calibrationAnnulusWeight (e : ℤ) : ℝ :=
  min 1 ((2 : ℝ)^e)⁻¹

private theorem calibrationAnnulusWeight_pos (e : ℤ) :
    0 < calibrationAnnulusWeight e := by unfold calibrationAnnulusWeight; positivity

private theorem calibration_weightedFiniteSum (A B : Finset ℤ) (hBA : B ⊆ A)
    (x y : ℤ → ℝ) :
    (∑ e ∈ B, y e * x e) ≤ Real.sqrt (∑ e ∈ B, y e ^ 2 / calibrationAnnulusWeight e) *
      Real.sqrt (∑ e ∈ A, calibrationAnnulusWeight e * x e ^ 2) := by
  let f (e : ℤ) := y e / Real.sqrt (calibrationAnnulusWeight e)
  let g (e : ℤ) := Real.sqrt (calibrationAnnulusWeight e) * x e
  have hMul (e : ℤ) : f e * g e = y e * x e := by
    dsimp only [f, g]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (calibrationAnnulusWeight_pos e)).ne']
  have hF (e : ℤ) : f e ^ 2 = y e ^ 2 / calibrationAnnulusWeight e := by
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt (calibrationAnnulusWeight_pos e).le]
  have hG (e : ℤ) : g e ^ 2 = calibrationAnnulusWeight e * x e ^ 2 := by
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (calibrationAnnulusWeight_pos e).le]
  calc
    _ = ∑ e ∈ B, f e * g e := Finset.sum_congr rfl (fun e _ => (hMul e).symm)
    _ ≤ Real.sqrt (∑ e ∈ B, f e ^ 2) * Real.sqrt (∑ e ∈ B, g e ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt B f g
    _ ≤ _ := by
      simp_rw [hF, hG]
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hBA
        (fun e _ _ => mul_nonneg (calibrationAnnulusWeight_pos e).le (sq_nonneg _))

/-- Reduce the normalized main bracket of the canonical seven-leg estimate
to one large-annulus amplitude times the geometric sum. The constants show
the prices of both fixed large-slot assignments and the bounded upper
edge of the third slot. -/
theorem responseCalibration_reduceStagePrice (A T U : Finset ℤ)
    (hT : T ⊆ A) (hU : U ⊆ A) (x : ℤ → ℝ)
    {D K : ℝ} (hx : ∀ e ∈ A, 0 ≤ x e)
    (hD : ∀ e ∈ A, Real.sqrt ((2 : ℝ)^e) * x e ≤ D)
    (hK : 1 ≤ K) (hUpper : ∀ e ∈ U, (2 : ℝ)^e ≤ K) :
    let a := Real.sqrt (∑ e ∈ A, calibrationAnnulusWeight e * x e ^ 2)
    let c₂ := ∑ e ∈ A, (2 : ℝ)^e * calibrationAnnulusWeight e * x e ^ 2
    let X := ∑ e ∈ T, x e
    let Y := ∑ e ∈ U, Real.sqrt ((2 : ℝ)^e) * x e
    let V := ∑ e ∈ A, responseCalibrationGeometricWeight e * x e
    let C₀ := Real.sqrt (∑ e ∈ T, 1 / calibrationAnnulusWeight e)
    let C₁ := Real.sqrt (∑ e ∈ U, (2 : ℝ)^e / calibrationAnnulusWeight e)
    let K₀ := ∑ e ∈ T, (Real.sqrt ((2 : ℝ)^e))⁻¹
    0 < a →
      (1 + c₂ / a^2) * X^2 * Y ≤ D * (K₀*K + C₀*C₁) * (X*V) := by
  intro a c₂ X Y V C₀ C₁ K₀ ha
  have hX : 0 ≤ X := Finset.sum_nonneg fun e he => hx e (hT he)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun e he => mul_nonneg (Real.sqrt_nonneg _) (hx e (hU he))
  have hV : 0 ≤ V := Finset.sum_nonneg fun e he => mul_nonneg (Real.sqrt_nonneg _) (hx e he)
  have hD₀ : 0 ≤ D := by
    obtain hA | hA := A.eq_empty_or_nonempty
    · simp [a, hA] at ha
    · obtain ⟨e, he⟩ := hA
      exact (mul_nonneg (Real.sqrt_nonneg _) (hx e he)).trans (hD e he)
  have hXa : X ≤ C₀ * a := by
    simpa only [X, C₀, a, one_mul, one_pow] using calibration_weightedFiniteSum A T hT x (fun _ => 1)
  have hYa : Y ≤ C₁ * a := by
    have hSq (e : ℤ) : Real.sqrt ((2 : ℝ)^e) ^ 2 = (2 : ℝ)^e := Real.sq_sqrt (by positivity)
    simpa only [Y, C₁, a, hSq]
      using calibration_weightedFiniteSum A U hU x (fun e => Real.sqrt ((2 : ℝ)^e))
  have hXD : X ≤ D * K₀ := by
    dsimp only [X, K₀]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by
      rw [mul_comm]
      exact hD e (hT he))
  have hYV : Y ≤ K * V := by
    calc
      Y ≤ K * (∑ e ∈ U, responseCalibrationGeometricWeight e * x e) := by
        dsimp only [Y]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        have hw : K⁻¹ ≤ calibrationAnnulusWeight e :=
          le_min (inv_le_one_of_one_le₀ hK) (inv_anti₀ (by positivity) (hUpper e he))
        have hKw : 1 ≤ K * calibrationAnnulusWeight e :=
          by simpa only [mul_comm K] using (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hK)).mp hw
        rw [calibrationGeometricWeight_eq]
        calc
          _ ≤ (K * calibrationAnnulusWeight e) * (Real.sqrt ((2 : ℝ)^e) * x e) :=
            le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (hx e (hU he))) hKw
          _ = _ := by dsimp only [calibrationAnnulusWeight]; ring
      _ ≤ K * V := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hU
          (fun e he _ => mul_nonneg (Real.sqrt_nonneg _) (hx e he))) (zero_le_one.trans hK)
  have hc : c₂ ≤ D * V := responseCalibration_weightedCountEnergy_le A x hx hD
  have hc₀ : 0 ≤ c₂ := by
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (mul_nonneg (by positivity) (calibrationAnnulusWeight_pos e).le) (sq_nonneg _)
  have h1 : X * Y ≤ (D*K₀) * (K*V) :=
    mul_le_mul hXD hYV hY (hX.trans hXD)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hXY : X * Y ≤ (C₀*C₁) * a^2 :=
    (mul_le_mul hXa hYa hY (mul_nonneg hC₀ ha.le)).trans_eq (by ring)
  have h2 : (c₂ / a^2) * (X * Y) ≤ D * V * (C₀*C₁) := by
    calc
      _ ≤ (c₂ / a^2) * ((C₀*C₁) * a^2) :=
        mul_le_mul_of_nonneg_left hXY (div_nonneg hc₀ (sq_nonneg _))
      _ = c₂ * (C₀*C₁) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hC₀ (Real.sqrt_nonneg _))
  calc
    _ = X * (X*Y + (c₂/a^2) * (X*Y)) := by ring
    _ ≤ X * ((D*K₀) * (K*V) + D * V * (C₀*C₁)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hX
    _ = _ := by ring

private theorem calibrationGeometricWeight_summable : Summable responseCalibrationGeometricWeight := by
  let q := Real.sqrt ((2 : ℝ)⁻¹)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₁ : q < 1 := by dsimp [q]; exact (Real.sqrt_lt (by norm_num) zero_le_one).mpr (by norm_num)
  have hPow (k : ℕ) : Real.sqrt (((2 : ℝ)⁻¹)^k) = q^k := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (pow_nonneg hq _)).mpr
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hGeo := summable_geometric_of_lt_one hq hq₁
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hGeo.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun k => ?_
    refine (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq ?_
    simpa only [zpow_natCast, inv_pow] using hPow k
  · refine hGeo.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun k => ?_
    refine (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq ?_
    simpa only [zpow_neg, zpow_natCast, inv_pow] using hPow k

/-- The small-leg Cauchy–Schwarz price is uniformly bounded by its upper
unit-frequency edge, without a lower cutoff on that leg. -/
theorem responseCalibration_thirdSlotPrice {K : ℝ} (hK : 1 ≤ K) (U : Finset ℤ)
    (hU : ∀ e ∈ U, (2 : ℝ)^e ≤ K) :
    Real.sqrt (∑ e ∈ U, (2 : ℝ)^e / calibrationAnnulusWeight e) ≤
      Real.sqrt (K^3 * ∑' e, responseCalibrationGeometricWeight e) := by
  apply Real.sqrt_le_sqrt
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hTerm (e : ℤ) (he : e ∈ U) :
      (2 : ℝ)^e / calibrationAnnulusWeight e ≤ K^3 * responseCalibrationGeometricWeight e := by
    let s := (2 : ℝ)^e
    have hs : 0 < s := by dsimp [s]; positivity
    have hUpper : s ≤ K := hU e he
    change s / min 1 s⁻¹ ≤ K^3 * Real.sqrt (min s s⁻¹)
    have hM : 0 ≤ min s s⁻¹ := le_min hs.le (inv_nonneg.mpr hs.le)
    have hAux : s / min 1 s⁻¹ ≤ K^3 * min s s⁻¹ ∧ min s s⁻¹ ≤ 1 := by
      by_cases h : s ≤ 1
      · have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr h
        rw [min_eq_left hi, min_eq_left (h.trans hi), div_one]
        exact ⟨le_mul_of_one_le_left hs.le (one_le_pow₀ hK), h⟩
      · have h' : 1 ≤ s := le_of_not_ge h
        have hi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h'
        rw [min_eq_right hi, min_eq_right (hi.trans h'), div_inv_eq_mul, ← div_eq_mul_inv]
        refine ⟨(le_div_iff₀ hs).mpr ?_, hi⟩
        simpa only [pow_succ, pow_zero, one_mul] using pow_le_pow_left₀ hs.le hUpper 3
    have hS : Real.sqrt (min s s⁻¹) ≤ 1 := Real.sqrt_le_one.mpr hAux.2
    have hRoot : min s s⁻¹ ≤ Real.sqrt (min s s⁻¹) := by
      calc
        _ = Real.sqrt (min s s⁻¹) ^ 2 := (Real.sq_sqrt hM).symm
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hS
    exact hAux.1.trans (mul_le_mul_of_nonneg_left hRoot (pow_nonneg hK₀ _))
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (calibrationGeometricWeight_summable.sum_le_tsum U (fun _ _ => Real.sqrt_nonneg _)) (pow_nonneg hK₀ _)

/-- The reduced main term of the calibration commutator sums uniformly
over physical radii and all retained dyadic annuli. The two large slots
use the fixed finite set of unit-scale rings `T`. -/
theorem responseCalibration_anchorEnergySum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Constants) (A : Finset ℕ) (T U : Finset ℤ)
      (n : ℕ) (k : Shell n),
      let x (e : ℤ) (j : ℕ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) j
      (∑ j ∈ A, r j * ((∑ e ∈ T, x e j) *
        ∑ e ∈ U, responseCalibrationGeometricWeight e * x e j)) ≤
        C * T.card * ((freeTotal c.hbar k).1 / c.hbar) := by
  refine ⟨∑' e, responseCalibrationGeometricWeight e, tsum_nonneg (fun _ => Real.sqrt_nonneg _), ?_⟩
  intro c A T U n k x
  let E := (freeTotal c.hbar k).1 / c.hbar
  have hE : 0 ≤ E := by
    dsimp [E]
    rw [freeTotal_time]
    positivity [c.quantum]
  have hSq (e : ℤ) : ∑ j ∈ A, r j * x e j ^ 2 ≤ E := by
    simp_rw [x, responseCalibration_annularAmplitude_sq k (by positivity : 0 ≤ (2 : ℝ)^e)]
    exact responseCalibration_physicalAnnulus_energySum c ((2 : ℝ)^e) A n k
  have hMixed (e f : ℤ) : (∑ j ∈ A, r j * (x e j * x f j)) ≤ E := by
    have hPoint (j : ℕ) : r j * (x e j * x f j) ≤
        (r j * x e j ^ 2 + r j * x f j ^ 2) / 2 := by
      have hr : 0 ≤ r j := by unfold r; positivity
      have h := mul_nonneg hr (sq_nonneg (x e j - x f j))
      nlinarith only [h]
    refine (Finset.sum_le_sum (fun j _ => hPoint j)).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hSq e, hSq f]
  have hSwap :
      (∑ j ∈ A, r j * ((∑ e ∈ T, x e j) *
        ∑ e ∈ U, responseCalibrationGeometricWeight e * x e j)) =
        ∑ e ∈ T, ∑ f ∈ U, responseCalibrationGeometricWeight f * (∑ j ∈ A, r j * (x e j * x f j)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := A) (t := U)]
    conv_rhs => rw [Finset.sum_comm (s := T) (t := U)]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm (s := A) (t := T)]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hSwap]
  calc
    _ ≤ ∑ e ∈ T, ∑ f ∈ U, responseCalibrationGeometricWeight f * E :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ =>
        mul_le_mul_of_nonneg_left (hMixed e f) (Real.sqrt_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have hW := calibrationGeometricWeight_summable.sum_le_tsum U
        (fun e _ => Real.sqrt_nonneg (min ((2 : ℝ)^e) ((2 : ℝ)^e)⁻¹))
      calc
        _ ≤ (T.card : ℝ) * ((∑' e, responseCalibrationGeometricWeight e) * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hE) (Nat.cast_nonneg _)
        _ = _ := by dsimp only [E]; ring

/-- Sum the full diagonal main bracket in the seven-leg commutator on an
original momentum list. Each radius can retain a different collection
of annuli, and the third leg may approach zero anywhere below its
fixed upper edge. -/
theorem responseCalibration_mainStageEnergySum (c : Constants) (T : Finset ℤ)
    {K D : ℝ} (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℕ) (B U : ℕ → Finset ℤ) (n : ℕ) (k : Shell n),
      let x (j : ℕ) (e : ℤ) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) j
      let a (j : ℕ) := Real.sqrt (∑ e ∈ B j, calibrationAnnulusWeight e * x j e ^ 2)
      let c₂ (j : ℕ) := ∑ e ∈ B j, (2 : ℝ)^e * calibrationAnnulusWeight e * x j e ^ 2
      let X (j : ℕ) := ∑ e ∈ T, x j e
      let Y (j : ℕ) := ∑ e ∈ U j, Real.sqrt ((2 : ℝ)^e) * x j e
      (∀ j ∈ A, T ⊆ B j) → (∀ j ∈ A, U j ⊆ B j) →
      (∀ j ∈ A, ∀ e ∈ U j, (2 : ℝ)^e ≤ K) →
      (∀ j ∈ A, ∀ e ∈ B j, Real.sqrt ((2 : ℝ)^e) * x j e ≤ D) →
      (∀ j ∈ A, 0 < a j) →
      (∑ j ∈ A, r j * ((1 + c₂ j / a j^2) * X j^2 * Y j)) ≤
        C * ((freeTotal c.hbar k).1 / c.hbar) := by
  classical
  obtain ⟨C, hC, hSum⟩ := responseCalibration_anchorEnergySum
  let C₀ := Real.sqrt (∑ e ∈ T, 1 / calibrationAnnulusWeight e)
  let C₁ := Real.sqrt (K^3 * ∑' e, responseCalibrationGeometricWeight e)
  let K₀ := ∑ e ∈ T, (Real.sqrt ((2 : ℝ)^e))⁻¹
  let P := D * (K₀*K + C₀*C₁)
  have hP : 0 ≤ P := by dsimp only [P, K₀, C₀, C₁]; positivity
  refine ⟨P * C * T.card, by positivity, ?_⟩
  intro A B U n k x a c₂ X Y hT hU hUpper hSq ha
  let F := A.biUnion B
  let V (j : ℕ) := ∑ e ∈ F, responseCalibrationGeometricWeight e * x j e
  have hx (j : ℕ) (e : ℤ) : 0 ≤ x j e := by
    dsimp only [x, responseCalibrationAnnularAmplitude]
    exact div_nonneg (Real.sqrt_nonneg _) (by unfold r; positivity)
  have hRow (j : ℕ) (hj : j ∈ A) :
      (1 + c₂ j / a j^2) * X j^2 * Y j ≤ P * (X j * V j) := by
    let V₀ := ∑ e ∈ B j, responseCalibrationGeometricWeight e * x j e
    let Cj := Real.sqrt (∑ e ∈ U j, (2 : ℝ)^e / calibrationAnnulusWeight e)
    have hV₀ : 0 ≤ V₀ := Finset.sum_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (hx j e)
    have hX : 0 ≤ X j := Finset.sum_nonneg fun e _ => hx j e
    have hVj : V₀ ≤ V j := Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he => Finset.mem_biUnion.mpr ⟨j, hj, he⟩)
      (fun e _ _ => mul_nonneg (Real.sqrt_nonneg _) (hx j e))
    have hCj : Cj ≤ C₁ := responseCalibration_thirdSlotPrice hK (U j) (hUpper j hj)
    have hPj : D * (K₀*K + C₀*Cj) ≤ P := by
      dsimp only [P]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCj (Real.sqrt_nonneg _))) hD
    calc
      _ ≤ D * (K₀*K + C₀*Cj) * (X j * V₀) :=
        responseCalibration_reduceStagePrice (B j) T (U j) (hT j hj) (hU j hj) (x j)
          (fun e _ => hx j e) (hSq j hj) hK (hUpper j hj) (ha j hj)
      _ ≤ _ := mul_le_mul hPj (mul_le_mul_of_nonneg_left hVj hX) (mul_nonneg hX hV₀) hP
  calc
    _ ≤ ∑ j ∈ A, r j * (P * (X j * V j)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hRow j hj) (by unfold r; positivity)
    _ = P * (∑ j ∈ A, r j * (X j * V j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      rw [mul_assoc P C, mul_assoc P (C * T.card)]
      exact mul_le_mul_of_nonneg_left (hSum c A T F n k) hP

end QG.Scalar.Fields
