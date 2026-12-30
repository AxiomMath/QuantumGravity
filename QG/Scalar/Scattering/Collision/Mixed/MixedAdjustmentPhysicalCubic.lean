import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCubicOrder
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedFrozenCrossing
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentColumnSchur

/-! The cubic order with the full middle evolution tested only on the exit column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private RestHilbert from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private log_two_div_sq_le from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCubicOrder
open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

private theorem log_inv_vertexMass_le {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    1 + Real.log (1 / (k * Real.sqrt t)) ≤ (1 + |Real.log k|) * (1 + |Real.log t|) := by
  rw [one_div, Real.log_inv, Real.log_mul hk.ne' (Real.sqrt_ne_zero'.mpr ht), Real.log_sqrt ht.le]
  have h₁ := neg_le_abs (Real.log k)
  have h₂ := neg_le_abs (Real.log t)
  have h₃ := mul_nonneg (abs_nonneg (Real.log k)) (abs_nonneg (Real.log t))
  nlinarith [abs_nonneg (Real.log t)]

/-- The physical exit bound at rest costs (t^{3/2}) with the actual
logarithmic loss after converting the vertex scale to the mass parameter. -/
theorem exists_fixedTotalPhysicalMixedColumnLp_rest_mass_le (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants), ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∃ e > (0 : ℝ),
        ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
          ∀ (t : PositiveMassParameter), t.val < e →
          ‖fixedTotalPhysicalMixedColumnLp A c (physicalRestCentre c t)‖ ≤
            C * t.val ^ (3/2 : ℝ) * (1 + |Real.log t.val|)^b := by
  obtain ⟨R, hAnti, hR, hRc, h⟩ := exists_fixedTotalPhysicalMixedColumnLp cap hcap
  refine ⟨R, hAnti, hR, hRc, fun c => ?_⟩
  obtain ⟨C, hC, b, h⟩ := h c
  let k := c.vertex * c.mass
  have hk : 0 < k := mul_pos (vertex_pos c) (planck_pos c)
  let M := C * k^3 * (1 + |Real.log k|)^b
  refine ⟨M, by dsimp [M]; positivity, b, k⁻¹^2, sq_pos_of_pos (inv_pos.mpr hk), ?_⟩
  intro A hA hRs t ht
  let z := k * Real.sqrt t.val
  have ht0 : 0 < t.val := t.property
  have hz0 : 0 < z := mul_pos hk (Real.sqrt_pos.mpr ht0)
  have hz : z < 1 := ((mul_lt_mul_of_pos_left ((Real.sqrt_lt' (inv_pos.mpr hk)).mpr ht) hk)).trans_eq
    (mul_inv_cancel₀ hk.ne')
  have hEq : c.vertex * invariantMass (physicalRestCentre c t) = z := by
    change c.vertex * invariantMass (c.mass * Real.sqrt t.val, 0) = z
    rw [invariantMass_rest _ (mul_nonneg (planck_pos c).le (Real.sqrt_nonneg t.val))]
    exact (mul_assoc _ _ _).symm
  have hPrice := (h A hA hRs (physicalRestCentre c t) (hEq.symm ▸ hz)).2.2
  rw [hEq] at hPrice
  have hL0 : 0 ≤ 1 + Real.log (1/z) := by
    have h₁ := Real.log_nonneg ((one_le_div hz0).2 hz.le)
    positivity
  have hPow : z^3 = k^3 * t.val ^ (3/2 : ℝ) := by
    dsimp [z]
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht0.le]
    norm_num
  refine hPrice.trans ?_
  calc
    _ ≤ C*z^3*((1 + |Real.log k|) * (1 + |Real.log t.val|))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 (log_inv_vertexMass_le hk ht0) b)
        (mul_nonneg hC (pow_nonneg hz0.le _))
    _ = _ := by
      rw [hPow, mul_pow (1 + |Real.log k|) (1 + |Real.log t.val|)]
      dsimp only [M]
      ac_rfl

/-- For the exact physical fixed profile, the canonical cubic order follows
from the reality of the exit Gram and the one additional mass power in the
full middle evolution on the undressed exit column. Other small-mass prices
are supplied by the physical column and angular Schur estimates. -/
theorem exists_mixedAdjustmentProfile_cubic_of_middle_column (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData) (c : Constants), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
        ∀ {T : ℝ} (G : MixedAdjustmentGroups c T) (r : MixedAdjustmentTrial T),
          (∀ t, mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t = 0) →
          ∀ {a D : ℝ}, 0 < a → 0 ≤ D → ∀ j : ℕ,
            (∀ (t : PositiveMassParameter), t.val < a → ∀ s ∈ mixedDuhamelTimes,
              let P := physicalRestCentre c t
              let f := fixedTotalPhysicalMixedColumnLp A c P
              ‖(fixedTotalCrossingMiddle P P.property (G r t) s).compLp f - f‖ ≤
                D * t.val ^ (5/2 : ℝ) * (1 + |Real.log t.val|)^j) →
            (∀ (t : PositiveMassParameter), t.val < a →
              let f := fixedTotalPhysicalMixedColumnLp A c (physicalRestCentre c t)
              ∀ᵐ z ∂angularPhase.prod angularPhase, (⟪f z.1, f z.2⟫_ℂ).im = 0) →
            ∃ p B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
              |mixedAdjustmentProfile r t| ≤ B * t^3 * (1 + |Real.log t|)^p := by
  obtain ⟨R, hAnti, hR, hRc, hColumn⟩ := exists_fixedTotalPhysicalMixedColumnLp_rest_mass_le cap hcap
  refine ⟨R, hAnti, hR, hRc, ?_⟩
  intro A c hA hRs T G r hEq a D ha hD j hMiddle hGram
  obtain ⟨C, hC, b, e, he, hExit⟩ := hColumn c
  obtain ⟨eA, heA, K, hK, hAngular⟩ := exists_norm_mixedAdjustmentColumnOperator_le_small_log A c
  obtain ⟨eF, heF, F, hF, hLinear⟩ := exists_mixedAdjustmentIsolatedLinear_error_le A c
  let δ := min a (min e (min eA eF))
  have hδ : 0 < δ := lt_min ha (lt_min he (lt_min heA heF))
  let V := mixedDuhamelMeasure.real univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let J := K * (1 + |Real.log 2|)^2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let H := F + 2*V*C^2 + 2*V*(D*C + 2*J*C^2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let b₀ := max (j+b) (2*b+2)
  have hb₁ : 2 ≤ b₀ := (Nat.le_add_left 2 (2*b)).trans (le_max_right _ _)
  have hb₂ : 2*b ≤ b₀ := (Nat.le_add_right (2*b) 2).trans (le_max_right _ _)
  refine mixedAdjustmentProfile_cubic_of_frozen_crossing A c G r hEq
    (mixedAdjustmentIsolatedLinear A c) (fun t => fixedTotalFrozenMixedCorrection A c (physicalRestCentre c t))
    hδ hH b₀ ?_ ?_ ?_ ?_
  · intro t ht
    let L := 1 + |Real.log t.val|
    have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
    have ht0 : 0 < t.val := t.property
    have hPower : (t.val ^ (3/2 : ℝ))^2 = t.val^3 := by
      rw [← Real.rpow_mul_natCast ht0.le, show (3/2 : ℝ) * (2 : ℕ) = 3 by norm_num]
      exact Real.rpow_natCast t.val 3
    have hB := hExit A hA hRs t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hDuhamel := norm_fixedTotalPhysicalMixedDuhamel_le A c (mixedAdjustmentProfile r)
      (continuousOn_mixedAdjustmentProfile r) (physicalRestCentre c t) (G r t)
      measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
      (ae_of_all _ norm_physicalMixedDeflectionWeight_le)
    rw [mixedAdjustmentCorrection, fixedTotalMixedDeflectionCorrection, physicalRestCentre_massParameter,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc
      _ ≤ t.val⁻¹ * (2 * ‖fixedTotalPhysicalMixedColumnLp A c (physicalRestCentre c t)‖^2 * V) :=
        mul_le_mul_of_nonneg_left hDuhamel (inv_nonneg.mpr ht0.le)
      _ ≤ t.val⁻¹ * (2 * (C * t.val ^ (3/2 : ℝ) * L^b)^2 * V) := by gcongr
      _ = (2*V*C^2)*t.val^2*L^(2*b) := by
        rw [mul_pow, mul_pow, hPower, pow_mul']
        field_simp [ht0.ne']
      _ ≤ H*t.val^2*L^b₀ := by
        gcongr
        · dsimp [H]; linarith [mul_nonneg (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hV)
            (show 0 ≤ D*C+2*J*C^2 by positivity)]
  · intro t ht
    have h := hLinear (T := T) t (ht.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    refine h.trans ?_
    have hL : 1 ≤ 1 + |Real.log t.val| := le_add_of_nonneg_right (abs_nonneg _)
    have ht0 : 0 ≤ t.val := (show 0 < t.val from t.property).le
    gcongr
    · dsimp [H]; have h₁ : 0 ≤ 2*V*C^2 := by positivity
      have h₂ : 0 ≤ 2*V*(D*C+2*J*C^2) := by positivity
      linarith
  · intro t ht
    let P := physicalRestCentre c t
    let f := fixedTotalPhysicalMixedColumnLp A c P
    let Q := (trialMixedRestFibreKernel A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
      P).columnOperator (H := RestHilbert.E) angularPhase
    let L := 1 + |Real.log t.val|
    have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have ht0 : 0 < t.val := t.property
    have hB : ‖f‖ ≤ C*t.val ^ (3/2 : ℝ)*L^b :=
      hExit A hA hRs t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hQRaw := hAngular r t (ht.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hQ : ‖Q‖ ≤ J*t.val*L^2 := by
      refine hQRaw.trans ?_
      calc
        _ ≤ K * (t.val * ((1+|Real.log 2|)^2*L^2)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_two_div_sq_le ht0) ht0.le) hK
        _ = _ := by dsimp [J]; ring
    have hAbs := norm_fixedTotalMixedDeflectionCorrection_sub_frozen_le A c (mixedAdjustmentProfile r)
      (continuousOn_mixedAdjustmentProfile r) P (G r t)
      (hMiddle t (ht.trans_le (min_le_left _ _)))
    change ‖mixedAdjustmentCorrection A c G r t - fixedTotalFrozenMixedCorrection A c P‖ ≤
      2 * (c.G * invariantMass (physicalRestCentre c t)^2 / c.hbar)⁻¹ *
        (D*t.val^(5/2 : ℝ)*L^j * ‖f‖ + 2*‖Q‖*‖f‖^2) * V at hAbs
    rw [physicalRestCentre_massParameter] at hAbs
    have hPower : (t.val ^ (3/2 : ℝ))^2 = t.val^3 := by
      rw [← Real.rpow_mul_natCast ht0.le, show (3/2 : ℝ) * (2 : ℕ) = 3 by norm_num]
      exact Real.rpow_natCast t.val 3
    have hPower₄ : t.val ^ (5/2 : ℝ) * t.val ^ (3/2 : ℝ) = t.val^4 := by
      rw [← Real.rpow_add ht0, show (5/2 : ℝ)+(3/2 : ℝ) = 4 by norm_num]
      exact Real.rpow_natCast t.val 4
    refine hAbs.trans ?_
    calc
      _ ≤ 2*t.val⁻¹*(D*t.val^(5/2 : ℝ)*L^j*(C*t.val^(3/2 : ℝ)*L^b) +
        2*(J*t.val*L^2)*(C*t.val^(3/2 : ℝ)*L^b)^2)*V := by gcongr
      _ = 2*V*t.val^3*(D*C*L^(j+b) + 2*J*C^2*L^(2*b+2)) := by
        rw [mul_pow, mul_pow, hPower, pow_add, pow_add, pow_mul']
        rw [show D*t.val^(5/2 : ℝ)*L^j*(C*t.val^(3/2 : ℝ)*L^b) =
          D*C*(t.val^(5/2 : ℝ)*t.val^(3/2 : ℝ))*L^j*L^b by ring]
        rw [hPower₄]
        field_simp [ht0.ne']
      _ ≤ 2*V*t.val^3*(D*C*L^b₀ + 2*J*C^2*L^b₀) := by
        gcongr <;> first | positivity | exact le_max_left _ _ | exact le_max_right _ _
      _ ≤ H*t.val^3*L^b₀ := by
        rw [show 2*V*t.val^3*(D*C*L^b₀ + 2*J*C^2*L^b₀) =
          (2*V*(D*C+2*J*C^2))*t.val^3*L^b₀ by ring]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL₀ _)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht0.le _)
        dsimp only [H]
        have h₁ : 0 ≤ 2*V*C^2 := by positivity
        linarith
  · intro t ht
    exact mixedReadout_re_inner_eq_zero_of_imaginary_real _ _
      (ae_mixedAdjustmentIsolatedLinear_re_eq_zero A c t)
      (ae_fixedTotalFrozenMixedCorrection_im_eq_zero A c _ (hGram t (ht.trans_le (min_le_left _ _))))

end QG.Scalar.Scattering
