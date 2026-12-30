import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! A scale-dependent upper projection of the cubic remainder gives a
doubled-power form estimate and an inverse-linear discarded norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem shifted_power_tail {H : Hilbert} {E : Spectrum H} {p T : ℝ}
    (hp : 0 ≤ p) (hT : 0 ≤ T) {r w : H.E} (hw : Graph (E.power p) r w) :
    ‖r - E.P (Iic T) r‖ ≤ ((1+T)^p)⁻¹ * ‖w‖ := by
  have hlo : MeasurableSet (Iic T) := measurableSet_Iic
  have hhi : MeasurableSet (Ioi T) := measurableSet_Ioi
  have hBase : 0 < 1+T := by positivity
  have hPow : 0 < (1+T)^p := Real.rpow_pos_of_pos hBase _
  have hInd : ind (Iic T) + ind (Ioi T) = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ T
    · simp [ind, he, not_lt_of_ge he]
    · simp [ind, he, lt_of_not_ge he]
  have hSum := graphAdd (indBB hlo).1 (indBB hhi).1
    (graphBounded E (indBB hlo) r) (graphBounded E (indBB hhi) r)
  rw [hInd, boundedInd E hlo, boundedInd E hhi] at hSum
  have hDiff : r - E.P (Iic T) r = E.P (Ioi T) r := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact graphUnique (graphOne E r) hSum
  obtain ⟨u, hu, huN⟩ := graphOfDomination (indBB hhi).1 (powerMeas p) hw
      (inv_nonneg.mpr hPow.le) (ae_of_all _ (fun e => by
        by_cases he : e ∈ Ioi T
        · have hle : 1+T ≤ 1+e := add_le_add_right (le_of_lt (mem_Ioi.mp he)) 1
          simp only [ind, indicator_of_mem he, Pi.one_apply, norm_one, powerSymbol,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hBase.le.trans hle) _)]
          calc
            1 = ((1+T)^p)⁻¹ * (1+T)^p := (inv_mul_cancel₀ hPow.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBase.le hle hp)
              (inv_nonneg.mpr hPow.le)
        · simp only [ind, indicator_of_notMem he, norm_zero]
          positivity))
  rwa [graphUnique hu (graphBounded E (indBB hhi) r), boundedInd E hhi, ← hDiff] at huN

/-- At the cutoff where the shifted order-m power equals L to the
three-eighths power, the discarded remainder costs L⁻¹. The retained
part has the order-16 graph and the doubled-power imaginary form bound. -/
theorem newton_cubic_remainder {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {m : ℕ} (hm : 16 ≤ m) {L : ℝ} (hL : 1 ≤ L) {v y r : H.E}
    (hy : Graph (E.power ((m+m:ℕ):ℝ)) v y) (hY : ‖y‖ ≤ L^(1/4:ℝ))
    (hr : E.graphBound (m:ℝ) r (L^(-7/8:ℝ)*‖y‖)) :
    ∃ q : H.E, E.graphBound 16 q ‖y‖ ∧
      (∀ z, Graph (E.power (((m+m:ℕ):ℝ)+((m+m:ℕ):ℝ))) v z →
        |(⟪z,q⟫_ℂ).im| ≤ ‖y‖^2) ∧ ‖r-q‖ ≤ L⁻¹ := by
  let p : ℝ := ((m+m:ℕ):ℝ)
  let a : ℝ := 3/(8*(m:ℝ))
  let T := L^a - 1
  let P := E.P (Iic T)
  let q := P r
  have hL₀ := zero_lt_one.trans_le hL
  have hm₁ : (16:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hT : 0 ≤ T := sub_nonneg.mpr (Real.one_le_rpow hL (by unfold a; positivity))
  have hBase : 1+T = L^a := by unfold T; ring
  have hMPow : (1+T)^(m:ℝ) = L^(3/8:ℝ) := by
    rw [hBase, ← Real.rpow_mul hL₀.le]
    congr 1
    unfold a
    field_simp [hm₀.ne']
  have hPPow : (1+T)^p = L^(3/4:ℝ) := by
    unfold p
    rw [Nat.cast_add, Real.rpow_add (by positivity : 0 < 1+T), hMPow, ← Real.rpow_add hL₀]
    norm_num
  obtain ⟨w,hw,hwN⟩ := hr
  have hFactor : L^(-7/8:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hLow : Graph (E.power (m:ℝ)) q (P w) :=
    projectionGraph (measurableSet_Iic (a := T)) (powerMeas (m:ℝ)) hw
  refine ⟨q, ?_, ?_, ?_⟩
  · obtain ⟨b,hb,hbN⟩ := powerMono hE hm₁ hLow
    refine ⟨b,hb,?_⟩
    calc
      ‖b‖ ≤ ‖P w‖ := hbN
      _ ≤ ‖w‖ := (fromSpectral E).toEvents.contract measurableSet_Iic w
      _ ≤ L^(-7/8:ℝ)*‖y‖ := hwN
      _ ≤ ‖y‖ := (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _)).trans_eq (one_mul _)
  · obtain ⟨u,hu,huN⟩ := QG.Scalar.Laboratory.newton_projected_power hE hp hT r
    have hU : ‖u‖ ≤ ‖y‖ := calc
      _ ≤ (1+T)^p * ‖r‖ := huN
      _ ≤ L^(3/4:ℝ)*(L^(-7/8:ℝ)*‖y‖) := by
        rw [hPPow]
        exact mul_le_mul_of_nonneg_left ((powerExpansive hE hm₀.le hw).trans hwN) (by positivity)
      _ = L^(-1/8:ℝ)*‖y‖ := by rw [← mul_assoc, ← Real.rpow_add hL₀]; norm_num
      _ ≤ ‖y‖ := (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)) (norm_nonneg _)).trans_eq (one_mul _)
    intro z hz
    have hzy := (powerProduct hE hy p z).mpr hz
    have hPair : ⟪z,q⟫_ℂ = ⟪y,u⟫_ℂ :=
      symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hzy hu
    rw [hPair]
    calc
      _ ≤ ‖⟪y,u⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖y‖*‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hU (norm_nonneg _)
  · calc
      ‖r-q‖ ≤ ((1+T)^(m:ℝ))⁻¹ * ‖w‖ := shifted_power_tail hm₀.le hT hw
      _ ≤ (L^(3/8:ℝ))⁻¹ * (L^(-7/8:ℝ) * L^(1/4:ℝ)) := by
        rw [hMPow]
        exact mul_le_mul_of_nonneg_left (hwN.trans (mul_le_mul_of_nonneg_left hY (by positivity)))
          (by positivity)
      _ = L⁻¹ := by
        rw [← Real.rpow_neg hL₀.le, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
        norm_num [Real.rpow_neg_one]

end QG.Scalar.Fields
