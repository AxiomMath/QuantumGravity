import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedMiddleEstimate
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialSmallMassCore
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalCubic

/-! On the physical rest chart the actual full middle evolution adds one
power of the mass parameter on the undressed mixed exit column. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private log_inv_vertexMass_le from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalCubic

private theorem log_mul_sqrt_le {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    1 + |Real.log (m * Real.sqrt t)| ≤ (1 + |Real.log m|) * (1 + |Real.log t|) := by
  rw [Real.log_mul hm.ne' (Real.sqrt_ne_zero'.mpr ht), Real.log_sqrt ht.le]
  have h := abs_add_le (Real.log m) (Real.log t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  nlinarith [abs_nonneg (Real.log t), mul_nonneg (abs_nonneg (Real.log m)) (abs_nonneg (Real.log t))]

/-- The required uniform bound for the full group realizing the prescribed
fixed-total operator on its physical core. The half-power comes from
converting the three powers of rest mass in the exit column to (t). -/
theorem exists_mixedAdjustmentPhysicalMiddle_sub_le (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) (B : ℝ), 0 ≤ B →
          ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ b : ℕ,
            ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
            ∀ (t : PositiveMassParameter), t.val < ε →
              let P := physicalRestCentre c t
              ∀ {S : Spectrum (fixedTotalOccupationSumHilbert P P.property)}
                (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)),
                Stone S G.U → ∀ (hD : fixedTotalFiniteOccupations P P.property ≤ S.operator.domain),
                  (∀ u v : fixedTotalFiniteOccupations P P.property,
                    ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ =
                      fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v) →
                  ∀ s ∈ mixedDuhamelTimes,
                    let f := fixedTotalPhysicalMixedColumnLp A c P
                    ‖(fixedTotalCrossingMiddle P P.property G s).compLp f - f‖ ≤
                      C * t.val^(5/2 : ℝ) * (1+|Real.log t.val|)^b := by
  obtain ⟨R₀, _, hR₀p, hR₀cap, hCore⟩ := exists_trialPrescribed_fixedTotal_small_core_norm cap hcap
  obtain ⟨R,hRa,hRp,hRcap,hMiddle⟩ := exists_fixedTotalMixedMiddle_sub_le_of_core_bound R₀ hR₀p
  refine ⟨R,hRa,hRp,fun d => (hRcap d).trans (hR₀cap d), ?_⟩
  intro A hA hr hs c B hB
  obtain ⟨e,he,K,hK,hGen⟩ := hCore A (fun d => (hA d).trans (hRcap d)) hr hs c B hB
  obtain ⟨C,hC,b,hExit⟩ := hMiddle c
  let m := c.mass
  let k := c.vertex * m
  have hm : 0 < m := planck_pos c
  have hk : 0 < k := mul_pos (vertex_pos c) hm
  let δ := min ((e/m)^2) (k⁻¹^2)
  have hδ : 0 < δ := lt_min (sq_pos_of_pos (div_pos he hm)) (sq_pos_of_pos (inv_pos.mpr hk))
  let Lm := 1 + |Real.log m|
  let Lk := 1 + |Real.log k|
  have hLm : 0 ≤ Lm := by dsimp only [Lm]; positivity
  have hLk : 0 ≤ Lk := by dsimp only [Lk]; positivity
  refine ⟨δ,hδ,K*m^2*Lm^6*(C*k^3*Lk^b),by positivity,6+b,?_⟩
  intro β hβ hβB t ht P S G hG hD hEntry s hTime
  have ht₀ : 0 < t.val := t.property
  let L := 1 + |Real.log t.val|
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hE : P.val.1 = m * Real.sqrt t.val := rfl
  have hE₀ : 0 < P.val.1 := (norm_nonneg _).trans_lt P.property
  have hEm : P.val.1 ≤ e := by
    rw [hE, mul_comm m]
    exact (le_div_iff₀ hm).mp (((Real.sqrt_lt' (div_pos he hm)).mpr
      (ht.trans_le (min_le_left _ _))).le)
  let z := c.vertex * invariantMass P
  have hzEq : z = k * Real.sqrt t.val := by
    change c.vertex * invariantMass (m * Real.sqrt t.val, 0) = _
    rw [invariantMass_rest _ (mul_nonneg hm.le (Real.sqrt_nonneg _))]
    exact (mul_assoc _ _ _).symm
  have hz₀ : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P P.property)
  have hz : z < 1 := by
    rw [hzEq]
    exact (mul_lt_mul_of_pos_left ((Real.sqrt_lt' (inv_pos.mpr hk)).mpr
      (ht.trans_le (min_le_right _ _))) hk).trans_eq (mul_inv_cancel₀ hk.ne')
  let H := K * P.val.1^2 * (1+|Real.log P.val.1|)^6
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have h := hExit A hA hs P hz G hG hD hH (hGen β hβ hβB P.property hEm S hD hEntry) s hTime
  have h₁ : H ≤ K * m^2 * t.val * (Lm * L)^6 := by
    change K * P.val.1^2 * (1+|Real.log P.val.1|)^6 ≤ _
    rw [hE, mul_pow, Real.sq_sqrt ht₀.le, ← mul_assoc K (m^2) t.val]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (log_mul_sqrt_le hm ht₀) 6)
      (mul_nonneg (mul_nonneg hK (sq_nonneg m)) ht₀.le)
  have h₂ : C * z^3 * (1 + Real.log (1/z))^b ≤
      C * k^3 * t.val^(3/2 : ℝ) * (Lk * L)^b := by
    have hpow : z^3 = k^3 * t.val^(3/2 : ℝ) := by
      rw [hzEq, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht₀.le]
      norm_num
    have h₀ := Real.log_nonneg ((one_le_div hz₀).mpr hz.le)
    rw [hpow, ← mul_assoc C, hzEq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by rw [← hzEq]; positivity) (log_inv_vertexMass_le hk ht₀) b)
      (mul_nonneg (mul_nonneg hC (pow_nonneg hk.le 3)) (Real.rpow_nonneg ht₀.le _))
  refine h.trans ((mul_le_mul h₁ h₂ (by
    have h₀ := Real.log_nonneg ((one_le_div hz₀).mpr hz.le)
    positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow Lm L, mul_pow Lk L, pow_add]
  have hpow : t.val * t.val^(3/2 : ℝ) = t.val^(5/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one t.val]
    rw [← Real.rpow_add ht₀]
    norm_num
  calc
    _ = K*m^2*Lm^6*(C*k^3*Lk^b) * (t.val * t.val^(3/2 : ℝ)) * (L^6*L^b) := by ring
    _ = _ := by rw [hpow]

end QG.Scalar.Scattering
