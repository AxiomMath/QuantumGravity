import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkSpectator
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights

/-! Squared row estimates after transferring both hard pairs' energy weights to the packets. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

def hardEnergyProduct {r : ℕ} (p : Shell r) (i j : Fin r) : ℝ :=
  ‖p i‖ * ‖p j‖

def energyNormalizedOriginalMark (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i j : Axis) : ℝ :=
  originalMark A c p q 2 i j /
    (Real.sqrt (hardEnergyProduct p 0 1) * Real.sqrt (hardEnergyProduct q 0 1))

theorem measurable_energyNormalizedOriginalMark (A : CollisionData) (c : Constants) (i j : Axis) :
    Measurable (fun z : Shell 2 × Shell 3 => energyNormalizedOriginalMark A c z.1 z.2 i j) := by
  unfold energyNormalizedOriginalMark hardEnergyProduct
  exact (measurable_originalMark A c 2 i j).div (by fun_prop)

theorem hardEnergyProduct_bounds_of_originalMark_ne_zero (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : ‖(total p).2‖ < (total p).1)
    (hPq : total p = total q) {i j : Axis} (h : originalMark A c p q 2 i j ≠ 0) :
    (invariantMass (total p) ^ 2 ≤ 4 * hardEnergyProduct p 0 1) ∧
    (7 / 8 * invariantMass (total p) ^ 2 ≤ 4 * hardEnergyProduct q 0 1) := by
  let P := total p
  let m := invariantMass P
  let t := m / c.mass
  let ρ := -minkowski P (nullVec (q 2)) / m^2
  have hm : 0 < m := invariantMass_pos_of_future P hp
  have ht : 0 < t := div_pos hm (planck_pos c)
  have hwin : originalWindow A c p q 2 ≠ 0 := fun hz => h (originalMark_zero A c p q 2 i j hz)
  have hc : A.ceiling t ≠ 0 := by
    intro hz
    apply hwin
    unfold originalWindow
    dsimp only
    rw [show A.ceiling (invariantMass P / c.mass) = 0 from hz, zero_mul, zero_mul]
  have ht' : t < 1/2 := lt_of_not_ge (fun hle => hc (A.windows.2.2.1 t hle))
  have hratio : A.ratio t ρ ≠ 0 := by
    intro hz
    apply hwin
    unfold originalWindow
    dsimp only
    rw [show A.ratio (invariantMass P / c.mass) (-minkowski P (nullVec (q 2)) /
        (invariantMass P)^2) = 0 from hz, mul_zero]
  have hρ : ρ ≤ t^4 := ((A.windows.2.2.2 t ⟨ht, ht'⟩).1 (subset_tsupport _ hratio)).2
  have hρ' : ρ ≤ 1 / 16 := hρ.trans (by
    have h₄ := pow_le_pow_left₀ ht.le ht'.le 4
    norm_num at h₄
    exact h₄)
  have hs : -minkowski P (nullVec (q 2)) ≤ (1 / 16) * m^2 :=
    (div_le_iff₀ (sq_pos_of_pos hm)).mp hρ'
  have hm₂ : m^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  have hQ : P - nullVec (q 2) = nullVec (q 0) + nullVec (q 1) := by
    rw [show P = total q from hPq, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hsub : minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) =
      minkowski P P - 2 * minkowski P (nullVec (q 2)) := by
    simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (q 2) P.2]
    ring
  have hmass : 7 / 8 * m^2 ≤ -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) := by
    rw [hsub]
    linarith only [hm₂, hs]
  have hQmass : invariantMass (P - nullVec (q 2)) ^ 2 =
      -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) :=
    Real.sq_sqrt ((by positivity : 0 ≤ 7 / 8 * m^2).trans hmass)
  constructor
  · rw [total, Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  · change 7 / 8 * m^2 ≤ _
    calc
      _ ≤ invariantMass (P - nullVec (q 2)) ^ 2 := hQmass ▸ hmass
      _ ≤ _ := by rw [hQ]; exact null_pair_mass_sq_le_energy _ _

theorem originalMark_eq_energyNormalized_mul (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : ‖(total p).2‖ < (total p).1)
    (hPq : total p = total q) (i j : Axis) :
    originalMark A c p q 2 i j =
      energyNormalizedOriginalMark A c p q i j *
        (Real.sqrt (hardEnergyProduct p 0 1) * Real.sqrt (hardEnergyProduct q 0 1)) := by
  by_cases h : originalMark A c p q 2 i j = 0
  · simp [energyNormalizedOriginalMark, h]
  obtain ⟨hl, hr⟩ := hardEnergyProduct_bounds_of_originalMark_ne_zero A c hp hPq h
  have hm := sq_pos_of_pos (invariantMass_pos_of_future _ hp)
  have hl' : 0 < hardEnergyProduct p 0 1 := by linarith only [hl, hm]
  have hr' : 0 < hardEnergyProduct q 0 1 := by linarith only [hr, hm]
  exact (div_mul_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.mpr hl').ne' (Real.sqrt_pos.mpr hr').ne')).symm

private theorem energyNormalizedOriginalMark_sq_le (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : ‖(total p).2‖ < (total p).1)
    (hPq : total p = total q) (i j : Axis) :
    energyNormalizedOriginalMark A c p q i j ^ 2 ≤
      (32 / invariantMass (total p) ^ 4) * originalMark A c p q 2 i j ^ 2 := by
  by_cases h : originalMark A c p q 2 i j = 0
  · simp [energyNormalizedOriginalMark, h]
  obtain ⟨hl, hr⟩ := hardEnergyProduct_bounds_of_originalMark_ne_zero A c hp hPq h
  let m := invariantMass (total p)
  let L := hardEnergyProduct p 0 1
  let R := hardEnergyProduct q 0 1
  have hm := invariantMass_pos_of_future _ hp
  have hm₂ := sq_pos_of_pos hm
  have hL : 0 < L := by dsimp only [L]; linarith only [hl, hm₂]
  have hR : 0 < R := by dsimp only [R]; linarith only [hr, hm₂]
  have hprod : m ^ 4 ≤ 32 * (L * R) := by
    have hmul := mul_le_mul hl hr (by positivity : 0 ≤ 7 / 8 * m ^ 2)
      (by positivity : 0 ≤ 4 * L)
    change m^2 * (7 / 8 * m^2) ≤ (4 * L) * (4 * R) at hmul
    nlinarith only [hmul, sq_nonneg (m^2), mul_pos hL hR]
  rw [energyNormalizedOriginalMark, div_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hR.le]
  rw [div_eq_mul_inv, mul_comm (originalMark A c p q 2 i j ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hL hR) (pow_pos hm _), one_mul]
  exact hprod

private theorem originalMark_weighted_scalar_bound (A : CollisionData) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, m / c.mass ∈ Ioo (0 : ℝ) (1/2) →
      let t := m / c.mass
      let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
        (2 * c.vertex * m) / Real.sqrt 3
      (32 / m^4) * B^2 * ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2)) ≤ C := by
  have hc : Continuous (fun t => |A.ceiling t|) := ((A.windows.1 0).2.continuous).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (1/2 : ℝ))).image hc).bddAbove
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  let Q := c.vertex ^ 3 * c.mass / Real.sqrt 3
  let N := (2 * Real.pi)^3 * 2
  have hv := vertex_pos c
  have hc₀ := planck_pos c
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨32 * (M * Q)^2 * 18 / N, by positivity, ?_⟩
  intro m hm
  dsimp only
  let t := m / c.mass
  let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * m) / Real.sqrt 3
  change (32 / m^4) * B^2 * ((2 * |Real.log t|) / N) ≤ _
  have ht : 0 < t := hm.1
  have ht₁ : t < 1 := hm.2.trans (by norm_num)
  have hmt : m = c.mass * t := by unfold t; field_simp [hc₀.ne']
  have hm₀ : 0 < m := hmt ▸ mul_pos hc₀ ht
  have ha : |A.ceiling t| ≤ M := hM ⟨t, ⟨hm.1.le, hm.2.le⟩, rfl⟩
  have hlog (x : ℝ) (hx : 0 < x) (hx' : x < 1) : |Real.log x| ≤ x⁻¹ := by
    rw [abs_of_neg (Real.log_neg hx hx'), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans (sub_le_self _ zero_le_one)
  have hx : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hx' : Real.sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht.le ht₁
  have hbig : |Real.log t| ≤ 2 * (Real.sqrt t)⁻¹ := by
    have he : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt ht.le]
      ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hlog _ hx hx') (by norm_num)
  have hA : Real.sqrt t * (1 + |Real.log t|) ≤ 3 := by
    have h := mul_le_mul_of_nonneg_left hbig hx.le
    rw [mul_left_comm, mul_inv_cancel₀ hx.ne', mul_one] at h
    linarith only [h, hx']
  have hB : t * |Real.log t| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hlog t ht ht₁) ht.le
    rwa [mul_inv_cancel₀ ht.ne'] at h
  have hsplit :
      (32 / m^4) * B^2 * ((2 * |Real.log t|) / N) =
        32 * (|A.ceiling t| * Q)^2 *
          ((Real.sqrt t * (1 + |Real.log t|))^2 * (2 * (t * |Real.log t|))) / N := by
    have he : B / m^2 = |A.ceiling t| * Q * t * (1 + |Real.log t|) := by
      unfold B Q
      field_simp [hm₀.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
      rw [hmt]
      ring
    calc
      _ = 32 * (B / m^2)^2 * ((2 * |Real.log t|) / N) := by ring
      _ = _ := by rw [he, mul_pow (Real.sqrt t), Real.sq_sqrt ht.le]; ring
  rw [hsplit]
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt t * (1 + |Real.log t|))
    (by norm_num : (0 : ℝ) ≤ 3)).mpr hA
  have hprod := mul_le_mul hs (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity : 0 ≤ 2 * (t * |Real.log t|)) (by norm_num : (0 : ℝ) ≤ 3^2)
  norm_num at hprod
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity : 0 ≤ |A.ceiling t| * Q) (mul_nonneg hM₀ hQ)).mpr
        (mul_le_mul_of_nonneg_right ha hQ)) (by norm_num : (0 : ℝ) ≤ 32))
      hprod (by positivity) (by positivity)) hN.le

/-- The energy-normalized squared kernel has a finite row constant, uniform over all
boosts and positive common masses. -/
theorem exists_energyNormalized_originalMark_square_row_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ u : Angle, ∀ i j : Axis,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          (energyNormalizedOriginalMark A c (boostedRestPair P u)
            (markedTripleAtTotal P k n) i j)^2) ∂phaseTwo) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hB⟩ := originalMark_weighted_scalar_bound A c
  let R := ENNReal.ofReal C * phaseTwo univ * solid univ
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hR : R ≠ ⊤ := by unfold R solid; finiteness
  refine ⟨R.toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal hR]
  intro P hP u i j
  let m := invariantMass P
  let t := m / c.mass
  let p := boostedRestPair P u
  let q := markedTripleAtTotal P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hp : total p = P := total_boostedRestPair P hP u
  have hpt : ‖(total p).2‖ < (total p).1 := hp ▸ hP
  have ht₀ : 0 < t := div_pos hm (planck_pos c)
  by_cases ht : t < 1/2
  · let W := 32 / m^4
    have hW : 0 ≤ W := by unfold W; positivity
    have hrow := lintegral_originalMark_at_total_uniform A c hA p hP hp ⟨ht₀, ht⟩ i j
    let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / Real.sqrt 3
    calc
      _ ≤ ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal W * ENNReal.ofReal (legMeasure k *
            (originalMark A c p (q k n) 2 i j)^2) ∂phaseTwo := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with k hk
        apply lintegral_mono
        intro n
        have hq : total (q k n) = P := by
          change total (![boostedRestPair (P - nullVec k) n 0,
            boostedRestPair (P - nullVec k) n 1, k] : Shell 3) = P
          rw [total, Fin.sum_univ_three]
          change nullVec (boostedRestPair (P - nullVec k) n 0) +
            nullVec (boostedRestPair (P - nullVec k) n 1) + nullVec k = P
          rw [← show
            total (boostedRestPair (P - nullVec k) n) =
              nullVec (boostedRestPair (P - nullVec k) n 0) +
                nullVec (boostedRestPair (P - nullVec k) n 1) by rw [total, Fin.sum_univ_two]]
          rw [total_boostedRestPair _ hk n, sub_add_cancel]
        have h := energyNormalizedOriginalMark_sq_le A c hpt (hp.trans hq.symm) i j
        rw [hp] at h
        change ENNReal.ofReal (legMeasure k * (energyNormalizedOriginalMark A c p (q k n) i j)^2) ≤
          ENNReal.ofReal W * ENNReal.ofReal (legMeasure k * (originalMark A c p (q k n) 2 i j)^2)
        rw [← ENNReal.ofReal_mul hW, mul_left_comm W]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left h (by unfold legMeasure; positivity)
      _ ≤ ENNReal.ofReal W * ((ENNReal.ofReal (B^2) * phaseTwo univ) *
            (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2)))) := by
        simp_rw [lintegral_const_mul' (ENNReal.ofReal W) _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left hrow (by positivity)
      _ ≤ R := by
        have he : ENNReal.ofReal W * ((ENNReal.ofReal (B^2) * phaseTwo univ) *
            (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2)))) =
            ENNReal.ofReal (W * B^2 * ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) *
            phaseTwo univ * solid univ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hW (sq_nonneg _)), ENNReal.ofReal_mul hW]
          ac_rfl
        rw [he]
        unfold R
        gcongr
        exact hB m ⟨ht₀, ht⟩
  · have hz (k : Space3) (n : Angle) :
        originalMark A c p (q k n) 2 i j = 0 := by
      unfold originalMark
      dsimp only
      rw [hp, show A.ceiling (invariantMass P / c.mass) = 0
        from A.windows.2.2.1 t (le_of_not_gt ht)]
      simp only [zero_mul, zero_div]
    change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * (energyNormalizedOriginalMark A c p (q k n) i j)^2)
        ∂phaseTwo) ≤ R
    simp [energyNormalizedOriginalMark, hz]

end QG.Scalar.Scattering
