import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContrast
import QG.Scalar.Scattering.Probability
import QG.Scalar.Scattering.Collision.Angular.ScalarPairFibreSchur
import QG.Scalar.Scattering.PairComparison.PairLiftIntegrability
import QG.Scalar.Scattering.PairComparison.PairScaleLog

/-! Two-body Schur bounds for the nonscalar prescription, including the
correction supported in the interior of the selected scattering angle. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance pairSpinSchurFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem exists_abs_adjust_le (A : CollisionData) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > 0, |A.adjust t| ≤ B := by
  obtain ⟨b, B, hb⟩ := A.adjustment.2.2.2.2.2
  obtain ⟨T, hT, hvanish⟩ := A.adjustment.2.2.2.2.1
  let q := max b 0
  have hlim := (power_mul_log_limit q).eventually (gt_mem_nhds one_pos)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 (Real.exp (-1)) :=
    Ioc_mem_nhdsGT (Real.exp_pos _)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |A.adjust t| ≤ |B| * (2 : ℝ)^q := by
    filter_upwards [hb, hlim, hnear] with t ht htlim htr
    have ht₁ : t ≤ 1 := htr.2.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hl : 1 ≤ |Real.log t| := by
      have h := Real.log_le_log htr.1 htr.2
      rw [Real.log_exp] at h
      linarith [neg_le_abs (Real.log t)]
    have hlog : (1 + |Real.log t|)^b ≤ (2 : ℝ)^q * |Real.log t|^q := by
      calc
        _ ≤ (1 + |Real.log t|)^q :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
        _ ≤ (2 * |Real.log t|)^q :=
          Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _)
        _ = _ := Real.mul_rpow (by norm_num) (abs_nonneg _)
    refine ht.trans ?_
    have ht3 : 0 ≤ t^3 := pow_nonneg htr.1.le _
    have hq : 0 ≤ (1 + |Real.log t|)^b := Real.rpow_nonneg (by positivity) _
    calc
      _ ≤ |B| * t^3 * (1 + |Real.log t|)^b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ht3) hq
      _ ≤ |B| * t^2 * ((2 : ℝ)^q * |Real.log t|^q) := by
        have hp : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
        gcongr
      _ = (|B| * (2 : ℝ)^q) * (t^2 * |Real.log t|^q) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) htlim.le
  obtain ⟨e, he, hlocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  have hc : ContinuousOn (fun t => |A.adjust t|) (Icc e T) :=
    ((A.adjustment.1 0).2.continuousOn.abs).mono (fun _ ht => he.trans_le ht.1)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hc
  let M := |B| * (2 : ℝ)^q
  refine ⟨max M D, (by positivity : 0 ≤ M).trans (le_max_left _ _), ?_⟩
  intro t ht
  by_cases ht₀ : t ≤ e
  · exact (hlocal ⟨ht, ht₀⟩).trans (le_max_left _ _)
  by_cases ht₁ : T ≤ t
  · rw [hvanish t ht₁, abs_zero]
    exact (by positivity : 0 ≤ M).trans (le_max_left _ _)
  exact (hD (mem_image_of_mem _ ⟨(le_of_not_ge ht₀), (le_of_not_ge ht₁)⟩)).trans
    (le_max_right _ _)

private def pairAdjustment (A : CollisionData) (adjusted : Bool) (i j : Spins 2)
    (t b : ℝ) : ℝ :=
  if adjusted ∧ mixedPair i ∧ mixedPair j then A.adjust t * A.bump b else 0

private theorem pairAdjustment_le (A : CollisionData) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (adjusted : Bool) (i j : Spins 2) (t b : ℝ), 0 < t →
      let r := (1 - b) / 2
      let d := r * (1 - r)
      0 ≤ d → |pairAdjustment A adjusted i j t b| ≤ B * d := by
  obtain ⟨D, hD, ha⟩ := exists_abs_adjust_le A
  let S := Icc (1 / 3 : ℝ) (2 / 3)
  have hc : ContinuousOn (fun b => |A.bump b|) S :=
    ((A.adjustment.1 0).1.continuous.abs).continuousOn
  obtain ⟨E, hE⟩ := (show IsCompact S from isCompact_Icc).bddAbove_image hc
  refine ⟨(36 / 5) * D * max E 0, by positivity, ?_⟩
  intro adjusted i j t b ht r d hd
  by_cases hzero : pairAdjustment A adjusted i j t b = 0
  · rw [hzero, abs_zero]
    positivity
  have hsel : adjusted ∧ mixedPair i ∧ mixedPair j := by
    by_contra h
    exact hzero (by rw [pairAdjustment, ite_eq_right h])
  have hfac : A.adjust t * A.bump b ≠ 0 := by
    simpa only [pairAdjustment, ite_eq_left hsel] using hzero
  have hb := A.adjustment.2.1 (subset_tsupport A.bump (right_ne_zero_of_mul hfac))
  have hb' : b ∈ S := ⟨hb.1.le, hb.2.le⟩
  have hd' : (5 / 36 : ℝ) ≤ d := by
    have h₁ : (1 - b) / 2 ≥ 1 / 6 := by linarith [hb.2]
    have h₂ : (1 - b) / 2 ≤ 1 / 3 := by linarith [hb.1]
    dsimp only [d, r]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 5/6 - (1-b)/2 by linarith)]
  rw [pairAdjustment, ite_eq_left hsel, abs_mul]
  calc
    _ ≤ D * max E 0 :=
      mul_le_mul (ha t ht) ((hE (mem_image_of_mem _ hb')).trans (le_max_left _ _))
        (abs_nonneg _) hD
    _ = (36 / 5) * D * max E 0 * (5 / 36 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)

private theorem pairAdjustment_eq_zero_of_one_le (A : CollisionData) (adjusted : Bool)
    (i j : Spins 2) {t : ℝ} (ht : 1 ≤ t) (b : ℝ) : pairAdjustment A adjusted i j t b = 0 := by
  obtain ⟨T, hT, hvanish⟩ := A.adjustment.2.2.2.2.1
  simp [pairAdjustment, hvanish t (hT.2.le.trans ht)]

private theorem norm_pairKernel_le (A : CollisionData) (c : Constants) (adjusted : Bool)
    (p q : Shell 2) (i j : Spins 2) (hn : ¬ (allScalar i ∧ allScalar j)) :
    let t := c.G * invariantMass (total p) ^ 2 / c.hbar
    let b := pairCos p q i j
    ‖pairKernel A c adjusted p q i j‖ ≤
      ‖treeEntry c p q i j‖ * |pairChargeMultiplier A t b| +
        ‖treeEntry c p q i j‖ * |pairAdjustment A adjusted i j t b| := by
  dsimp only
  rw [pairKernel, ite_eq_right hn, norm_mul, norm_div]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [Complex.norm_real, Real.norm_eq_abs]
  change ‖treeEntry c p q i j‖ / 2 *
    |pairChargeMultiplier A (c.G * invariantMass (total p) ^ 2 / c.hbar) (pairCos p q i j) +
      pairAdjustment A adjusted i j (c.G * invariantMass (total p) ^ 2 / c.hbar) (pairCos p q i j)| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ ‖treeEntry c p q i j‖ / 2)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (treeEntry c p q i j)]) (by positivity)

private def truncationSchurConstant (A : CollisionData) (C : ℝ) : ℝ :=
  2 * C * phaseTwo.real univ *
    (1 + 288 * (16 * Real.sqrt (2 * Real.exp 1) + |Real.log fractionPower + chiConstant A.χ|))

private theorem truncation_lintegral_bound (A : CollisionData) (u : Angle)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C) :
    (∫⁻ v, ENNReal.ofReal (2 * C * t * truncatedPole u (edgeFloor A t) v) ∂phaseTwo) ≤
      ENNReal.ofReal (truncationSchurConstant A C * Real.sqrt t) := by
  let M := phaseTwo.real univ
  let L := |Real.log fractionPower + chiConstant A.χ|
  let J := Real.log (2 / t)
  let s := Real.sqrt t
  have ht' : t = s * s := (Real.mul_self_sqrt ht.1.le).symm
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have hC' : 0 ≤ 2 * C * t := by positivity [ht.1]
  have hη := edgeFloor_pos A t
  have hJ : 0 ≤ J := Real.log_nonneg ((one_le_div ht.1).2 (ht.2.trans (by norm_num)))
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_truncatedPole u hη).const_mul _)
    (Eventually.of_forall fun v => mul_nonneg hC' (truncatedPole_nonneg u hη v))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_const_mul]
  have hlog : s * Real.log (edgeFloor A t)⁻¹ ≤ 16 * Real.sqrt (2 * Real.exp 1) + L := by
    have h := mul_le_mul_of_nonneg_left (edgeFloor_log_le A t) hs₀
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ (by linarith : J ≤ 1 + J) 2) hs₀
    have hb : s * (1 + J) ^ 2 ≤ 8 * Real.sqrt (2 * Real.exp 1) := by
      have hb := sqrt_mul_one_add_log_two_div_pow_le ht 2
      norm_num [Nat.factorial] at hb
      simpa only [s, J, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))] using hb
    have hL : s * L ≤ L := mul_le_of_le_one_left (abs_nonneg _) hs₁
    change s * _ ≤ _ at h
    change s * Real.log (edgeFloor A t)⁻¹ ≤ 16 * Real.sqrt (2 * Real.exp 1) + L
    change s * Real.log (edgeFloor A t)⁻¹ ≤ s * (2 * J^2 + L) at h
    nlinarith only [h, hsq, hb, hL]
  calc
    _ ≤ (2 * C * t) * (M * (1 + 288 * Real.log (edgeFloor A t)⁻¹)) :=
      mul_le_mul_of_nonneg_left (integral_truncatedPole_le u hη (min_le_left _ _)) hC'
    _ = (2 * C * M * s) * (s + 288 * (s * Real.log (edgeFloor A t)⁻¹)) := by
      rw [show 2 * C * t = 2 * C * (s*s) by rw [← ht']]
      ring
    _ ≤ _ := by
      have hb : s + 288 * (s * Real.log (edgeFloor A t)⁻¹) ≤
          1 + 288 * (16 * Real.sqrt (2 * Real.exp 1) + L) := by linarith only [hs₁, hlog]
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      dsimp only [truncationSchurConstant, M, L, s]
      ring

/-- A uniform weighted tree bound supplies both Schur integrals of every
nonscalar pair entry, with the same constant for both prescriptions. -/
theorem pairKernel_nonscalar_schur_of_tree_scale (A : CollisionData) (c : Constants)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (P : Four), ‖P.2‖ < P.1 →
      (∀ (u v : Angle) (i j : Spins 2),
        pairFraction u v * ‖treeEntry c (boostedRestPair P u) (boostedRestPair P v) i j‖ ≤
          C * (c.G * invariantMass P ^ 2 / c.hbar)) →
      ∀ (adjusted : Bool) (i j : Spins 2), ¬ (allScalar i ∧ allScalar j) → ∀ u : Angle,
        let l := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P u) (boostedRestPair P v) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal (S * l) ∧
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P v) (boostedRestPair P u) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal (S * l) := by
  obtain ⟨e, he, hcap⟩ := pairChargeMultiplier_small A
  obtain ⟨D, hD, haw⟩ := ordered_weight_away_zero A e he.1
  obtain ⟨B, hB, hadj⟩ := pairAdjustment_le A
  let U := truncationSchurConstant A C
  let K := C * D / Real.sqrt e
  have hK : 0 ≤ K := by positivity
  let V := (C * B + K) * phaseTwo.real univ
  have hU : 0 ≤ U := by unfold U truncationSchurConstant; positivity
  have hV : 0 ≤ V := by positivity
  refine ⟨U + V, add_nonneg hU hV, ?_⟩
  intro P hP htree adjusted i j hn u
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) _)) c.quantum
  let l := min 1 (Real.sqrt t)
  have hl : 0 ≤ l := le_min zero_le_one (Real.sqrt_nonneg _)
  have hel : t ≤ e → l = Real.sqrt t := fun he' =>
    min_eq_right (Real.sqrt_le_one.mpr (he'.trans he.2))
  let M (v w : Angle) := pairKernel A c adjusted (boostedRestPair P v) (boostedRestPair P w) i j
  let majorant (v w : Angle) := if t ≤ e then
    2 * C * t * truncatedPole v (edgeFloor A t) w else 0
  have hmaj (v w : Angle) : ‖M v w‖ ≤ (C * B + K) * l + majorant v w := by
    let b := pairCos (boostedRestPair P v) (boostedRestPair P w) i j
    let T := ‖treeEntry c (boostedRestPair P v) (boostedRestPair P w) i j‖
    have hf : (1 - b) / 2 * (1 - (1 - b) / 2) = pairFraction v w :=
      pairFraction_boostedRestPair P hP v w i j
    have hb : |b| ≤ 1 := (abs_pairCos_boostedRestPair P hP v w i j).trans_le (angle_fraction v w).1
    have hp : 0 ≤ pairFraction v w := (angle_fraction v w).2.1
    have hard := norm_pairKernel_le A c adjusted (boostedRestPair P v) (boostedRestPair P w) i j hn
    rw [total_boostedRestPair P hP v] at hard
    change ‖M v w‖ ≤ T * |pairChargeMultiplier A t b| +
      T * |pairAdjustment A adjusted i j t b| at hard
    have htree' : pairFraction v w * T ≤ C * t := htree v w i j
    have hAdjust := hadj adjusted i j t b ht (hf.symm ▸ hp)
    rw [hf] at hAdjust
    have hadjust : T * |pairAdjustment A adjusted i j t b| ≤ C * B * l := by
      by_cases hs : t ≤ 1
      · have hts : t ≤ Real.sqrt t := by
          simpa only [Real.sq_sqrt ht.le] using
            (show (Real.sqrt t)^2 ≤ Real.sqrt t by
              simpa only [pow_two] using mul_le_of_le_one_right (Real.sqrt_nonneg t)
                (Real.sqrt_le_one.mpr hs))
        calc
          _ ≤ T * (B * pairFraction v w) :=
            mul_le_mul_of_nonneg_left hAdjust (norm_nonneg _)
          _ = B * (pairFraction v w * T) := by ring
          _ ≤ B * (C * t) := mul_le_mul_of_nonneg_left htree' hB
          _ = C * B * t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (by simpa only [l, min_eq_right (Real.sqrt_le_one.mpr hs)] using hts) (by positivity)
      · rw [pairAdjustment_eq_zero_of_one_le A adjusted i j (le_of_not_ge hs), abs_zero, mul_zero]
        positivity
    have hcharge : T * |pairChargeMultiplier A t b| ≤ K * l + majorant v w := by
      by_cases hl : t ≤ e
      · dsimp only [majorant]
        rw [ite_eq_left hl]
        have h := norm_pairTree_mul_charge_small hcap ⟨ht, hl⟩ hb v w hf _ htree'
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
        linarith only [h, mul_nonneg hK (show 0 ≤ l from le_min zero_le_one (Real.sqrt_nonneg _))]
      · dsimp only [majorant]
        rw [ite_eq_right hl, add_zero]
        have hw : |pairChargeMultiplier A t b| ≤ (D / t) * pairFraction v w := by
          have h := haw t (le_of_not_ge hl) b hb
          dsimp only at h
          rw [hf] at h
          unfold pairChargeMultiplier
          dsimp only
          rwa [hf]
        calc
          _ ≤ T * ((D / t) * pairFraction v w) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ = (D / t) * (pairFraction v w * T) := by ring
          _ ≤ (D / t) * (C * t) := mul_le_mul_of_nonneg_left htree' (div_nonneg hD ht.le)
          _ = K * Real.sqrt e := by
            dsimp only [K]
            field_simp [ht.ne', (Real.sqrt_pos.mpr he.1).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_min (Real.sqrt_le_one.mpr he.2) (Real.sqrt_le_sqrt (le_of_not_ge hl))) hK
    refine hard.trans ((add_le_add hcharge hadjust).trans_eq ?_)
    ring
  have hsymm (v w : Angle) : majorant v w = majorant w v := by
    simp only [majorant, truncatedPole, pairFraction_comm v w]
  have hnonneg (v : Angle) : 0 ≤ majorant u v := by
    unfold majorant
    split
    · exact mul_nonneg (by positivity) (truncatedPole_nonneg u (edgeFloor_pos A t) v)
    · rfl
  have hbound : (∫⁻ v, ENNReal.ofReal (majorant u v) ∂phaseTwo) ≤ ENNReal.ofReal (U * l) := by
    by_cases hl : t ≤ e
    · simpa only [majorant, ite_eq_left hl, hel hl] using truncation_lintegral_bound A u ⟨ht, hl.trans he.2⟩ hC
    · simp [majorant, hl]
  have hfin : phaseTwo univ ≠ ∞ := measure_ne_top _ _
  have hsum : (∫⁻ v, ENNReal.ofReal ((C * B + K) * l + majorant u v) ∂phaseTwo) ≤
      ENNReal.ofReal ((U + V) * l) := by
    simp_rw [ENNReal.ofReal_add (by positivity : 0 ≤ (C * B + K) * l) (hnonneg _)]
    rw [lintegral_add_left measurable_const, lintegral_const,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (C * B + K) * l)]
    rw [show (C * B + K) * l * (phaseTwo univ).toReal = V * l by dsimp only [V, Measure.real]; ring,
      add_mul, ENNReal.ofReal_add (mul_nonneg hU hl) (mul_nonneg hV hl),
      add_comm (ENNReal.ofReal (U * l))]
    exact add_le_add_right hbound _
  constructor
  · refine (lintegral_mono fun v => ?_).trans hsum
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmaj u v)
  · refine (lintegral_mono fun v => ?_).trans hsum
    rw [← ofReal_norm, ← hsymm v u]
    exact ENNReal.ofReal_le_ofReal (hmaj v u)

theorem pairKernel_nonscalar_schur_of_tree (A : CollisionData) (c : Constants)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (P : Four), ‖P.2‖ < P.1 →
      (∀ (u v : Angle) (i j : Spins 2),
        pairFraction u v * ‖treeEntry c (boostedRestPair P u) (boostedRestPair P v) i j‖ ≤
          C * (c.G * invariantMass P ^ 2 / c.hbar)) →
      ∀ (adjusted : Bool) (i j : Spins 2), ¬ (allScalar i ∧ allScalar j) → ∀ u : Angle,
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P u) (boostedRestPair P v) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal S ∧
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P v) (boostedRestPair P u) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal S := by
  obtain ⟨S, hS, h⟩ := pairKernel_nonscalar_schur_of_tree_scale A c hC
  refine ⟨S, hS, fun P hP ht adjusted i j hn u => ?_⟩
  obtain ⟨hleft, hright⟩ := h P hP ht adjusted i j hn u
  have hle := ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hS (min_le_left 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))))
  exact ⟨hleft.trans hle, hright.trans hle⟩

/-- The actual nonscalar pair prescription has both angular Schur bounds
on all positive rest masses, without a restriction on the upper mass. -/
theorem pairKernel_nonscalar_rest_schur (A : CollisionData) (c : Constants) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ m > (0 : ℝ),
      ∀ (adjusted : Bool) (i j : Spins 2), ¬ (allScalar i ∧ allScalar j) → ∀ u : Angle,
        (∫⁻ v, ‖pairKernel A c adjusted (opposite m u.val) (opposite m v.val) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal S ∧
        (∫⁻ v, ‖pairKernel A c adjusted (opposite m v.val) (opposite m u.val) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal S := by
  obtain ⟨C, hC, hc⟩ := pair_tree_uniform c
  obtain ⟨S, hS, hs⟩ := pairKernel_nonscalar_schur_of_tree A c
    (mul_nonneg hC (div_nonneg c.quantum.le c.gravity.le))
  refine ⟨S, hS, fun m hm => ?_⟩
  have hP : ‖((m, 0) : Four).2‖ < ((m, 0) : Four).1 := by simpa using hm
  have hp (u : Angle) : boostedRestPair (m, 0) u = opposite m u.val := by
    funext j
    rw [boostedRestPair, boostTo_at_rest hm, invariantMass_rest m hm.le]
    rfl
  refine fun adjusted i j hn u => ?_
  have ht (v w : Angle) (a b : Spins 2) :
      pairFraction v w * ‖treeEntry c (boostedRestPair (m, 0) v) (boostedRestPair (m, 0) w) a b‖ ≤
        (C * (c.hbar / c.G)) * (c.G * invariantMass ((m, 0) : Four) ^ 2 / c.hbar) := by
    rw [hp, hp, invariantMass_rest m hm.le]
    have he : (C * (c.hbar / c.G)) * (c.G * m ^ 2 / c.hbar) = m ^ 2 * C := by
      field_simp [c.gravity.ne', c.quantum.ne']
    rw [he]
    exact hc m hm v w a b
  simpa only [hp] using hs (m, 0) hP ht adjusted i j hn u

/-- The scalar and nonscalar estimates give the exact lift Schur hypothesis
once the same invariant pole bound holds on every conserving boosted fibre. -/
theorem pairFibreSchurBound_of_tree (A : CollisionData) (c : Constants)
    (adjusted : Bool) (D : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (htree : ∀ P ∈ futureCone, P.1 ≤ D → ∀ (a b : Angle) (i j : Spins 2),
      pairFraction a b * ‖treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤
        C * (c.G * invariantMass P ^ 2 / c.hbar)) :
    PairFibreSchurBound (pairKernel A c adjusted) D := by
  intro i j
  by_cases h : allScalar i ∧ allScalar j
  · obtain ⟨S, hS, hs⟩ := scalar_pairKernel_fibre_rows A c adjusted i j h.1 h.2
    exact ⟨S, hS, fun P hP _ a => hs P hP a⟩
  obtain ⟨S, hS, hs⟩ := pairKernel_nonscalar_schur_of_tree A c hC
  exact ⟨S, hS, fun P hP hE a => hs P hP (htree P hP hE) adjusted i j h a⟩


/-- Both nonscalar Schur integrals retain the quadratic small-mass
scale of the actual kernel, including the bounded interior adjustment. -/
theorem pairKernel_nonscalar_schur_small (A : CollisionData) (c : Constants)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ e ∈ Ioc (0 : ℝ) 1, ∃ S : ℝ, 0 ≤ S ∧ ∀ P ∈ futureCone,
      (∀ (u v : Angle) (i j : Spins 2),
        pairFraction u v * ‖treeEntry c (boostedRestPair P u) (boostedRestPair P v) i j‖ ≤
          C * (c.G * invariantMass P ^ 2 / c.hbar)) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      t ≤ e →
      ∀ (adjusted : Bool) (i j : Spins 2), ¬ (allScalar i ∧ allScalar j) → ∀ u : Angle,
        let Sₜ := S * (t * (1 + Real.log (2 / t)) ^ 6)
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P u) (boostedRestPair P v) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal Sₜ ∧
        (∫⁻ v, ‖pairKernel A c adjusted (boostedRestPair P v) (boostedRestPair P u) i j‖ₑ ∂phaseTwo)
          ≤ ENNReal.ofReal Sₜ := by
  obtain ⟨e, he, hcap⟩ := pairChargeMultiplier_small A
  obtain ⟨B, hB, hadj⟩ := pairAdjustment_le A
  let L := |Real.log fractionPower + chiConstant A.χ|
  let M := phaseTwo.real univ
  let Q := 1 + 288 * (2 + L)
  let S := (2 * C * Q + C * B) * M
  refine ⟨e, he, S, by dsimp only [S, Q, L, M]; positivity, ?_⟩
  intro P hP htree t hte adjusted i j hn u Sₜ
  have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) _)) c.quantum
  have ht₁ : t ≤ 1 := hte.trans he.2
  let η := edgeFloor A t
  let f (v w : Angle) := truncatedPole v η w
  let b₀ := C * B * t
  let b₁ := 2 * C * t
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hb₁ : 0 ≤ b₁ := by dsimp only [b₁]; positivity
  have hf (v w : Angle) : 0 ≤ f v w := truncatedPole_nonneg v (edgeFloor_pos A t) w
  have hsym (v w : Angle) : f v w = f w v := by simp only [f, truncatedPole, pairFraction_comm v w]
  have hpoint (v w : Angle) :
      ‖pairKernel A c adjusted (boostedRestPair P v) (boostedRestPair P w) i j‖ ≤ b₀ + b₁ * f v w := by
    let b := pairCos (boostedRestPair P v) (boostedRestPair P w) i j
    let T := treeEntry c (boostedRestPair P v) (boostedRestPair P w) i j
    have hfrac : (1-b)/2*(1-(1-b)/2) = pairFraction v w := pairFraction_boostedRestPair P hP v w i j
    have hb : |b| ≤ 1 := (abs_pairCos_boostedRestPair P hP v w i j).trans_le (angle_fraction v w).1
    have htree' : pairFraction v w * ‖T‖ ≤ C * t := htree v w i j
    have hx := norm_pairTree_mul_charge_small hcap ⟨ht, hte⟩ hb v w hfrac T htree'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hx
    have ha := hadj adjusted i j t b ht (hfrac.symm ▸ (angle_fraction v w).2.1)
    rw [hfrac] at ha
    have hy : ‖T‖ * |pairAdjustment A adjusted i j t b| ≤ b₀ := by
      calc
        _ ≤ ‖T‖ * (B * pairFraction v w) := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = B * (pairFraction v w * ‖T‖) := by ring
        _ ≤ B * (C * t) := mul_le_mul_of_nonneg_left htree' hB
        _ = b₀ := by dsimp only [b₀]; ring
    have h := norm_pairKernel_le A c adjusted (boostedRestPair P v) (boostedRestPair P w) i j hn
    rw [total_boostedRestPair P hP v] at h
    exact h.trans ((add_le_add hx hy).trans_eq (add_comm _ _))
  let j₀ := Real.log (2 / t)
  let J := 1 + j₀
  have hj₀ : 0 ≤ j₀ := Real.log_nonneg ((one_le_div ht).mpr (ht₁.trans (by norm_num)))
  have hJ : 1 ≤ J := le_add_of_nonneg_right hj₀
  have hJ₂ : 1 ≤ J^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hJ 2
  have hJ₆ : J^2 ≤ J^6 := pow_le_pow_right₀ hJ (by norm_num)
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hlog : Real.log η⁻¹ ≤ (2 + L) * J^2 := by
    refine (edgeFloor_log_le A t).trans ?_
    calc
      2 * j₀ ^ 2 + L ≤ 2 * J ^ 2 + L * J ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj₀ (by dsimp only [J]; linarith) 2) (by norm_num))
        (le_mul_of_one_le_right (abs_nonneg _) hJ₂)
      _ = _ := by ring
  have hcapMass : 1 + 288 * Real.log η⁻¹ ≤ Q * J^2 := by
    calc
      _ ≤ J^2 + 288 * ((2 + L) * J^2) :=
        add_le_add hJ₂ (mul_le_mul_of_nonneg_left hlog (by norm_num))
      _ = _ := by dsimp only [Q]; ring
  have hInt : (∫⁻ v, ENNReal.ofReal (b₀ + b₁ * f u v) ∂phaseTwo) ≤ ENNReal.ofReal Sₜ := by
    have hfInt : Integrable (fun v => b₁ * f u v) phaseTwo :=
      (integrable_truncatedPole u hη).const_mul b₁
    have hboth : Integrable (fun v => b₀ + b₁ * f u v) phaseTwo :=
      (integrable_const b₀).add hfInt
    rw [← ofReal_integral_eq_lintegral_ofReal hboth
      (Eventually.of_forall fun v => add_nonneg hb₀ (mul_nonneg hb₁ (hf u v)))]
    apply ENNReal.ofReal_le_ofReal
    rw [show (∫ v, b₀ + b₁ * f u v ∂phaseTwo) =
        (∫ _ : Angle, b₀ ∂phaseTwo) + ∫ v, b₁ * f u v ∂phaseTwo
      from integral_add (integrable_const b₀) hfInt,
      integral_const, integral_const_mul]
    change M • b₀ + b₁ * (∫ v, f u v ∂phaseTwo) ≤ _
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hcut := (integral_truncatedPole_le u hη hη₁).trans (mul_le_mul_of_nonneg_left hcapMass hM)
    calc
      _ ≤ M * b₀ + b₁ * (M * (Q * J^2)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut hb₁)
      _ ≤ M * b₀ * J^2 + b₁ * (M * (Q * J^2)) := add_le_add (le_mul_of_one_le_right (mul_nonneg hM hb₀) hJ₂) le_rfl
      _ = S * (t * J^2) := by dsimp only [S, b₀, b₁]; ring
      _ ≤ Sₜ := by
        change _ ≤ S * (t * J^6)
        gcongr
  constructor
  · refine (lintegral_mono fun v => ?_).trans hInt
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpoint u v)
  · refine (lintegral_mono fun v => ?_).trans hInt
    rw [← ofReal_norm, hsym u v]
    exact ENNReal.ofReal_le_ofReal (hpoint v u)

end QG.Scalar.Scattering
