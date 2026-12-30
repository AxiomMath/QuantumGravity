import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

/-! Squared fibre estimates for the angularly localized physical marks. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private total_markedTripleAtTotal from QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea

private theorem mark_band_square_le {s C V : ℝ} {b k : ℕ}
    (hs : 0 < s)
    (h : s * (1 + |Real.log s|)^(2*b+1) ≤ C / ((k : ℝ) + 1)^4) :
    let d := (2 * Real.pi)^3 * 2
    (V * s^3 * (1 + |Real.log s|)^b)^2 * (2 * |Real.log s| / d) ≤
      (V^2 * (2 / d) * C) * s^5 / ((k : ℝ) + 1)^4 := by
  intro d
  let J := 1 + |Real.log s|
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  calc
    _ = (V^2 * (2/d)) * (s^6 * (J^(2*b) * |Real.log s|)) := by
      dsimp only [J]
      rw [pow_mul', pow_two ((1 + |Real.log s|)^b)]
      ring
    _ ≤ (V^2 * (2/d)) * (s^6 * (J^(2*b) * J)) := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = (V^2 * (2/d) * s^5) * (s * J^(2*b+1)) := by rw [pow_succ]; ring
    _ ≤ (V^2 * (2/d) * s^5) * (C / ((k : ℝ) + 1)^4) := by
      exact mul_le_mul_of_nonneg_left h (by dsimp only [d]; positivity)
    _ = _ := by ring

private theorem real_weighted_square_le (d : Data) (k : ℕ) (z y : ℝ) :
    (d.angular k z * y)^2 ≤ y^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (d.nonneg _ _)
    (lowerClock_angular_le_one d _ _))

/-- The original scalar mark, with the actual angular multiplier, has a
row bound on the canonical last-leg soft chart. Its square retains
the fifth power of the invariant mass ratio. -/
theorem lowerClock_originalMark_band_square_row (D : Data) (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) (P : Four), P ∈ futureCone →
      let t := invariantMass P / c.mass
      t < 1 / 2 → ∀ (a : Angle) (i j : Axis),
        let p := boostedRestPair P a
        let q := markedTripleAtTotal P
        (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure l * ((D.angular k (originalDistance p (q l n) 2)) *
            originalMark A c p (q l n) 2 i j)^2) ∂phaseTwo) ≤
          ENNReal.ofReal (C * t^5 / ((k : ℝ) + 1)^4) * phaseTwo univ * solid univ := by
  obtain ⟨L, hL, hmass⟩ := lowerClock_originalMark_band_mass D A c
  obtain ⟨C₀, hC₀, hE⟩ := lowerClock_marked_band_envelope L hL (2*1+1)
  have hc : Continuous (fun t => |A.ceiling t|) := ((A.windows.1 0).2.continuous).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).image hc).bddAbove
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  let Q := (c.vertex * c.mass)^3 / Real.sqrt 3
  let V := M * Q
  let d := (2 * Real.pi)^3 * 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity [vertex_pos c, planck_pos c]
  have hV : 0 ≤ V := mul_nonneg hM₀ hQ
  refine ⟨V^2 * (2/d) * C₀, by dsimp only [d]; positivity, ?_⟩
  intro k P hP t ht a i j p q
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have ht₀ : 0 < t := div_pos hm (planck_pos c)
  have hp : total p = P := total_boostedRestPair P hP a
  let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * m) / Real.sqrt 3
  by_cases hk : k = 0 ∨ t < Real.exp (1 - (4 : ℝ)^k / L)
  · have hb : B ≤ V * t^3 * (1 + |Real.log t|) := by
      have he : B = (|A.ceiling t| * Q) * (t^3 * (1 + |Real.log t|)) := by
        have hmt : m = c.mass * t := by dsimp only [t, m]; field_simp [(planck_pos c).ne']
        unfold B Q
        rw [hmt]
        ring
      rw [he, mul_assoc V]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM ⟨t, ⟨ht₀.le, ht.le⟩, rfl⟩) hQ) (by positivity)
    have hB : 0 ≤ B := by dsimp only [B]; positivity [vertex_pos c]
    have hb' : B^2 * (2 * |Real.log t| / d) ≤
        (V^2 * (2/d) * C₀) * t^5 / ((k : ℝ) + 1)^4 := by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hB hb 2) (by dsimp only [d]; positivity)).trans ?_
      have ht₁ : t ≤ 1 := ht.le.trans (by norm_num)
      simpa only [pow_one] using mark_band_square_le (b := 1) (V := V) ht₀
        (hE k ⟨ht₀, ht₁⟩ hk)
    calc
      _ ≤ ∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure l * (originalMark A c p (q l n) 2 i j)^2) ∂phaseTwo :=
        lintegral_mono fun l => lintegral_mono fun n => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (real_weighted_square_le D k _ _)
            (by unfold legMeasure; positivity))
      _ ≤ (ENNReal.ofReal (B^2) * phaseTwo univ) *
          (solid univ * ENNReal.ofReal (2 * |Real.log t| / d)) :=
        lintegral_originalMark_at_total_uniform A c hA p hP hp ⟨ht₀, ht⟩ i j
      _ = ENNReal.ofReal (B^2 * (2 * |Real.log t| / d)) * phaseTwo univ * solid univ := by
        rw [ENNReal.ofReal_mul (sq_nonneg B)]
        ac_rfl
      _ ≤ _ := by gcongr
  · have hz (l : Space3) (n : Angle) :
        D.angular k (originalDistance p (q l n) 2) * originalMark A c p (q l n) 2 i j = 0 := by
      by_contra hn
      apply hk
      right
      have ht' : 0 < invariantMass (total p) / c.mass := by rwa [hp]
      have h := hmass k p (q l n) 2 i j ht' (fun h => hk (Or.inl h))
        (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
      rwa [hp] at h
    simp [hz]

/-- The added last-slot mark with its actual hard-angle multiplier has
the summable squared physical bound uniformly in the incoming direction. -/
theorem lowerClock_addedMark_band_square_row (D : Data) (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) (P : Four), P ∈ futureCone →
      let z := c.vertex * invariantMass P
      z < 1 → ∀ (a : Angle) (i : Spins 2) (j : Spins 3),
        let p := boostedRestPair P a
        let q := markedTripleAtTotal P
        (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure l * ‖(D.angular k (hardDistance p (q l n) 2) : ℂ) *
            addedMarkSlot A c p (q l n) 2 i j‖^2) ∂phaseTwo) ≤
          ENNReal.ofReal (C * z^5 / ((k : ℝ) + 1)^4) * phaseTwo univ * solid univ := by
  obtain ⟨L, hL, hmass⟩ := lowerClock_addedMark_band_mass D A c
  obtain ⟨S, hS, b, hpoint⟩ := exists_markedWindow_tree_boosted_bound c
  obtain ⟨C₀, hC₀, hE⟩ := lowerClock_marked_band_envelope L hL (2*b+1)
  let d := (2 * Real.pi)^3 * 2
  let V := S / c.vertex^3
  have hV : 0 ≤ V := div_nonneg hS (pow_nonneg (vertex_pos c).le _)
  refine ⟨V^2 * (2/d) * C₀, by dsimp only [d]; positivity, ?_⟩
  intro k P hP z hz a i j p q
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hz₀ : 0 < z := mul_pos (vertex_pos c) hm
  have hp : total p = P := total_boostedRestPair P hP a
  by_cases hk : k = 0 ∨ z < Real.exp (1 - (4 : ℝ)^k / L)
  · have hlog : Real.log (1/z) = |Real.log z| := by
      rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hz₀ hz)]
    have hscale : S * m^3 = V * z^3 := by
      change S * m^3 = S / c.vertex^3 * (c.vertex * m)^3
      rw [mul_pow]
      field_simp [(vertex_pos c).ne']
    let B := S * m^3 * (1 + Real.log (1/z))^b
    let lo := m * z^6
    let hi := m * z^4
    have hlo : 0 < lo := mul_pos hm (pow_pos hz₀ _)
    have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz₀.le hz.le (by decide : 4 ≤ 6)) hm.le
    have hB₀ : 0 ≤ B := by
      rw [show B = S * m^3 * (1 + |Real.log z|)^b from by simp only [B, hlog]]
      positivity
    have hratio : Real.log (hi / lo) = 2 * |Real.log z| := by
      have he : hi / lo = (z ^ 2)⁻¹ := by
        dsimp only [hi, lo]
        field_simp [hm.ne', hz₀.ne']
      rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg hz₀ hz)]
      ring
    have hB : B^2 * (2 * |Real.log z| / d) ≤
        (V^2 * (2 / d) * C₀) * z^5 / ((k : ℝ) + 1)^4 := by
      dsimp only [B]
      rw [hlog, hscale]
      exact mark_band_square_le hz₀ (hE k ⟨hz₀, hz.le⟩ hk)
    calc
      _ ≤ ∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure l * ‖addedMarkSlot A c p (q l n) 2 i j‖^2) ∂phaseTwo := by
        apply lintegral_mono fun l => lintegral_mono fun n => ?_
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by unfold legMeasure; positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.nonneg _ _)]
        exact real_weighted_square_le D k _ _
      _ ≤ (ENNReal.ofReal (B^2) * phaseTwo univ) *
          (solid univ * ENNReal.ofReal (Real.log (hi / lo) / d)) := by
        apply lintegral_restSoftBand_bound hP hlo hhi hB₀
        · intro l hld n hl _
          have hq : total (q l n) = P := total_markedTripleAtTotal P l hld n
          have he := hpoint A p (q l n) 2 i j hA (by rwa [hp]) (hp.trans hq.symm)
            (by rwa [hp]) (by simpa only [hp, show q l n 2 = l from rfl] using hlo.trans_le hl)
          simpa only [hp, B, show q l n 2 = l from rfl] using
            (norm_addedMarkSlot_le A c p (q l n) 2 i j).trans he
        · intro l _ n hl
          apply addedMarkSlot_eq_zero_of_window_zero
          by_contra hn
          have hc := markedWindow_cuts A c p (q l n) 2 (by simpa only [hp] using hm) hn
          have hZ : markedZ c p = z := by rw [markedZ, hp]
          have hR : markedRho p (q l n) 2 = restSoftEnergy P l / m := by
            rw [markedRho_eq_restSoftEnergy, hp]
            rfl
          have hlow := hc.softLower
          have hhigh := hc.softUpper
          rw [hZ, hR] at hlow hhigh
          exact hl ⟨by simpa only [lo, mul_comm m] using ((lt_div_iff₀ hm).1 hlow).le,
            by simpa only [hi, mul_comm m] using ((div_lt_iff₀ hm).1 hhigh).le⟩
      _ = ENNReal.ofReal (B^2 * (2 * |Real.log z| / d)) * phaseTwo univ * solid univ := by
        rw [hratio]
        rw [ENNReal.ofReal_mul (sq_nonneg B)]
        ac_rfl
      _ ≤ _ := by gcongr
  · have hz' (l : Space3) (n : Angle) :
        (D.angular k (hardDistance p (q l n) 2) : ℂ) *
          addedMarkSlot A c p (q l n) 2 i j = 0 := by
      by_contra hn
      apply hk
      right
      have ha : D.angular k (hardDistance p (q l n) 2) ≠ 0 :=
        fun he => hn (by rw [he, Complex.ofReal_zero, zero_mul])
      have hwindow : markedWindow A c p (q l n) 2 ≠ 0 :=
        fun he => right_ne_zero_of_mul hn (addedMarkSlot_eq_zero_of_window_zero A c _ _ _ _ _ he)
      have hm' : 0 < invariantMass (total p) := by rwa [hp]
      have h := hmass k p (q l n) 2 hm' (fun h => hk (Or.inl h)) ha hwindow
      rwa [markedZ, hp] at h
    simp [hz']

end QG.Scalar.Scattering
