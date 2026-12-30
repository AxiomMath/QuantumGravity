import QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

/-! A finite squared row bound for the original mark, uniform over the whole future cone. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem originalMarkSquareBound_le_const (A : CollisionData) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, m / c.mass ∈ Ioo (0 : ℝ) (1/2) →
      let t := m / c.mass
      let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
        (2 * c.vertex * m) / Real.sqrt 3
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) ≤
        ENNReal.ofReal C * phaseTwo univ * solid univ := by
  have hc : Continuous (fun t => |A.ceiling t|) := ((A.windows.1 0).2.continuous).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (1/2 : ℝ))).image hc).bddAbove
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  let Q := (c.vertex * c.mass)^3 / Real.sqrt 3
  let N := (2 * Real.pi)^3 * 2
  have hQ : 0 ≤ Q := by
    unfold Q
    have hv := vertex_pos c
    have hm := planck_pos c
    positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨(M * Q * 2)^2 * 2 / N, by positivity, ?_⟩
  intro m hm
  let t := m / c.mass
  have ht : 0 < t := hm.1
  have ht' : t < 1 := hm.2.trans (by norm_num)
  have hmt : m = c.mass * t := by unfold t; field_simp [(planck_pos c).ne']
  have ha : |A.ceiling t| ≤ M := hM ⟨t, ⟨hm.1.le, hm.2.le⟩, rfl⟩
  have hlog : |Real.log t| ≤ t⁻¹ := by
    rw [abs_of_neg (Real.log_neg ht ht'), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)).trans (sub_le_self _ zero_le_one)
  have hq : t^3 * (1 + |Real.log t|) ≤ t^2 * 2 := by
    have h₁ : 1 + |Real.log t| ≤ 2 * t⁻¹ := by
      have hi : 1 ≤ t⁻¹ := by
        rw [← one_div, le_div_iff₀ ht, one_mul]
        exact ht'.le
      linarith
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg ht.le 3)).trans_eq ?_
    field_simp [ht.ne']
  let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
    (2 * c.vertex * m) / Real.sqrt 3
  have hB : 0 ≤ B := by
    unfold B
    have hv := vertex_pos c
    have hm₀ := mul_pos (planck_pos c) ht
    rw [← hmt] at hm₀
    positivity
  have hB' : B ≤ (M * Q * 2) * t^2 := by
    have he : B = |A.ceiling t| * Q * (t^3 * (1 + |Real.log t|)) := by
      unfold B Q
      rw [hmt]
      ring
    rw [he]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right ha hQ) hq (by positivity)
      (mul_nonneg hM₀ hQ)).trans_eq ?_
    ring
  have hsq : B^2 ≤ (M * Q * 2)^2 * t^4 := by
    rw [← show ((M * Q * 2) * t^2)^2 = (M * Q * 2)^2 * t^4 by ring]
    exact (sq_le_sq₀ hB (by positivity)).mpr hB'
  have hBL : B^2 * (2 * |Real.log t| / N) ≤ (M * Q * 2)^2 * 2 / N := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    calc
      _ ≤ ((M * Q * 2)^2 * t^4) * (2 * t⁻¹) := by
        gcongr
      _ = ((M * Q * 2)^2 * 2) * t^3 := by
        field_simp [ht.ne']
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ ht.le ht'.le)
  change (ENNReal.ofReal (B^2) * phaseTwo univ) *
    (solid univ * ENNReal.ofReal (2 * |Real.log t| / N)) ≤ _
  rw [show (ENNReal.ofReal (B^2) * phaseTwo univ) *
      (solid univ * ENNReal.ofReal (2 * |Real.log t| / N)) =
      (ENNReal.ofReal (B^2) * ENNReal.ofReal (2 * |Real.log t| / N)) *
        phaseTwo univ * solid univ by ac_rfl, ← ENNReal.ofReal_mul (sq_nonneg B)]
  gcongr

/-- There is a single finite row constant for every positive common mass,
every spatial boost, every incoming direction and every screen entry. -/
theorem exists_originalMark_square_row_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ u : Angle, ∀ i j : Axis,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          (originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2)
        ∂phaseTwo) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hB⟩ := originalMarkSquareBound_le_const A c
  let R := ENNReal.ofReal C * phaseTwo univ * solid univ
  have hR : R ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hs : solid univ ≠ ⊤ := by
      unfold solid
      exact measure_ne_top _ _
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hs
  refine ⟨R.toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal hR]
  intro P hP u i j
  let t := invariantMass P / c.mass
  have ht₀ : 0 < t := div_pos (invariantMass_pos_of_future P hP) (planck_pos c)
  by_cases ht : t < 1/2
  · refine (lintegral_originalMark_at_total_uniform A c hA _ hP (total_boostedRestPair P hP u)
      ⟨ht₀, ht⟩ i j).trans ?_
    exact hB (invariantMass P) ⟨ht₀, ht⟩
  · have hz (k : Space3) (n : Angle) :
      originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j = 0 := by
      unfold originalMark
      dsimp only
      rw [total_boostedRestPair P hP u, show A.ceiling (invariantMass P / c.mass) = 0
        from A.windows.2.2.1 t (le_of_not_gt ht)]
      simp only [zero_mul, zero_div]
    simp [hz]

end QG.Scalar.Scattering
