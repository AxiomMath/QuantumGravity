import QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergy

/-! The normalized added mark has a uniform squared row bound, including
the limit at zero invariant mass. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem total_markedTripleAtTotal (P : Four) (k : Space3)
    (hk : k ∈ threeBodySoftDomain P) (n : Angle) :
    total (markedTripleAtTotal P k n) = P := by
  have h := total_boostedRestPair_add_nullVec P k hk n
  simp only [total, Fin.sum_univ_two] at h
  rw [total, Fin.sum_univ_three]
  change nullVec (boostedRestPair (P - nullVec k) n 0) +
    nullVec (boostedRestPair (P - nullVec k) n 1) + nullVec k = P
  exact h

private theorem scalar_suppression_le (b : ℕ) {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) :
    z^2 * (1 + Real.log (1/z)) ^ (2*b) * |Real.log z| ≤
      ((2*b+1).factorial : ℝ) * Real.exp 1 := by
  let ℓ := 1 + Real.log (1/z)
  have hlog : 0 ≤ Real.log (1/z) :=
    Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa only [one_mul] using hz₁.le))
  have hℓ : 0 ≤ ℓ := by unfold ℓ; linarith
  have ha : |Real.log z| ≤ ℓ := by
    rw [abs_of_neg (Real.log_neg hz hz₁), one_div, Real.log_inv] at *
    unfold ℓ
    rw [one_div, Real.log_inv]
    linarith
  have he : Real.exp ℓ = Real.exp 1 * (1 / z) := by
    unfold ℓ
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have hpow : ℓ ^ (2*b+1) ≤ Real.exp ℓ * ((2*b+1).factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp ℓ hℓ (2*b+1))
  calc
    _ ≤ z^2 * ℓ ^ (2*b) * ℓ := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = z^2 * ℓ ^ (2*b+1) := by rw [pow_succ ℓ (2*b), mul_assoc]
    _ ≤ z^2 * (Real.exp ℓ * ((2*b+1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = z * (((2*b+1).factorial : ℝ) * Real.exp 1) := by
      rw [he]
      field_simp [hz.ne']
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hz₁.le

/-- Uniform in the incoming direction and spins on the exact conserving
three-body fibre at every future timelike total. -/
theorem exists_energyNormalizedAddedMark_square_row_bound (c : Constants) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ (A : CollisionData), A.Rs ≤ 1/2 →
      ∀ P ∈ futureCone, ∀ (u : Angle) (i : Spins 2) (j : Spins 3),
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          ‖energyNormalizedAddedMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2)
        ∂phaseTwo) ≤ R := by
  obtain ⟨C, hC, b, hpoint⟩ := exists_energyNormalizedAddedMark_boosted_bound c
  let d := ((2 * Real.pi)^3 * 2)
  let V := (C/c.vertex)^2 * (2/d) * (((2*b+1).factorial : ℝ) * Real.exp 1)
  let R := ENNReal.ofReal V * phaseTwo univ * solid univ
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hRf : R ≠ ⊤ := by unfold R solid; finiteness
  refine ⟨R, hRf, ?_⟩
  intro A hA P hP u i j
  let p := boostedRestPair P u
  let q := markedTripleAtTotal P
  let m := invariantMass P
  let z := c.vertex * m
  let ℓ := 1 + Real.log (1/z)
  let B := C * m * ℓ^b
  let lo := m * z^6
  let hi := m * z^4
  have hp : total p = P := total_boostedRestPair P hP u
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  by_cases hz₁ : z < 1
  · have hlo : 0 < lo := mul_pos hm (pow_pos hz _)
    have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le hz₁.le (by decide : 4 ≤ 6)) hm.le
    have hℓ : 0 ≤ ℓ := by
      have hlog := Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa only [one_mul] using hz₁.le))
      dsimp only [ℓ]
      linarith
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC hm.le) (pow_nonneg hℓ _)
    have hlog : Real.log (hi / lo) = 2 * |Real.log z| := by
      have he : hi / lo = (z ^ 2)⁻¹ := by unfold hi lo; field_simp [hm.ne', hz.ne']
      rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg hz hz₁)]
      ring
    let K (k : Space3) (n : Angle) := energyNormalizedAddedMark A c p (q k n) 2 i j
    have hG : (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k * ‖K k n‖^2) ∂phaseTwo) ≤
        (ENNReal.ofReal (B^2) * phaseTwo univ) *
          (solid univ * ENNReal.ofReal (Real.log (hi / lo) / d)) := by
      apply lintegral_restSoftBand_bound hP hlo hhi hB
      · intro k hkd n hk _
        have hq : total (q k n) = P := total_markedTripleAtTotal P k hkd n
        have he := hpoint A p (q k n) 2 i j hA (by rwa [hp]) (hp.trans hq.symm)
          (by rwa [hp]) (by simpa only [hp, show q k n 2 = k from rfl] using hlo.trans_le hk)
        simpa only [K, hp, B, ℓ, show q k n 2 = k from rfl] using he
      · intro k _ n hk
        have hwin : markedWindow A c p (q k n) 2 = 0 := by
          by_contra h
          have hc := markedWindow_cuts A c p (q k n) 2 (by simpa only [hp] using hm) h
          have hZ : markedZ c p = z := by rw [markedZ, hp]
          have hR : markedRho p (q k n) 2 = restSoftEnergy P k / m := by
            rw [markedRho_eq_restSoftEnergy, hp]
            rfl
          have hlow := hc.softLower
          have hhigh := hc.softUpper
          rw [hZ, hR] at hlow hhigh
          have hl := (lt_div_iff₀ hm).mp hlow
          have hu := (div_lt_iff₀ hm).mp hhigh
          exact hk ⟨by simpa only [lo, mul_comm m] using hl.le,
            by simpa only [hi, mul_comm m] using hu.le⟩
        simp only [K, energyNormalizedAddedMark, addedMarkSlot_eq_zero_of_window_zero A c p (q k n)
          2 i j hwin, zero_div]
    refine hG.trans ?_
    rw [hlog]
    have he : (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log z|) / d)) =
          ENNReal.ofReal (B^2 * ((2 * |Real.log z|) / d)) * phaseTwo univ * solid univ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      ac_rfl
    rw [he]
    unfold R
    gcongr
    have hmz : m = z/c.vertex := by
      change m = (c.vertex * m) / c.vertex
      field_simp [(vertex_pos c).ne']
    calc
      _ = ((C/c.vertex)^2 * (2/d)) * (z^2 * ℓ^(2*b) * |Real.log z|) := by
        change (C*m*ℓ^b)^2 * (2*|Real.log z|/d) = _
        rw [hmz, pow_mul ℓ 2 b]
        ring
      _ ≤ V := mul_le_mul_of_nonneg_left (scalar_suppression_le b hz hz₁) (by positivity)
  · have hwin (k : Space3) (n : Angle) : markedWindow A c p (q k n) 2 = 0 := by
      by_contra hn
      have hc := (markedWindow_cuts A c p (q k n) 2 (by simpa only [hp] using hm) hn).ceiling
      rw [markedZ, hp] at hc
      exact hz₁ (hc.trans_le (hA.trans (by norm_num)))
    change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * ‖energyNormalizedAddedMark A c p (q k n) 2 i j‖^2)
      ∂phaseTwo) ≤ R
    simp [energyNormalizedAddedMark, addedMarkSlot_eq_zero_of_window_zero A c p _ 2 i j (hwin _ _)]

end QG.Scalar.Scattering
