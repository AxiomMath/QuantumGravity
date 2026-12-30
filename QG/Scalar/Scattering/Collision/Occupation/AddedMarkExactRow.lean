import QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergyRow

/-! The unsuppressed energy-normalized marked row needed for the exact band price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

open private total_markedTripleAtTotal from QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergyRow

/-- Uniform in the incoming direction and spins on the exact conserving
three-body fibre at every future timelike total. -/
theorem exists_energyNormalizedAddedMark_exact_square_row_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData), A.Rs ≤ 1/2 →
      ∀ P ∈ futureCone, ∀ (u : Angle) (i : Spins 2) (j : Spins 3),
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          ‖energyNormalizedAddedMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2)
        ∂phaseTwo) ≤
        ENNReal.ofReal (C * (invariantMass P)^2 *
          (1 + |Real.log (c.vertex * invariantMass P)|)^b) * phaseTwo univ * solid univ := by
  obtain ⟨C, hC, b, hpoint⟩ := exists_energyNormalizedAddedMark_boosted_bound c
  let d := ((2 * Real.pi)^3 * 2)
  refine ⟨C^2 * (2/d), by unfold d; positivity, 2*b+1, ?_⟩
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
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.ofReal_le_ofReal
    change B^2 * (2 * |Real.log z| / d) ≤ (C^2 * (2/d)) * m^2 * (1+|Real.log z|)^(2*b+1)
    have hℓeq : ℓ = 1 + |Real.log z| := by
      dsimp only [ℓ]
      rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hz hz₁)]
    have hlogle : |Real.log z| ≤ 1 + |Real.log z| := by linarith
    calc
      _ = (C^2 * (2/d)) * m^2 * (1 + |Real.log z|)^(2*b) * |Real.log z| := by
        dsimp only [B]
        rw [hℓeq, mul_pow, mul_pow, Nat.mul_comm 2 b, pow_mul]
        ring
      _ ≤ (C^2 * (2/d)) * m^2 * (1 + |Real.log z|)^(2*b) * (1+|Real.log z|) :=
        mul_le_mul_of_nonneg_left hlogle (by unfold d; positivity)
      _ = _ := by rw [pow_succ]; ring
  · have hwin (k : Space3) (n : Angle) : markedWindow A c p (q k n) 2 = 0 := by
      by_contra hn
      have hc := (markedWindow_cuts A c p (q k n) 2 (by simpa only [hp] using hm) hn).ceiling
      rw [markedZ, hp] at hc
      exact hz₁ (hc.trans_le (hA.trans (by norm_num)))
    change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * ‖energyNormalizedAddedMark A c p (q k n) 2 i j‖^2) ∂phaseTwo) ≤ _
    simp [energyNormalizedAddedMark, addedMarkSlot_eq_zero_of_window_zero A c p _ 2 i j (hwin _ _)]


end QG.Scalar.Scattering
