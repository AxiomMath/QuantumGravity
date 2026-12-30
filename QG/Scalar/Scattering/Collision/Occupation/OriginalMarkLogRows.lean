import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogEnvelope
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedBandRows
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff

/-! Exact coarea rows for the original scalar-mark jets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private total_markedTripleAtTotal from QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergyRow
open private phaseTwo_mass_ne_top solid_mass_ne_top from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedBandRows
open private originalMarkWickLogSlot_cases from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff

def originalMarkRelativeLogSlotNormalized (A : CollisionData) (c : Constants)
    (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) : ℝ :=
  originalMarkRelativeLogSlot A c k p q a i j / addedMarkEnergyDenominator p q a

theorem measurable_originalMarkRelativeLogSlotNormalized (A : CollisionData) (c : Constants)
    (k : ℕ) (a : Fin 3) (i j : Axis) :
    Measurable (fun z : Shell 2 × Shell 3 =>
      originalMarkRelativeLogSlotNormalized A c k z.1 z.2 a i j) := by
  exact (measurable_originalMarkRelativeLogSlot A c k a i j).div
    (by unfold addedMarkEnergyDenominator hardEnergyProduct; fun_prop)

theorem originalMarkRelativeLogSlotNormalized_output_permute (A : CollisionData) (c : Constants)
    (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) :
    originalMarkRelativeLogSlotNormalized A c k p (q ∘ markedOutputPermutation a) 2 i j =
      originalMarkRelativeLogSlotNormalized A c k p q a i j := by
  have h₂ : markedOutputPermutation (2 : Fin 3) = Equiv.refl (Fin 3) := by
    ext l
    fin_cases l <;> rfl
  have hJ : originalMarkRelativeLogSlot A c k p (q ∘ markedOutputPermutation a) 2 i j =
      originalMarkRelativeLogSlot A c k p q a i j := by
    have he (h : ℝ) :
        Real.exp h * originalMark A c (Real.exp h • p)
            (Real.exp h • (q ∘ markedOutputPermutation a)) 2 i j =
          Real.exp h * originalMark A c (Real.exp h • p) (Real.exp h • q) a i j := by
      change Real.exp h * originalMark A c (Real.exp h • p)
        ((Real.exp h • q) ∘ markedOutputPermutation a) 2 i j = _
      rw [originalMark_cyclic_slot]
    simp only [originalMarkRelativeLogSlot, he]
  simp only [originalMarkRelativeLogSlotNormalized, hJ, addedMarkEnergyDenominator,
    hardEnergyProduct, h₂, Equiv.refl_apply, Function.comp_apply]

theorem exists_originalMarkRelativeLogSlot_exact_square_row (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ P ∈ futureCone, ∀ (u : Angle) (i j : Axis),
      (∫⁻ v in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure v * ‖(originalMarkRelativeLogSlotNormalized A c k
          (boostedRestPair P u) (markedTripleAtTotal P v n) 2 i j : ℂ)‖^2) ∂phaseTwo) ≤
        ENNReal.ofReal (C * (invariantMass P)^2 *
          (1 + |Real.log (invariantMass P / c.mass)|)^3) * phaseTwo univ * solid univ := by
  obtain ⟨C, hC, hpoint⟩ := exists_originalMarkRelativeLogSlot_normalized_envelope A c k hA
  let d := ((2 * Real.pi)^3 * 2)
  refine ⟨C^2 * (2/d), by unfold d; positivity, ?_⟩
  intro P hP u i j
  let p := boostedRestPair P u
  let q := markedTripleAtTotal P
  let m := invariantMass P
  let z := m / c.mass
  let ℓ := 1 + |Real.log z|
  let B := C * m * ℓ
  let lo := m * z^6
  let hi := m * z^4
  let N (v : Space3) (n : Angle) : ℂ := originalMarkRelativeLogSlotNormalized A c k p (q v n) 2 i j
  have hp : total p = P := total_boostedRestPair P hP u
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hz : 0 < z := div_pos hm (planck_pos c)
  have hrow (v : Space3) (hvd : v ∈ threeBodySoftDomain P) (n : Angle) :
      ‖N v n‖ ≤ if z ≤ 1/2 ∧ z^6 ≤ restSoftEnergy P v/m ∧ restSoftEnergy P v/m ≤ z^4 then
        B/restSoftEnergy P v else 0 := by
    have hq : total (q v n) = P := total_markedTripleAtTotal P v hvd n
    have h := hpoint p (q v n) 2 i j (hp.symm ▸ hP) (hp.trans hq.symm)
    simpa only [N, originalMarkRelativeLogSlotNormalized, Complex.norm_real, Real.norm_eq_abs, hp, m, z, B, ℓ, markedRho_eq_restSoftEnergy, show q v n 2 = v from rfl] using h
  by_cases hzr : z ≤ 1/2
  · have hz₁ : z < 1 := hzr.trans_lt (by norm_num)
    have hlo : 0 < lo := mul_pos hm (pow_pos hz _)
    have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le hz₁.le (by decide : 4 ≤ 6)) hm.le
    have hB : 0 ≤ B := by unfold B ℓ; positivity
    have hlog : Real.log (hi / lo) = 2 * |Real.log z| := by
      have he : hi / lo = (z ^ 2)⁻¹ := by unfold hi lo; field_simp [hm.ne', hz.ne']
      rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg hz hz₁)]
      ring
    have hbound :
        (∫⁻ v in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure v * ‖N v n‖^2) ∂phaseTwo) ≤
          (ENNReal.ofReal (B^2) * phaseTwo univ) *
            (solid univ * ENNReal.ofReal (Real.log (hi / lo) / d)) := by
      apply lintegral_restSoftBand_bound hP hlo hhi hB N
      · intro v hvd n hvl hvh
        have hl : z^6 ≤ restSoftEnergy P v/m := by
          rw [le_div_iff₀ hm, mul_comm]; exact hvl
        have hh : restSoftEnergy P v/m ≤ z^4 := by
          rw [div_le_iff₀ hm, mul_comm]; exact hvh
        simpa only [ite_eq_left (And.intro hzr (And.intro hl hh))] using hrow v hvd n
      · intro v hvd n hv
        have hn : ¬(z ≤ 1/2 ∧ z^6 ≤ restSoftEnergy P v/m ∧ restSoftEnergy P v/m ≤ z^4) := by
          rintro ⟨_, hl, hh⟩
          apply hv
          change lo ≤ restSoftEnergy P v ∧ restSoftEnergy P v ≤ hi
          exact ⟨by simpa only [lo, mul_comm m] using (le_div_iff₀ hm).mp hl,
            by simpa only [hi, mul_comm m] using (div_le_iff₀ hm).mp hh⟩
        exact norm_le_zero_iff.mp (by simpa only [ite_eq_right hn] using hrow v hvd n)
    refine hbound.trans ?_
    rw [hlog]
    have he : (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal ((2 * |Real.log z|) / d)) =
          ENNReal.ofReal (B^2 * ((2 * |Real.log z|) / d)) * phaseTwo univ * solid univ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      ac_rfl
    rw [he]
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    change B^2 * (2 * |Real.log z| / d) ≤ (C^2 * (2/d)) * m^2 * ℓ^(3)
    calc
      _ = (C^2 * (2/d)) * m^2 * ℓ^2 * |Real.log z| := by
        dsimp only [B]
        ring
      _ ≤ (C^2 * (2/d)) * m^2 * ℓ^2 * ℓ :=
        mul_le_mul_of_nonneg_left (by unfold ℓ; linarith) (by unfold d ℓ; positivity)
      _ = _ := by ring
  · have hzero (v : Space3) (hvd : v ∈ threeBodySoftDomain P) (n : Angle) : N v n = 0 :=
      norm_le_zero_iff.mp (by simpa only [hzr, false_and, ite_false] using hrow v hvd n)
    change (∫⁻ v in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure v * ‖N v n‖^2) ∂phaseTwo) ≤ _
    suffices he : (∫⁻ v in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure v * ‖N v n‖^2) ∂phaseTwo) =
        ∫⁻ _ in threeBodySoftDomain P, (0 : ℝ≥0∞) by
      rw [he, lintegral_zero]
      exact zero_le
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with v hv
    simp only [hzero v hv, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
      lintegral_zero]

theorem exists_originalMarkRelativeLogSlot_small_square_row (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioc (0 : ℝ) (c.mass),
      ∀ (a : Fin 3) (i j : Axis),
        FixedTotalMarkedSquareRow (fun z => (originalMarkRelativeLogSlotNormalized A c k z.1 z.2 a i j : ℂ)) D
          (C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ 6)) := by
  obtain ⟨K, hK, hrow⟩ := exists_originalMarkRelativeLogSlot_exact_square_row A c k hA
  obtain ⟨J, hJ, hmass⟩ := exists_markedMassLog_lab_bound c.mass⁻¹ (inv_pos.mpr (planck_pos c)) 3
  let C := ENNReal.ofReal (K * J) * phaseTwo univ * solid univ
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top phaseTwo_mass_ne_top) solid_mass_ne_top
  refine ⟨C, hC, ?_⟩
  intro D hD a i j
  let N (z : Shell 2 × Shell 3) :=
    (originalMarkRelativeLogSlotNormalized A c k z.1 z.2 2 i j : ℂ)
  have hN : Measurable N := Complex.continuous_ofReal.measurable.comp
    (measurable_originalMarkRelativeLogSlotNormalized A c k 2 i j)
  simp_rw [← originalMarkRelativeLogSlotNormalized_output_permute A c k _ _ a i j]
  apply FixedTotalMarkedSquareRow.output_permute hN _ (markedOutputPermutation a)
  apply fixedTotalMarkedSquareRow_of_chart hN
  intro Q hQ hQD u
  let W := D ^ 2 * (1 + |Real.log D|) ^ 6
  have hcost : ENNReal.ofReal (K * invariantMass Q ^ 2 *
      (1 + |Real.log (invariantMass Q / c.mass)|) ^ 3) ≤ ENNReal.ofReal (K * J * W) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc K, mul_assoc K]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hmass D (by simpa only [one_div, inv_inv] using hD) Q hQ hQD) hK
  have h := (hrow Q hQ u i j).trans (mul_le_mul' (mul_le_mul' hcost le_rfl) le_rfl)
  have he : ENNReal.ofReal (K * J * W) * phaseTwo univ * solid univ = C * ENNReal.ofReal W := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK hJ)]
    unfold C
    ac_rfl
  rwa [he] at h


def originalMarkWickLogSlotNormalized (A : CollisionData) (c : Constants)
    (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  originalMarkWickLogSlot A c k a i j (p,q) / (addedMarkEnergyDenominator p q a : ℂ)

theorem measurable_originalMarkWickLogSlotNormalized (A : CollisionData) (c : Constants)
    (k : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 =>
      originalMarkWickLogSlotNormalized A c k z.1 z.2 a i j) := by
  exact (measurable_originalMarkWickLogSlot A c k a i j).div
    (Complex.continuous_ofReal.measurable.comp
      (by unfold addedMarkEnergyDenominator hardEnergyProduct; fun_prop))

theorem originalMarkWickLogSlot_eq_normalized_mul (A : CollisionData) (c : Constants) (k : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hp : total p ∈ futureCone) (hcon : total p = total q) :
    originalMarkWickLogSlot A c k a i j (p,q) =
      originalMarkWickLogSlotNormalized A c k p q a i j * (addedMarkEnergyDenominator p q a : ℂ) := by
  rcases originalMarkWickLogSlot_cases A c a i j with h | ⟨d,e,h⟩
  · simp only [originalMarkWickLogSlotNormalized, h, Pi.zero_apply, zero_div, zero_mul]
  · simp only [originalMarkWickLogSlotNormalized, h, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (originalMarkRelativeLogSlot_eq_normalized_mul A c k p q a d e hp hcon)

theorem exists_originalMarkWickLogSlot_small_square_row (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) c.mass,
      ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
        FixedTotalMarkedSquareRow (fun z => originalMarkWickLogSlotNormalized A c k z.1 z.2 a i j) D
          (C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b))) := by
  obtain ⟨C,hC,hrow⟩ := exists_originalMarkRelativeLogSlot_small_square_row A c k hA
  refine ⟨C,hC,3,?_⟩
  intro D hD a i j
  rcases originalMarkWickLogSlot_cases A c a i j with h | ⟨d,e,h⟩
  · rw [show (fun z : Shell 2 × Shell 3 => originalMarkWickLogSlotNormalized A c k z.1 z.2 a i j)
      = 0 by funext z; simp only [originalMarkWickLogSlotNormalized,h,Pi.zero_apply,zero_div]]
    apply fixedTotalMarkedSquareRow_of_chart measurable_const
    intro Q hQ hQD u
    change (∫⁻ v in threeBodySoftDomain Q, ∫⁻ _ : Angle,
      ENNReal.ofReal (legMeasure v * ‖(0 : ℂ)‖^2) ∂phaseTwo) ≤ _
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      ENNReal.ofReal_zero, lintegral_zero, zero_le]
  · simpa only [originalMarkWickLogSlotNormalized, h, ← Complex.ofReal_div,
      originalMarkRelativeLogSlotNormalized] using hrow D hD a d e

end QG.Scalar.Scattering
