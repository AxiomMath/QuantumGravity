import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-! Testing the marked packet against a section in the dilated physical coordinates. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private softLeg softLeg_pos softDilation softDilation_apply map_softDilation_symm
  softPacket_pullback from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

private theorem onShell_softDilation {a : ℝ} (ha : 0 < a) (k : Shell 3) :
    onShell (softDilation ha k) = (a ^ 8)⁻¹ * onShell k := by
  have hLeg (j : Fin 3) :
      legMeasure (softDilation ha k j) = (softLeg a j)⁻¹ * legMeasure (k j) := by
    change legMeasure (softLeg a j • k j) = _
    rw [legMeasure, legMeasure, norm_smul, Real.norm_of_nonneg (softLeg_pos ha j).le, ← mul_inv]
    congr 1
    ring
  unfold onShell
  simp only [hLeg, Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_three]
  change a⁻¹ * a⁻¹ * (a ^ 6)⁻¹ = (a ^ 8)⁻¹
  rw [← mul_inv, ← mul_inv]
  congr 1
  ring

/-- Change variables in the full on-shell pairing with the anisotropic packet. -/
theorem softPacket_test {a : ℝ} (ha : 0 < a) (v u : Sector 3) :
    (∫ k, (onShell k : ℂ) * ∑ i, conj (softPacket a v k i) * u k i) =
      ((Real.sqrt 3 * a ^ 8 : ℝ) : ℂ) *
        ∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) * u ![a • k 0, a • k 1, a ^ 6 • k 2] i := by
  classical
  let E := softDilation ha
  let F : Shell 3 → ℂ := fun k => (onShell k : ℂ) * ∑ i, conj (softPacket a v k i) * u k i
  let G : Shell 3 → ℂ := fun k => (onShell k : ℂ) * ∑ i, conj (v k i) * u (E k) i
  have hF (k : Shell 3) : F (E k) = ((Real.sqrt 3 * (a ^ 16)⁻¹ : ℝ) : ℂ) * G k := by
    have hCoeff : (a ^ 8)⁻¹ * (Real.sqrt 3 * a ^ (-8 : ℤ)) =
        Real.sqrt 3 * (a ^ 16)⁻¹ := by
      have hPow : a ^ (-8 : ℤ) = (a ^ (8 : ℕ))⁻¹ := zpow_neg a (8 : ℤ)
      rw [hPow, mul_left_comm, ← mul_inv]
      congr 2
      ring
    have hPacket (i : Spins 3) : softPacket a v (E k) i =
        ((Real.sqrt 3 * a ^ (-8 : ℤ) : ℝ) : ℂ) * v k i := by
      rw [softPacket_pullback ha]
      dsimp only
      rw [E.symm_apply_apply]
    dsimp only [F, G]
    rw [show onShell (E k) = (a ^ 8)⁻¹ * onShell k from onShell_softDilation ha k]
    simp_rw [hPacket, map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
    rw [Complex.ofReal_mul]
    calc
      _ = (((a ^ 8)⁻¹ * (Real.sqrt 3 * a ^ (-8 : ℤ)) : ℝ) : ℂ) *
          ((onShell k : ℂ) * ∑ i, conj (v k i) * u (E k) i) := by
        push_cast
        ring
      _ = _ := by rw [hCoeff]
  have hMeasure : (volume : Measure (Shell 3)).map E.symm =
      ENNReal.ofReal (a ^ 24) • volume := map_softDilation_symm ha
  change (∫ k, F k) = _
  calc
    _ = ∫ k, F (E k) ∂((volume : Measure (Shell 3)).map E.symm) := by
      rw [E.symm.measurableEmbedding.integral_map]
      simp only [E.apply_symm_apply]
    _ = (a ^ 24 : ℝ) • ∫ k, F (E k) := by
      rw [hMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
    _ = ((Real.sqrt 3 * a ^ 8 : ℝ) : ℂ) * ∫ k, G k := by
      simp_rw [hF, integral_const_mul]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      have ha16 : a ^ 16 ≠ 0 := pow_ne_zero _ ha.ne'
      field_simp
    _ = _ := by
      simp only [G, E, softDilation_apply]

/-- With the test pairing divided by the marked normalization and the hard
scale, the section on the dilated shell is multiplied by the seventh power. -/
theorem softPacket_test_divided {a : ℝ} (ha : 0 < a) (v u : Sector 3) :
    (∫ k, (onShell k : ℂ) * ∑ i, conj (softPacket a v k i) * u k i) /
        ((Real.sqrt 3 * a : ℝ) : ℂ) =
      ∫ k, (onShell k : ℂ) * ∑ i, conj (v k i) *
        ((a : ℂ) ^ 7 * u ![a • k 0, a • k 1, a ^ 6 • k 2] i) := by
  rw [softPacket_test ha]
  simp_rw [mul_left_comm (conj (v _ _)), ← Finset.mul_sum,
    mul_left_comm (onShell _ : ℂ), integral_const_mul]
  push_cast
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

end QG.Scalar.Scattering
