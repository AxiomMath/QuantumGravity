import QG.Scalar.Scattering.Shifts.HardShiftReverseDensity
import QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound

/-! Uniform bounds on the exact reverse coefficient on outgoing slabs. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow
open private reverse_cap_integral_pos from QG.Scalar.Scattering.Shifts.HardShiftReverseDensity

set_option maxHeartbeats 900000 in
theorem hardShiftReverseSlab_coeff_bounded (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε) (hD : ε ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v i a s (o : HardShiftOutgoingFibre) z,
      ε ≤ o.1 → |hardShiftReverseCoeff c B D v i a s o z| ≤ C := by
  let ρ := ε*(ε/c.mass)^6
  let L := 1 + |Real.log (ε/c.mass)| + |Real.log (D/c.mass)|
  let M := 4*D + 2*D^2/ρ
  let T := 1 + 2*(M/ρ)
  let nref : Angle := ⟨axis 0,mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
  let J := hardShiftJitterBound / (ρ/L)
  let A := expNegInvGlue 1 / ∫ n, capBump (ρ/D) nref.val n ∂phaseTwo
  let C := (|c.vertex|/(2*ρ)) * (2*D) * (T^6)^2 * (J*A)
  have hρ : 0 < ρ := mul_pos hε (pow_pos (div_pos hε (hardShift_mass_pos c)) _)
  have hD₀ : 0 < D := hε.trans_le hD
  have hL : 0 < L := by unfold L; positivity
  have hJ : 0 ≤ J := div_nonneg hardShiftJitterBound_nonneg (div_nonneg hρ.le hL.le)
  have hA : 0 ≤ A := div_nonneg (expNegInvGlue.nonneg _) (reverse_cap_integral_pos _ _).le
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro v i a s o z he
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  let u := hardShiftToJitter c k i z
  by_cases h : out ∈ hardShiftOutputDomain ∧ massShell k ∧
    hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧ activeSample k u ∧
    future (Canonical.HardShift.shifted c k i u.1)
  · rw [hardShiftReverseCoeff,ite_eq_left h]
    obtain ⟨ho,hk,hm,hcut,hu,hf⟩ := h
    have htotal : total k = (o.1,v) := hardShiftTriple_total ho.1 ho.2 o.2.2
    have hE : energy k = o.1 := congrArg Prod.fst htotal
    have hεk : ε ≤ energy k := hE.symm ▸ he
    have hr : ρ ≤ radius k := hardShiftReverseSlab_lower_le_radius c hB hε hk hm hεk
    have hrad := hρ.trans_le hr
    have hgeometry := hardShiftMask_geometry c hB hsmall k hk hm
    have hsoft := (hardShiftSoft_le k i hk hgeometry.1.2.2.1 (a 2)).trans
      (mul_le_mul_of_nonneg_left hcut (by norm_num))
    have hmask := hardShiftMask_bounds c B (arguments k)
    have hf₁ : |(-c.vertex * hardShiftMask c B (arguments k) / (2*radius k))| ≤
        |c.vertex|/(2*ρ) := by
      rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hmask.1,abs_of_pos (by positivity : 0 < 2*radius k)]
      refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hmask.2)
        (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hr (by norm_num))
    have hf₂ : |∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)| ≤ (T^6)^2 := by
      rw [Fin.prod_univ_two,abs_mul,pow_two]
      exact mul_le_mul (hardShiftReverseSlab_spinEntry_bound c hB hsmall hε hk hm hεk hcut i u hu _ _ _)
        (hardShiftReverseSlab_spinEntry_bound c hB hsmall hε hk hm hεk hcut i u hu _ _ _)
        (abs_nonneg _) (by positivity)
    have he₀ := hε.trans_le hεk
    have hτ : ρ/D ≤ Canonical.HardShift.ratio k := by
      unfold Canonical.HardShift.ratio
      exact (div_le_div_of_nonneg_left hρ.le he₀ hcut).trans (div_le_div_of_nonneg_right hr he₀.le)
    let n : Angle := ⟨direction k,mem_sphere_zero_iff_norm.mpr hgeometry.1.2.2.1⟩
    have hang : angular (Canonical.HardShift.ratio k) (direction k) z.2 ≤ A :=
      hardShiftReverse_angular_le nref (div_pos hρ hD₀) hτ n z.2
    have hslope : ρ / L ≤ hardShiftJitterSlope c k :=
      hardShiftReverseSlab_slope_lower c hB hε hk hm hεk hcut
    have hspos := (div_pos hρ hL).trans_le hslope
    have hj : jitter ((z.1-hardShiftBaseEnergy k i) / hardShiftJitterSlope c k) /
        hardShiftJitterSlope c k ≤ J :=
      (div_le_div_of_nonneg_right (hardShift_jitter_le _) hspos.le).trans
        (div_le_div_of_nonneg_left hardShiftJitterBound_nonneg (div_pos hρ hL) hslope)
    have hden : |(hardShiftIncomingDensity c k i z).toReal| ≤ J*A := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg,hardShiftIncomingDensity,hardShiftEnergyDensity,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal
          (div_nonneg (hardShift_jitter_nonneg _) hspos.le),
        ENNReal.toReal_ofReal (hardShift_angular_nonneg _ _ _)]
      exact mul_le_mul hj hang (hardShift_angular_nonneg _ _ _) hJ
    simp only [abs_mul]
    change |(-c.vertex * hardShiftMask c B (arguments k) / (2*radius k))| * |soft k i (a 2)| *
      |∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)| *
      |(hardShiftIncomingDensity c k i z).toReal| ≤ C
    unfold C
    gcongr
  · rw [hardShiftReverseCoeff,ite_eq_right h,abs_zero]
    exact hC

end QG.Scalar.Scattering
