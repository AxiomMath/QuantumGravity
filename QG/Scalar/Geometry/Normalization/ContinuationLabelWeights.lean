import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
import QG.Scalar.Geometry.Normalization.RecenterDyadicBound

/-! Native continuum decay gives the macro field's weighted Fock amplitude. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Canonical.BH Boson
open private scalar_energy_bounded_of_decay from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

set_option maxHeartbeats 1000000 in
private theorem labelWeight_toAmp_of_bounded_energy (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ k ∂volume, ∀ i : Component, ‖y k i‖ ≤ B) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) (toAmp c y)) := by
  let L (k : Space3) := labelWeight m k * whiteLegMajorant 1 k
  let a := (Real.sqrt c.hbar)⁻¹
  let T := (2 : ℝ) ^ (m + 1) * a
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := by positivity
  have hL (k : Space3) : 0 ≤ L k :=
    mul_nonneg (by unfold labelWeight; positivity) (whiteLegMajorant_nonneg _ _)
  refine ⟨fun i => ?_, ?_⟩
  · refine (((whiteLegMajorant_weight_memLp 1 m).const_mul (a * B)).add
      (((hy m).1 i).norm.const_mul T)).mono' ?_ ?_
    · exact (LabelBounds.measurable_labelWeight m).complex_ofReal.aestronglyMeasurable.mul
        (hf.1 i).aestronglyMeasurable
    filter_upwards [hb, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk₀
    have hr := norm_pos_iff.mpr hk₀
    have hw : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
    have hs : 0 ≤ bracket k ^ m := by unfold bracket; positivity
    have hNorm : ‖weightAmp (labelWeight m) (toAmp c y) k i‖ =
        labelWeight m k * (a * ‖k‖ ^ (-(1 / 2) : ℝ)) * ‖y k i‖ := by
      simp only [weightAmp, toAmp, weightedAmp, Pi.smul_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hw, Real.norm_of_nonneg
          (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [Real.sqrt_mul c.quantum.le, mul_inv_rev, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
      dsimp only [a]
      ring
    change ‖weightAmp (labelWeight m) (toAmp c y) k i‖ ≤ (a * B) * L k +
      T * ‖xWeight m y k i‖
    rw [hNorm]
    by_cases hsmall : ‖k‖ ≤ 1
    · have hPow : ‖k‖ ^ (-(1 / 2) : ℝ) ≤ ‖k‖ ^ (-(11 / 16) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hr hsmall (by norm_num)
      have hLeg : whiteLegMajorant 1 k = ‖k‖ ^ (-(11 / 16) : ℝ) := by
        unfold whiteLegMajorant
        simp only [pow_one, div_self (by norm_num : (2 : ℝ) ≠ 0), ite_eq_left hsmall]
      calc
        _ ≤ labelWeight m k * (a * whiteLegMajorant 1 k) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hPow.trans_eq hLeg.symm) ha) hw) (hk i) (norm_nonneg _)
            (mul_nonneg hw (mul_nonneg ha (whiteLegMajorant_nonneg _ _)))
        _ = (a * B) * L k := by dsimp only [L]; ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hT (norm_nonneg _))
    · have hlarge : 1 ≤ ‖k‖ := le_of_not_ge hsmall
      have hHalf : ‖k‖ ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlarge (by norm_num)
      have hThree : ‖k‖ ^ (-3 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlarge (by norm_num)
      have hBracket : 1 + ‖k‖ ≤ 2 * bracket k := by
        have hbr := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
        have hrbr : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
        unfold bracket at *
        linarith
      have hW : labelWeight m k ≤ 2 ^ (m + 1) * bracket k ^ m := by
        unfold labelWeight
        refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hBracket m)
          (show 1 + ‖k‖ ^ (-3 / 4 : ℝ) ≤ 2 by linarith) (by positivity)
          (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _)).trans_eq ?_
        rw [mul_pow, pow_succ]
        ring
      calc
        _ ≤ (2 ^ (m + 1) * bracket k ^ m) * (a * 1) * ‖y k i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hW (mul_le_mul_of_nonneg_left hHalf ha)
            (mul_nonneg ha (Real.rpow_nonneg hr.le _)) (by positivity)) (norm_nonneg _)
        _ = T * ‖xWeight m y k i‖ := by
          simp only [T, xWeight, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs]
          ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg ha hB) (hL k))
  · filter_upwards [hf.2] with k hk
    exact screen_smul (labelWeight m k : ℂ) hk

/-- At each date of the canonical continuation, the actual macroscopic
amplitude has every label weight. The low-frequency bound uses physical
decay at orders zero and one and the high-frequency bound uses smooth energy. -/
theorem continuation_macro_labelWeight {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) (toAmp units (A.y t))) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨C, hC, he⟩ := scalar_energy_bounded_of_decay (A.lift t).2.1
    (h₀ t (by simp)).1 (h₁ t (by simp)).1
  apply labelWeight_toAmp_of_bounded_energy units (A.lift t).2.1 (A.lift t).2.2.1 hC _ m
  filter_upwards [he, (A.lift t).1] with k hk hScalar i
  cases i with
  | inl p =>
      simpa only [← show tt p.1 p.2 = Sum.inl p from by cases p; rfl,
        hScalar p.1 p.2, norm_zero] using hC
  | inr u =>
      cases u
      exact hk

end QG.Scalar.Geometry
