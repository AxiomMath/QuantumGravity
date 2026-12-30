import QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrumPrice
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

/-! A real angular spectrum with eight uniformly controlled moments. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry
open private momentumDecay momentumDecay_memLp localInvNorm localInvNorm_memLp
  from QG.Scalar.Geometry.Dirichlet.Fourier
open private radial_angularInverse_of_reality from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private def frameSpectrumWeight (k : Space3) : ℝ := (‖k‖ * (1 + ‖k‖ ^ 2))⁻¹

private theorem frameSpectrumWeight_memLp : MemLp frameSpectrumWeight 2 volume := by
  refine (momentumDecay_memLp.add localInvNorm_memLp).mono'
    (by unfold frameSpectrumWeight; fun_prop) (.of_forall fun k => ?_)
  have hdecay : 0 ≤ momentumDecay k := by unfold momentumDecay; positivity
  have hdecay₁ : momentumDecay k ≤ 1 := by
    unfold momentumDecay
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  have hinv : 0 ≤ ‖k‖⁻¹ := inv_nonneg.mpr (norm_nonneg k)
  rw [Real.norm_of_nonneg (by unfold frameSpectrumWeight; positivity), frameSpectrumWeight,
    mul_inv_rev, Pi.add_apply, mul_comm ((1 + ‖k‖ ^ 2)⁻¹)]
  change ‖k‖⁻¹ * momentumDecay k ≤ momentumDecay k + localInvNorm k
  by_cases hk : ‖k‖ < 1
  · rw [localInvNorm, ite_eq_left hk]
    exact (mul_le_of_le_one_right hinv hdecay₁).trans (le_add_of_nonneg_left hdecay)
  · rw [localInvNorm, ite_eq_right hk, add_zero]
    exact mul_le_of_le_one_left hdecay (inv_le_one_of_one_le₀ (le_of_not_gt hk))

private theorem frameSpectrum_reality {f : Function3} {d : Space3 → ℂ}
    (H : ∀ i : Axis, SpatialLpJets 2 10 (partialD f i))
    (hGrad : ∀ i : Axis, derivWeight i d =ᵐ[volume] slotFourier (partialD f i) (H i).value) :
    (fun k => conj (d (-k))) =ᵐ[volume] d := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hReflect (i : Axis) : (fun k => derivWeight i d (-k)) =ᵐ[volume]
      fun k => slotFourier (partialD f i) (H i).value (-k) := hneg.ae (hGrad i)
  have hGradReal (i : Axis) : (fun k => conj (derivWeight i d (-k))) =ᵐ[volume] derivWeight i d :=
    ((hReflect i).fun_comp conj).trans
      ((angularFourierL2_reality ((H i).lower (by decide : 1 ≤ 10))).trans (hGrad i).symm)
  filter_upwards [ae_all_iff.2 hGradReal, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hGrad' hk
  have hcoord : ∃ i : Axis, k i ≠ 0 := by
    by_contra! hzero
    apply hk
    ext i
    simpa only [PiLp.zero_apply] using hzero i
  obtain ⟨i, hi⟩ := hcoord
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) Complex.I_ne_zero)
  simpa only [derivWeight, map_mul, PiLp.neg_apply, Complex.ofReal_neg, map_neg,
    Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg] using hGrad' i

/-- A real decaying coefficient with ten controlled gradient jets has a
complex angular inverse equal to the original coefficient pointwise. -/
theorem flight_frame_spectrum {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) :
    ∃ D ≥ (0:ℝ), ∀ {f : Function3}, ContDiff ℝ 2 f →
      Tendsto f (Bornology.cobounded Space3) (𝓝 0) →
      (∀ i : Axis, SpatialLpJets 2 10 (partialD f i)) →
      (∀ (i : Axis) (a : List Axis), a.length ≤ 10 →
        lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ B) →
      ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
        (∀ x, radialAngularInverse d x = (f x : ℂ)) ∧
        ∀ j : ℕ, j ≤ 8 →
          let h := fun k : Space3 => (1+b*‖k‖)^j * ‖d k‖
          Integrable h ∧ lpNorm h 1 volume ≤ D := by
  let A : ℝ := (max 1 b)^8
  let K : ℝ := (Fintype.card Axis : ℝ) *
    (2^10 * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^10))) * B
  have hA : 0 ≤ A := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨A * (lpNorm frameSpectrumWeight 2 volume * K),
    mul_nonneg hA (mul_nonneg lpNorm_nonneg hK), ?_⟩
  intro f hf hEnd H hBound
  obtain ⟨d, hd, hdInt, _, hPhys, hGrad⟩ :=
    radial_homogeneous_spectrum hf hEnd (fun i => (H i).lower (by decide : 2 ≤ 10))
  have hGrad' (i : Axis) : derivWeight i d =ᵐ[volume] slotFourier (partialD f i) (H i).value :=
    hGrad i
  have hReal := frameSpectrum_reality H hGrad'
  refine ⟨d, hd, hdInt, fun x => (radial_angularInverse_of_reality hReal x).trans
    (congrArg Complex.ofReal (congrFun hPhys x).symm), ?_⟩
  let p (k : Space3) := (1 + ‖k‖^2) * ((1 + ‖k‖)^8 * (‖k‖ * ‖d k‖))
  let q (k : Space3) := (1 + ‖k‖)^8 * ‖d k‖
  have hp : MemLp p 2 volume ∧ lpNorm p 2 volume ≤ K :=
    radial_homogeneous_spectrum_price (m := 8) hd H hBound hGrad'
  have hEq : q =ᵐ[volume] frameSpectrumWeight • p := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let r := ‖k‖ * (1 + ‖k‖ ^ 2)
    have hr : r ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hk) (by positivity)
    calc
      q k = r⁻¹ * (r * q k) := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      _ = (frameSpectrumWeight • p) k := by
        change r⁻¹ * (r * q k) = r⁻¹ * p k
        dsimp only [r, p, q]
        ring
  have hq : MemLp q 1 volume := (frameSpectrumWeight_memLp.smul hp.1).ae_eq hEq.symm
  have hHolder : lpNorm q 1 volume ≤
      lpNorm frameSpectrumWeight 2 volume * lpNorm p 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul,
      eLpNorm_congr_ae hEq]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top frameSpectrumWeight_memLp.eLpNorm_ne_top
      hp.1.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm frameSpectrumWeight_memLp.aestronglyMeasurable
        hp.1.aestronglyMeasurable)
  intro j hj
  let h (k : Space3) := (1 + b * ‖k‖)^j * ‖d k‖
  have hMajor : MemLp (A • q) 1 volume := hq.const_smul A
  have hdom (k : Space3) : ‖h k‖ ≤ (A • q) k := by
    rw [Real.norm_of_nonneg (by dsimp only [h]; positivity)]
    have hBase : 1 + b * ‖k‖ ≤ (max 1 b) * (1 + ‖k‖) := by
      rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hPower : (1 + b * ‖k‖)^j ≤ A * (1 + ‖k‖)^8 := by
      calc
        _ ≤ (1 + b * ‖k‖)^8 :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))) hj
        _ ≤ ((max 1 b) * (1 + ‖k‖))^8 := pow_le_pow_left₀ (by positivity) hBase 8
        _ = _ := mul_pow _ _ _
    change (1 + b * ‖k‖)^j * ‖d k‖ ≤ A * ((1 + ‖k‖)^8 * ‖d k‖)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPower (norm_nonneg _)
  have hh : AEStronglyMeasurable h volume := by unfold h; fun_prop
  refine ⟨memLp_one_iff_integrable.mp (hMajor.mono' hh (.of_forall hdom)), ?_⟩
  refine (lpNorm_mono_real hMajor hdom).trans ?_
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left
    (hHolder.trans (mul_le_mul_of_nonneg_left hp.2 lpNorm_nonneg)) hA

end QG.Scalar.Fields
