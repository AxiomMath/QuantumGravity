import QG.Scalar.Dynamics.Radiation.SoftModes.PulseEnergyModes
import QG.Boson.Symbol

/-! Signed normalized expansion of the shear kernel, with the same
energy units and matter ordering as the full classical cubic. -/

noncomputable section
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private tensorAverage weight_product radiusProduct polarizedJet from QG.Boson.Symbol

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem pulse_shear_raw (c : Constants) (v : Amp) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    let r := (momentumRadius k : ℂ)
    let P := (radiusProduct k : ℂ)
    let D := symmetrizedTrilinear cubicJetDifferential
    cubicKernel c v k = pulseAngular c *
      (Complex.I * (r^2 * ((-Complex.I)^3 / P) *
        D (fun j => normalizedLeg (momentumRadius k) (k j) (v (k j))) / 36) +
        (∑ i, ∑ j, v (k 0) (tt i j) * ((k 1 i * k 2 j : ℝ) : ℂ)) *
          v (k 1) sc * v (k 2) sc / (2 * P)) / r := by
  intro r P D
  have hQ (s : Finset (Fin 3)) :
      (∑ j ∈ s, (-Complex.I / ‖k j‖) • waveTensor v (k j)) =
      weightedWaves s (fun j => legWeight (k j)) v k := rfl
  have hA (s : Finset (Fin 3)) :
      (∑ j ∈ s, waveTensor v (k j)) = weightedWaves s (fun _ => 1) v k := by
    simp [weightedWaves]
  simp only [cubicKernel,hQ,hA,tensorAverage k v hk,weight_product,pulseAngular,Complex.ofReal_mul]
  rfl

private theorem pulse_shear_tensor (c : Constants) (f : Amp) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    let D := symmetrizedTrilinear cubicJetDifferential
    D (fun j => normalizedLeg (momentumRadius k) (k j) (white c.hbar (shiftAmp f) (k j))) =
      (Complex.I ^ 3 * (radiusProduct k : ℂ) * (∏ i, (pulseLegScale c (k i) : ℂ))) *
        ∑ b, (∏ j, (pulseLegSign (b j) : ℂ)) * pulseModeWhite f k b := by
  intro D
  let v (j : Fin 3) (b : Bool) := (pulseLegSign b : ℂ) •
    normalizedLeg (momentumRadius k) (k j) (pulseLegMode f (k j) b)
  simp_rw [fun j => pulseNormalizedWhiteShift_signed c f (hk j) (momentumRadius k)]
  rw [D.map_smul_univ,smul_eq_mul,D.map_sum v,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,radiusProduct,Complex.ofReal_prod]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun b _ => ?_)
  dsimp only [v]
  rw [D.map_smul_univ]
  rfl

private theorem pulse_shear_mixed (c : Constants) (f : Amp) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    let v := white c.hbar (shiftAmp f)
    (∑ i, ∑ j, v (k 0) (tt i j) * ((k 1 i * k 2 j : ℝ) : ℂ)) * v (k 1) sc * v (k 2) sc =
      (Complex.I * (radiusProduct k : ℂ) * (∏ i, (pulseLegScale c (k i) : ℂ))) *
        ∑ b, (pulseLegSign (b 0) : ℂ) * pulseModeMixed f k b := by
  intro v
  let w : Fin 3 → ℂ := ![Complex.I * ‖k 0‖ * (pulseLegScale c (k 0):ℂ),
    (‖k 1‖:ℂ) * (pulseLegScale c (k 1):ℂ), (‖k 2‖:ℂ) * (pulseLegScale c (k 2):ℂ)]
  have hW : (∏ i, w i) = Complex.I * (radiusProduct k : ℂ) * ∏ i, (pulseLegScale c (k i) : ℂ) := by
    simp [w,Fin.prod_univ_three,radiusProduct]
    ring
  simp only [v,pulseWhiteShift_tt_signed c f (hk 0),pulseWhiteShift_sc_signed c f (hk 1),
    pulseWhiteShift_sc_signed c f (hk 2),← hW]
  exact pulse_mixed_modes f k w (fun b => (pulseLegSign b:ℂ))

theorem pulseShearVertex_modes (c : Constants) (f : Amp) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    cubicKernel c (white c.hbar (shiftAmp f)) k = ∑ b, pulseShearMode c f k b := by
  have hP : (radiusProduct k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hk j))
  have hR : (momentumRadius k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne'
  rw [pulse_shear_raw c _ _ hk,pulse_shear_tensor c f k hk,pulse_shear_mixed c f k hk]
  simp only [pulseShearMode,pulseModeFactor,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum,mul_assoc]
  have hI : Complex.I^3 = -Complex.I := by
    rw [pow_succ,Complex.I_sq,neg_one_mul]
  have hNegI : (-Complex.I)^3 = Complex.I := by
    rw [show (-Complex.I)^3 = -(Complex.I^3) by ring, hI, neg_neg]
  rw [hNegI, hI]
  field_simp [hP,hR]
  ring_nf
  simp only [Complex.I_sq]
  ring

end QG.Scalar.Dynamics.Radiation
