import QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets

/-! Exact squared physical energies of the free Cartesian rows.
There is no undifferentiated position norm in this comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open private toLp_norm_sq spatialWeight_measurable spectralMultiplier spectralMultiplier_ae
  weightedSpectrum_measurable weightedSpectrum_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
set_option maxHeartbeats 1000000
open private radial_position_weight_bound radial_velocity_weight_bound from QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets
open private radial_word_app radial_spatialWeight_product
  radialMomentumSpectrum radialPositionGradientSpectrum from QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol

private theorem radial_spatialWeight_product_field (a : List Axis) (f g : Space3 → ℂ) :
    spatialWeight a (fun k => f k * g k) = fun k => spatialWeight a f k * g k := by
  funext k
  simp only [radial_spatialWeight_product, mul_assoc]

private theorem radial_spatialWeight_preserves_hermitian {f : Space3 → ℂ}
    (hf : ∀ k, conj (f (-k)) = f k) (a : List Axis) (k : Space3) :
    conj (spatialWeight a f (-k)) = spatialWeight a f k := by
  induction a with
  | nil => exact hf k
  | cons i a ih =>
    change conj (derivWeight i (spatialWeight a f) (-k)) = _
    change _ = derivWeight i (spatialWeight a f) k
    simp only [derivWeight, map_mul, PiLp.neg_apply, Complex.ofReal_neg, map_neg,
      Complex.conj_ofReal, Complex.conj_I, ih, neg_mul, mul_neg, neg_neg]

private theorem radial_momentum_hermitian (y : Amp) (c : Component) (k : Space3) :
    conj (radialMomentumSpectrum y c (-k)) = radialMomentumSpectrum y c k := by
  simp only [radialMomentumSpectrum, velocityFourierWeight, realMate, neg_neg,
    map_mul, map_div₀, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem radial_gradient_hermitian (y : Amp) (c : Component) (i : Axis) (k : Space3) :
    conj (radialPositionGradientSpectrum y c i (-k)) = radialPositionGradientSpectrum y c i k := by
  simp only [radialPositionGradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
    positionFourierWeight, realMate, neg_neg, map_mul, map_add, map_inv₀,
    PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, norm_neg, map_neg]
  ring

private theorem radial_spectrum_memLp {w : Space3 → ℂ} {m : ℕ} {y : Amp} (hy : X m y)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight m w k‖ ≤ 1) (sign : ℝ) (c : Component) :
    MemLp (fun k => w k * (y k c + sign • realMate y k c)) 2 volume := by
  let F := spectralMultiplier (weightedSpectrum_measurable m hw) hb
    (fourierSlot sign c (coordinates m y))
  have he : ⇑F =ᵐ[volume] fun k => w k * (y k c + sign • realMate y k c) :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy sign c)
  exact (memLp_congr_ae he).mp (Lp.memLp F)

private theorem radial_momentum_word_spectrum {y : Amp} (hy : SmoothEnergy y) (c : Component)
    (a : List Axis) :
    let f := spatialWeight a (radialMomentumSpectrum y c)
    Integrable f ∧ MemLp f 2 volume ∧ spatialDerivative (velocity y c) a = inverseReal f := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := a.length + 2) le_rfl hy c
  have hF : spatialWeight a (radialMomentumSpectrum y c) = fun k =>
      spatialWeight a velocityFourierWeight k * (y k c + (-1 : ℝ) • realMate y k c) := by
    rw [show radialMomentumSpectrum y c =
      fun k => velocityFourierWeight k * (y k c - realMate y k c) from rfl,
      radial_spatialWeight_product_field]
    simp only [sub_eq_add_neg, neg_one_smul]
  dsimp only
  rw [hF]
  exact ⟨spectrum_integrable (hy _) hw (-1) c,
    radial_spectrum_memLp (hy (a.length + 2)) (spatialWeight_measurable a measurable_const)
      (radial_velocity_weight_bound (m := a.length + 2) (a := a) (by omega)) (-1) c, he⟩

private theorem radial_gradient_word_spectrum {y : Amp} (hy : SmoothEnergy y) (c : Component)
    (a : List Axis) (i : Axis) :
    let f := spatialWeight a (radialPositionGradientSpectrum y c i)
    Integrable f ∧ MemLp f 2 volume ∧
      spatialDerivative (partialD (position y c) i) a = inverseReal f := by
  let b := a ++ [i]
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := b.length+2) le_rfl hy c
  have hb : spatialDerivative (partialD (position y c) i) a = spatialDerivative (position y c) b := by
    simp only [b, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
  have hF : spatialWeight a (radialPositionGradientSpectrum y c i) = fun k =>
      spatialWeight b positionFourierWeight k * (y k c + (1 : ℝ) • realMate y k c) := by
    rw [show radialPositionGradientSpectrum y c i =
      fun k => spatialWeight [i] positionFourierWeight k * (y k c + realMate y k c) from rfl,
      radial_spatialWeight_product_field, radial_word_app]
    simp only [one_smul]
  rw [hF, hb]
  refine ⟨spectrum_integrable (hy _) hw 1 c, ?_, he⟩
  have hmeas : Measurable positionFourierWeight := by unfold positionFourierWeight; fun_prop
  exact radial_spectrum_memLp (hy (b.length + 2)) (spatialWeight_measurable b hmeas)
    (radial_position_weight_bound (m := b.length+2) (a := b) (by simp [b]) (by omega)) 1 c

private theorem radial_physical_spectrum_lpNorm_sq {f : Space3 → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) (hS : ∀ k, conj (f (-k)) = f k) :
    lpNorm (inverseReal f) 2 volume ^ 2 = ∫ k, ‖f k‖ ^ 2 := by
  rw [(radial_inverseReal_lpNorm_eq hf h₂ hS).2]
  change (eLpNorm f 2 volume).toReal ^ 2 = _
  rw [← Lp.norm_toLp f h₂, toLp_norm_sq h₂]

/-- In the exact physical norms, the length-`n` Cartesian energy of one
component equals its weighted Fourier energy, including the real mate. -/
theorem radial_free_physical_energy_degree {y : Amp} (hy : SmoothEnergy y) (c : Component) (n : ℕ) :
    (∑ a : Fin n → Axis, lpNorm (spatialDerivative (velocity y c) (List.ofFn a)) 2 volume ^ 2) +
      (∑ i : Axis, ∑ a : Fin n → Axis,
        lpNorm (spatialDerivative (partialD (position y c) i) (List.ofFn a)) 2 volume ^ 2) =
      ∫ k : Space3, ‖k‖ ^ (2 * n) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  have hM (a : Fin n → Axis) := radial_momentum_word_spectrum hy c (List.ofFn a)
  have hQ (i : Axis) (a : Fin n → Axis) := radial_gradient_word_spectrum hy c (List.ofFn a) i
  have hp (a : Fin n → Axis) :
      lpNorm (spatialDerivative (velocity y c) (List.ofFn a)) 2 volume ^ 2 =
        ∫ k, ‖spatialWeight (List.ofFn a) (radialMomentumSpectrum y c) k‖ ^ 2 := by
    rw [(hM a).2.2]
    exact radial_physical_spectrum_lpNorm_sq (hM a).1 (hM a).2.1
      (radial_spatialWeight_preserves_hermitian (radial_momentum_hermitian y c) _)
  have hq (i : Axis) (a : Fin n → Axis) :
      lpNorm (spatialDerivative (partialD (position y c) i) (List.ofFn a)) 2 volume ^ 2 =
        ∫ k, ‖spatialWeight (List.ofFn a) (radialPositionGradientSpectrum y c i) k‖ ^ 2 := by
    rw [(hQ i a).2.2]
    exact radial_physical_spectrum_lpNorm_sq (hQ i a).1 (hQ i a).2.1
      (radial_spatialWeight_preserves_hermitian (radial_gradient_hermitian y c i) _)
  simp_rw [hp, hq]
  rw [← integral_finsetSum _ (fun a _ => (hM a).2.1.integrable_norm_pow (by decide))]
  simp_rw [← integral_finsetSum _ (fun a _ => (hQ _ a).2.1.integrable_norm_pow (by decide))]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
    (hQ i a).2.1.integrable_norm_pow (by decide)))]
  rw [← integral_add (integrable_finsetSum _ (fun a _ => (hM a).2.1.integrable_norm_pow (by decide)))
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
      (hQ i a).2.1.integrable_norm_pow (by decide))))]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  exact radial_free_spectral_energy_degree y c n k hk

end QG.Scalar.Geometry
