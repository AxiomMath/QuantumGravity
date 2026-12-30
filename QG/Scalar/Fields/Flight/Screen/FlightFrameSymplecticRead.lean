import QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair
import QG.Scalar.Geometry.Dirichlet.FourierTest
import QG.Scalar.Geometry.Flow.TangentLaws

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ComplexConjugate

open private realInverseAngular realInverseAngular_toLp_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

private def framePositionSpectrum (y : Amp) (i : Component) (k : Space3) : ℂ :=
  positionFourierWeight k * (y k i + realMate y k i)

private def frameVelocitySpectrum (y : Amp) (i : Component) (k : Space3) : ℂ :=
  velocityFourierWeight k * (y k i - realMate y k i)

private theorem framePosition_inverse (y : Amp) (i : Component) :
    position y i = inverseReal (framePositionSpectrum y i) := by
  unfold position
  congr 1
  funext k
  simp only [framePositionSpectrum, positionFourierWeight, div_eq_mul_inv]
  ring

private theorem frameVelocity_inverse (y : Amp) (i : Component) :
    velocity y i = inverseReal (frameVelocitySpectrum y i) := by
  unfold velocity
  congr 1
  funext k
  simp only [frameVelocitySpectrum, velocityFourierWeight]
  ring

private theorem frameAmp_memLp {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (fun k => y k i) 2 volume := by
  simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hy 0).1 i

private theorem frameMate_memLp {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (fun k => realMate y k i) 2 volume :=
  ((frameAmp_memLp hy i).comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure Space3))).star

private theorem framePosition_spectral {y : Amp} (hy : SmoothEnergy y)
    (hGap : ∀ k : Space3, ‖k‖ < 1 → y k = 0) (i : Component) :
    Integrable (framePositionSpectrum y i) ∧ MemLp (framePositionSpectrum y i) 2 volume ∧
      ∀ k, conj (framePositionSpectrum y i (-k)) = framePositionSpectrum y i k := by
  have hWeight : MemLp (energyFourierWeight 2 positionFourierWeight) 2 volume :=
    (positionDerivative_spectrum (m := 2) (a := []) (by decide) hy i).1
  have hInt : Integrable (framePositionSpectrum y i) := by
    change Integrable (fun k => positionFourierWeight k * (y k i + realMate y k i))
    simpa only [one_smul] using spectrum_integrable (hy 2) hWeight 1 i
  have hSum : MemLp (fun k => y k i + realMate y k i) 2 volume :=
    (frameAmp_memLp hy i).add (frameMate_memLp hy i)
  have hMeas : Measurable positionFourierWeight := by
    unfold positionFourierWeight
    fun_prop
  refine ⟨hInt, hSum.mono (hMeas.aestronglyMeasurable.mul hSum.aestronglyMeasurable) ?_, ?_⟩
  · refine .of_forall fun k => ?_
    change ‖positionFourierWeight k * (y k i + realMate y k i)‖ ≤ ‖y k i + realMate y k i‖
    by_cases hk : ‖k‖ < 1
    · have hNeg : ‖-k‖ < 1 := by simpa only [norm_neg] using hk
      simp [realMate, hGap k hk, hGap (-k) hNeg]
    · have hB : ‖positionFourierWeight k‖ ≤ 1 := by
        rw [positionFourierWeight, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg k))]
        exact inv_le_one_of_one_le₀
          (one_le_mul_of_one_le_of_one_le (by norm_num [Real.le_sqrt]) (le_of_not_gt hk))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hB
  · intro k
    simp only [framePositionSpectrum, positionFourierWeight, realMate, norm_neg, neg_neg,
      map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_conj]
    ring

private theorem frameVelocity_spectral {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    Integrable (frameVelocitySpectrum y i) ∧ MemLp (frameVelocitySpectrum y i) 2 volume ∧
      ∀ k, conj (frameVelocitySpectrum y i (-k)) = frameVelocitySpectrum y i k := by
  have hWeight : MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume :=
    (velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy i).1
  have hInt : Integrable (frameVelocitySpectrum y i) := by
    change Integrable (fun k => velocityFourierWeight k * (y k i - realMate y k i))
    simpa only [neg_one_smul, sub_eq_add_neg] using
      spectrum_integrable (hy 2) hWeight (-1) i
  have hMem : MemLp (frameVelocitySpectrum y i) 2 volume :=
    ((frameAmp_memLp hy i).sub (frameMate_memLp hy i)).const_mul (-Complex.I / (Real.sqrt 2 : ℂ))
  refine ⟨hInt, hMem, fun k => ?_⟩
  simp only [frameVelocitySpectrum, velocityFourierWeight, realMate, neg_neg, map_mul, map_div₀,
    map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem frameInverse_pair {f g : Space3 → ℂ}
    (hf₁ : Integrable f) (hg₁ : Integrable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hf : ∀ k, conj (f (-k)) = f k) (hg : ∀ k, conj (g (-k)) = g k) :
    Integrable (fun x => inverseReal f x * inverseReal g x) ∧
      (∫ x, inverseReal f x * inverseReal g x) = (∫ k, conj (f k) * g k).re := by
  have hF := (Lp.memLp (realInverseAngular (hf₂.toLp f))).ae_eq (realInverseAngular_toLp_ae hf₁ hf₂)
  have hG := (Lp.memLp (realInverseAngular (hg₂.toLp g))).ae_eq (realInverseAngular_toLp_ae hg₁ hg₂)
  exact ⟨hF.integrable_mul hG, inverseReal_symmetric_pair hf₁ hg₁ hf₂ hg₂ hf hg⟩

private theorem frame_symplectic_symbol (a b p q c r : ℂ)
    (hc : c ≠ 0) (hr : r ≠ 0) (hc₂ : c^2 = 2) :
    (Complex.I / c * (a-b)) * (-Complex.I / c * (p-q)) -
      ((c*r)⁻¹ * (a+b)) * (-(r/c) * (p+q)) = a*p+b*q := by
  have hV : (Complex.I / c) * (-Complex.I / c) = 1/2 := by
    calc
      _ = -(Complex.I^2) / c^2 := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, hc₂]
  have hP : (c*r)⁻¹ * (-(r/c)) = -(1/2) := by
    calc
      _ = -(1/c^2) := by field_simp [hc, hr]
      _ = _ := by rw [hc₂]
  calc
    _ = ((Complex.I / c) * (-Complex.I / c)) * (a-b) * (p-q) -
        ((c*r)⁻¹ * (-(r/c))) * (a+b) * (p+q) := by ring
    _ = _ := by rw [hV, hP]; ring

private theorem frame_symplectic_spectra_at (W w : Amp) (i : Component) {k : Space3}
    (hk : k ≠ 0) :
    conj (frameVelocitySpectrum W i k) * frameVelocitySpectrum w i k -
      conj (framePositionSpectrum W i k) * frameVelocitySpectrum (vectorField w) i k =
        conj (W k i) * w k i + conj (conj (W (-k) i) * w (-k) i) := by
  let c : ℂ := Real.sqrt 2
  let r : ℂ := ‖k‖
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hc₂ : c^2 = 2 := by
    dsimp only [c]
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hAdvance : frameVelocitySpectrum (vectorField w) i k =
      -(r/c) * (w k i + realMate w k i) := by
    calc
      _ = Complex.I^2 * (r/c) * (w k i + realMate w k i) := by
        simp only [frameVelocitySpectrum, velocityFourierWeight, vectorField, realMate, norm_neg,
          map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, r, c]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hAdvance]
  simp only [frameVelocitySpectrum, framePositionSpectrum, velocityFourierWeight, positionFourierWeight,
    Complex.ofReal_mul, map_mul, map_div₀, map_neg, map_sub, map_add, map_inv₀,
    Complex.conj_I, Complex.conj_ofReal, neg_neg, realMate, Complex.conj_conj]
  exact frame_symplectic_symbol (conj (W k i)) (W (-k) i) (w k i) (realMate w k i) c r hc hr hc₂

private theorem frame_symplectic_component {W w : Amp} (hW : SmoothEnergy W) (hw : SmoothEnergy w)
    (hv : SmoothEnergy (vectorField w)) (hGap : ∀ k : Space3, ‖k‖ < 1 → W k = 0) (i : Component) :
    let f := fun x =>
      velocity W i x * position (vectorField w) i x - position W i x * velocity (vectorField w) i x
    Integrable f ∧ (∫ x, f x) = 2 * (∫ k, conj (W k i) * w k i).re := by
  intro f
  dsimp only [f]
  rw [position_vectorField]
  obtain ⟨hWv₁, hWv₂, hWvr⟩ := frameVelocity_spectral hW i
  obtain ⟨hwv₁, hwv₂, hwvr⟩ := frameVelocity_spectral hw i
  obtain ⟨hvv₁, hvv₂, hvvr⟩ := frameVelocity_spectral hv i
  obtain ⟨hWp₁, hWp₂, hWpr⟩ := framePosition_spectral hW hGap i
  have hM := frameInverse_pair hWv₁ hwv₁ hWv₂ hwv₂ hWvr hwvr
  have hN := frameInverse_pair hWp₁ hvv₁ hWp₂ hvv₂ hWpr hvvr
  rw [← frameVelocity_inverse W i, ← frameVelocity_inverse w i] at hM
  rw [← framePosition_inverse W i, ← frameVelocity_inverse (vectorField w) i] at hN
  let A := fun k => conj (W k i) * w k i
  let M := fun k => conj (frameVelocitySpectrum W i k) * frameVelocitySpectrum w i k
  let N := fun k => conj (framePositionSpectrum W i k) * frameVelocitySpectrum (vectorField w) i k
  have hA : Integrable A := (frameAmp_memLp hW i).star.integrable_mul (frameAmp_memLp hw i)
  have hAc : Integrable (fun k => conj (A k)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hA
  have hAr : Integrable (fun k => conj (A (-k))) :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).integrable_comp_of_integrable hAc
  have hMI : Integrable M := hWv₂.star.integrable_mul hwv₂
  have hNI : Integrable N := hWp₂.star.integrable_mul hvv₂
  have hFourier : (∫ k, M k - N k) = ∫ k, A k + conj (A (-k)) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    exact frame_symplectic_spectra_at W w i hk
  refine ⟨hM.1.sub hN.1, ?_⟩
  rw [integral_sub hM.1 hN.1, hM.2, hN.2]
  change (∫ k, M k).re - (∫ k, N k).re = 2 * (∫ k, A k).re
  rw [← Complex.sub_re, ← integral_sub hMI hNI, hFourier, integral_add hA hAr, integral_conj,
    integral_neg_eq_self A volume, Complex.add_re, Complex.conj_re]
  ring

theorem flight_frame_symplectic_read {W w : Amp} (hW : SmoothEnergy W) (hw : SmoothEnergy w)
    (hGap : ∀ k : Space3, ‖k‖ < 1 → W k = 0) :
    let v := vectorField w
    let p := fun x => ∑ i : Component,
      (velocity W i x * position v i x - position W i x * velocity v i x)
    Integrable p ∧ 2 * (pairAmp W w).re = ∫ x, p x := by
  intro v p
  have hv : SmoothEnergy v := tangent_vectorField_smooth hw
  let f (i : Component) := fun x =>
    velocity W i x * position v i x - position W i x * velocity v i x
  have hComp (i : Component) : Integrable (f i) ∧
      (∫ x, f i x) = 2 * (∫ k, conj (W k i) * w k i).re :=
    frame_symplectic_component hW hw hv hGap i
  have hAmp (i : Component) : Integrable (fun k => conj (W k i) * w k i) :=
    (frameAmp_memLp hW i).star.integrable_mul (frameAmp_memLp hw i)
  refine ⟨integrable_finsetSum _ (fun i _ => (hComp i).1), ?_⟩
  calc
    2 * (pairAmp W w).re = ∑ i, 2 * (∫ k, conj (W k i) * w k i).re := by
      rw [pairAmp, integral_finsetSum _ (fun i _ => hAmp i), Complex.re_sum, Finset.mul_sum]
    _ = ∑ i, ∫ x, f i x := Finset.sum_congr rfl fun i _ => (hComp i).2.symm
    _ = ∫ x, p x := (integral_finsetSum _ (fun i _ => (hComp i).1)).symm

end QG.Scalar.Fields
