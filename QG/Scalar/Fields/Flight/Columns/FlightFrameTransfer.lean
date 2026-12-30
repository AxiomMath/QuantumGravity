import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct
import QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

open scoped ENNReal
open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

theorem flight_frame_transfer {d f g : Space3 → ℂ}
    (hd : Measurable d) (hi : Integrable d)
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hg : Measurable g) (hg₂ : MemLp g 2 volume)
    {r D E δ : ℝ} (hD : lpNorm (fun q => ‖d q‖) 1 volume ≤ D) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (he : (∫ k, ‖f k - g k‖^2) ≤ δ^2)
    (h : (∫ k, ‖radialAngularProductSpectrum d g k - (r:ℂ)*g k‖^2) ≤ E^2) :
    let u := fun k => radialAngularProductSpectrum d f k - (r:ℂ)*f k
    MemLp u 2 volume ∧ (∫ k, ‖u k‖^2) ≤ ((‖radialAngularFactor‖ * D + |r|) * δ + E)^2 := by

  intro u
  have hConv {v : Space3 → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
      (∀ᵐ k ∂volume, Integrable (fun q => d q * v (k-q))) ∧
      MemLp (radialAngularProductSpectrum d v) 2 volume ∧
      lpNorm (radialAngularProductSpectrum d v) 2 volume ≤
        ‖radialAngularFactor‖ * (lpNorm (fun q => ‖d q‖) 1 volume * lpNorm v 2 volume) := by
    have hK : Measurable (fun p : Space3 × Space3 => d p.2 * v (p.1-p.2)) :=
      (hd.comp measurable_snd).mul (hv.comp (measurable_fst.sub measurable_snd))
    have hDfin : eLpNorm (fun q => ‖d q‖ₑ) 1 volume < ∞ := by
      rw [eLpNorm_enorm _ hd.aestronglyMeasurable]
      exact (memLp_one_iff_integrable.mpr hi).eLpNorm_lt_top
    have hVfin : eLpNorm (fun q => ‖v q‖ₑ) 2 volume < ∞ := by
      rw [eLpNorm_enorm _ hv.aestronglyMeasurable]
      exact hv₂.eLpNorm_lt_top
    obtain ⟨hInt, hMem, hPrice⟩ := cartesianIntegral_bound hd.enorm hv.enorm hDfin hVfin hK
      (fun k q => (enorm_mul (d q) (v (k-q))).le)
    let C (k : Space3) := ∫ q, d q * v (k-q)
    have hC : lpNorm C 2 volume ≤ lpNorm (fun q => ‖d q‖) 1 volume * lpNorm v 2 volume := by
      have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hDfin.ne hVfin.ne) hPrice
      rw [ENNReal.toReal_mul, eLpNorm_enorm _ hd.aestronglyMeasurable,
        eLpNorm_enorm _ hv.aestronglyMeasurable, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm,
        ← lpNorm_norm hd.aestronglyMeasurable] at hReal
      exact hReal
    change _ ∧ MemLp ((radialAngularFactor : ℂ) • C) 2 volume ∧
      lpNorm ((radialAngularFactor : ℂ) • C) 2 volume ≤ _
    refine ⟨hInt, hMem.const_smul _, ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left hC (norm_nonneg _)
  let v := f-g
  have hv₂ : MemLp v 2 volume := hf₂.sub hg₂
  obtain ⟨hvInt, hvProd, hvPrice⟩ := hConv (hf.sub hg) hv₂
  obtain ⟨hgInt, hgProd, _⟩ := hConv hg hg₂
  let V := radialAngularProductSpectrum d v - (r:ℂ) • v
  let G := radialAngularProductSpectrum d g - (r:ℂ) • g
  have hVM : MemLp V 2 volume := hvProd.sub (hv₂.const_smul (r:ℂ))
  have hGM : MemLp G 2 volume := hgProd.sub (hg₂.const_smul (r:ℂ))
  have hvNorm : lpNorm v 2 volume ≤ δ := by
    apply le_of_sq_le_sq _ hδ
    rw [lpNorm_two_sq_complex hv₂.aestronglyMeasurable]
    exact he
  have hgNorm : lpNorm G 2 volume ≤ E := by
    apply le_of_sq_le_sq _ hE
    rw [lpNorm_two_sq_complex hGM.aestronglyMeasurable]
    exact h
  have hD₀ : 0 ≤ D := lpNorm_nonneg.trans hD
  have hvBound : lpNorm V 2 volume ≤ (‖radialAngularFactor‖ * D + |r|) * δ := by
    calc
      _ ≤ lpNorm (radialAngularProductSpectrum d v) 2 volume + lpNorm ((r:ℂ) • v) 2 volume :=
        lpNorm_sub_le hvProd (by norm_num)
      _ ≤ _ := by
        rw [lpNorm_const_smul, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
        refine add_le_add (hvPrice.trans ?_) (mul_le_mul_of_nonneg_left hvNorm (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left (mul_le_mul hD hvNorm lpNorm_nonneg hD₀) (norm_nonneg _)
  have hEq : u =ᵐ[volume] V + G := by
    filter_upwards [hgInt, hvInt] with k hgK hvK
    have hKernel : (fun q => d q * f (k-q)) = fun q => d q * g (k-q) + d q * v (k-q) := by
      funext q
      simp only [v, Pi.sub_apply]
      ring
    have hSplit : radialAngularProductSpectrum d f k =
        radialAngularProductSpectrum d g k + radialAngularProductSpectrum d v k := by
      change (radialAngularFactor : ℂ) * (∫ q, d q * f (k-q)) =
        (radialAngularFactor : ℂ) * (∫ q, d q * g (k-q)) +
        (radialAngularFactor : ℂ) * (∫ q, d q * v (k-q))
      rw [hKernel, integral_add hgK hvK, mul_add]
    change radialAngularProductSpectrum d f k - (r:ℂ) * f k =
      (radialAngularProductSpectrum d v k - (r:ℂ) * v k) +
      (radialAngularProductSpectrum d g k - (r:ℂ) * g k)
    rw [hSplit]
    simp only [v, Pi.sub_apply]
    ring
  have hu : MemLp u 2 volume := (hVM.add hGM).ae_eq hEq.symm
  refine ⟨hu, ?_⟩
  rw [← lpNorm_two_sq_complex hu.aestronglyMeasurable]
  apply pow_le_pow_left₀ lpNorm_nonneg
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
  exact (lpNorm_add_le hVM (by norm_num)).trans (add_le_add hvBound hgNorm)

end QG.Scalar.Fields
