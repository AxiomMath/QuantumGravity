import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTaper
import QG.Scalar.Geometry.Radial.Evolution.RadialBandCommutator
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct

/-! The input-derivative commutator in the literal real spatial energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Convolution ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel

open private realInverseAngular realInverseAngular_norm realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radialAngularProductSpectrum_memLp from QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct
open private radial_angularInverse_of_reality from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem angularProduct_hermitian {f g : Space3 → ℂ}
    (hf : ∀ k, conj (f (-k)) = f k) (hg : ∀ k, conj (g (-k)) = g k)
    (k : Space3) : conj (radialAngularProductSpectrum f g (-k)) =
      radialAngularProductSpectrum f g k := by
  change conj ((radialAngularFactor : ℂ) * ∫ q, f q * g (-k-q)) =
    (radialAngularFactor : ℂ) * ∫ q, f q * g (k-q)
  rw [map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  rw [← integral_neg_eq_self (fun q => conj (f q * g (-k-q))) volume]
  apply integral_congr_ae
  exact .of_forall fun q => by
    change conj (f (-q) * g (-k - -q)) = f q * g (k-q)
    rw [map_mul,hf,show -k- -q = -(k-q) by abel,hg]

private theorem inverseReal_product_hermitian {d f : Space3 → ℂ}
    (hd : Integrable d) (hf : Integrable f) (hs : ∀ k, conj (f (-k)) = f k) (x : Space3) :
    inverseReal (radialAngularProductSpectrum d f) x = inverseReal d x * inverseReal f x := by
  rw [← radialAngularInverse_re,radialAngularInverse_product hd hf,
    radial_angularInverse_of_reality (.of_forall hs),Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,radialAngularInverse_re]

/-- A derivative on the input of the spatial commutator costs one Fourier
moment of the decaying coefficient, uniformly in the taper edges.
The constant part of a physical coefficient commutes. -/
theorem radialPhysicalTaper_derivative_commutator {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (hEven : ∀ k, χ (-k) = χ k)
    {C : ℝ} (hC : 0 ≤ C)
    (hSymbol : ∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖)
    {d u : Space3 → ℂ} (hd : Measurable d) (hu : Measurable u)
    (hd₁ : Integrable d) (hdS : ∀ k, conj (d (-k)) = d k)
    (hdP : MemLp (fun q => ‖q‖ * ‖d q‖) 1 volume) (hu₂ : MemLp u 2 volume)
    (huS : ∀ k, conj (u (-k)) = u k) (i : Axis)
    (hdu₁ : Integrable (derivWeight i u)) (hdu₂ : MemLp (derivWeight i u) 2 volume) :
    ∃ p q : PhysicalL2,
      (⇑p =ᵐ[volume] fun x => inverseReal d x * inverseReal (derivWeight i u) x) ∧
      (⇑q =ᵐ[volume] fun x => inverseReal d x *
        inverseReal (fun k => (χ k : ℂ) * derivWeight i u k) x) ∧
      ‖radialPhysicalTaper hχM hχ p - q‖ ≤
        ‖(radialAngularFactor : ℂ)‖ * C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume *
        lpNorm u 2 volume := by
  let v := derivWeight i u
  let vχ (k : Space3) := (χ k : ℂ) * v k
  have hv : Measurable v := by
    change Measurable (fun k : Space3 => (k i : ℂ) * Complex.I * u k)
    exact (((PiLp.continuous_apply 2 _ i).measurable.complex_ofReal).mul measurable_const).mul hu
  have hvS (k : Space3) : conj (v (-k)) = v k := by
    simp only [v,derivWeight,map_mul,PiLp.neg_apply,Complex.ofReal_neg,map_neg,
      Complex.conj_ofReal,Complex.conj_I,huS,neg_mul,mul_neg,neg_neg]
  have hχB (k : Space3) : |χ k| ≤ 1 := (abs_of_nonneg (hχ k).1).trans_le (hχ k).2
  have hvχ : Measurable vχ := (Complex.continuous_ofReal.measurable.comp hχM).mul hv
  have hvχB (k : Space3) : ‖vχ k‖ ≤ ‖v k‖ := by
    rw [show vχ k = (χ k : ℂ) * v k from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχB k)
  have hvχ₁ : Integrable vχ := hdu₁.norm.mono' hvχ.aestronglyMeasurable (.of_forall hvχB)
  have hvχ₂ : MemLp vχ 2 volume := hdu₂.mono hvχ.aestronglyMeasurable (.of_forall hvχB)
  have hvχS (k : Space3) : conj (vχ (-k)) = vχ k := by
    simp only [vχ,map_mul,Complex.conj_ofReal,hEven,hvS]
  let F := radialAngularProductSpectrum d v
  let G := radialAngularProductSpectrum d vχ
  have hProduct₁ {g : Space3 → ℂ} (hg : Integrable g) :
      Integrable (radialAngularProductSpectrum d g) := by
    have he : radialAngularProductSpectrum d g =
        fun k => (radialAngularFactor : ℂ) * (d ⋆[ContinuousLinearMap.mul ℂ ℂ] g) k := by
      funext k
      rfl
    rw [he]
    exact (hd₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).const_mul _
  have hF₁ : Integrable F := hProduct₁ hdu₁
  have hF₂ : MemLp F 2 volume := radialAngularProductSpectrum_memLp hd hv hd₁ hdu₂
  have hG₁ : Integrable G := hProduct₁ hvχ₁
  have hG₂ : MemLp G 2 volume := radialAngularProductSpectrum_memLp hd hvχ hd₁ hvχ₂
  let p := realInverseAngular (hF₂.toLp F)
  let q := realInverseAngular (hG₂.toLp G)
  refine ⟨p,q,?_,?_,?_⟩
  · exact (realInverseAngular_toLp_ae hF₁ hF₂).trans
      (.of_forall (inverseReal_product_hermitian hd₁ hdu₁ hvS))
  · exact (realInverseAngular_toLp_ae hG₁ hG₂).trans
      (.of_forall (inverseReal_product_hermitian hd₁ hvχ₁ hvχS))
  let E₀ (k : Space3) := ∫ z, radialTaperCommutatorKernel χ false d u i k z
  let E (k : Space3) := (radialAngularFactor : ℂ) * E₀ k
  have hE₀ := (radial_taper_commutator_L2 hC hχM hSymbol hd hu hdP hu₂ i false).2
  have hE₂ : MemLp E 2 volume := hE₀.1.const_mul _
  have hEquiv : E =ᵐ[volume] fun k => (χ k : ℂ) * F k - G k :=
    radial_taper_commutator_inputDerivative_ae hχM hχB hd hu hd₁ i hdu₂
  let Fχ (k : Space3) := (χ k : ℂ) * F k
  have hFχ_le (k : Space3) : ‖Fχ k‖ ≤ ‖F k‖ := by
    rw [show Fχ k = (χ k : ℂ) * F k from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχB k)
  have hχF : AEStronglyMeasurable Fχ volume :=
    ((Complex.continuous_ofReal.measurable.comp hχM).aestronglyMeasurable.mul hF₂.aestronglyMeasurable)
  have hFχ₁ : Integrable Fχ := hF₁.norm.mono' hχF (.of_forall hFχ_le)
  have hFχ₂ : MemLp Fχ 2 volume := hF₂.mono hχF (.of_forall hFχ_le)
  have hMap : radialPhysicalTaper hχM hχ p = realInverseAngular (hFχ₂.toLp Fχ) := by
    apply Lp.ext
    exact (radialPhysicalTaper_inverseReal hχM hχ hF₁ hF₂ (angularProduct_hermitian hdS hvS)).trans
      (realInverseAngular_toLp_ae hFχ₁ hFχ₂).symm
  have hEeq : hFχ₂.toLp Fχ - hG₂.toLp G = hE₂.toLp E := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hFχ₂.toLp Fχ) (hG₂.toLp G),hFχ₂.coeFn_toLp,
      hG₂.coeFn_toLp,hE₂.coeFn_toLp,hEquiv] with k hSub hf hg he heq
    rw [hSub,Pi.sub_apply,hf,hg,he,heq]
  have hFin : ‖C‖ₑ * eLpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume * eLpNorm u 2 volume < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top hdP.eLpNorm_lt_top) hu₂.eLpNorm_lt_top
  have hReal : lpNorm E₀ 2 volume ≤ C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume * lpNorm u 2 volume := by
    simpa only [ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg hC,toReal_eLpNorm] using
      ENNReal.toReal_mono hFin.ne hE₀.2
  rw [hMap,show q = realInverseAngular (hG₂.toLp G) from rfl,← map_sub,hEeq]
  apply (realInverseAngular_norm _).trans
  rw [Lp.norm_toLp]
  change lpNorm E 2 volume ≤ _
  rw [show E = (radialAngularFactor : ℂ) • E₀ from rfl,lpNorm_const_smul]
  rw [show ‖(radialAngularFactor : ℂ)‖ * C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume *
    lpNorm u 2 volume = ‖(radialAngularFactor : ℂ)‖ *
      (C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume * lpNorm u 2 volume) by ring]
  exact mul_le_mul_of_nonneg_left hReal (norm_nonneg _)

end QG.Scalar.Geometry
