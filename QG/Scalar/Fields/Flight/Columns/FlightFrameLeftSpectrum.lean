import QG.Scalar.Fields.Flight.Columns.FlightFrameFourier
import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLeftRow

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)

open scoped FourierTransform InnerProductSpace
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private radialAngularProductSpectrum_memLp from QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct

theorem flight_frame_left_spectrum {ι : Component → Type} [∀ j, Fintype (ι j)]
    {l : ℝ} {y p : Space3} {R : Component → Space3 × Space3 → ℂ}
    {f : Component → Env} {D : Env}
    (hD : ∀ x, D x = pilotGrazingLeftRow l y p R f x)
    (a d : ∀ j, ι j → Space3 → ℂ) (c : ∀ j, ι j → ℂ)
    (ha : ∀ b i, Function.HasTemperateGrowth (a b i))
    (hd : ∀ b i, Measurable (d b i) ∧ Integrable (d b i))
    (h : ∀ b x k, R b (x-y,(l^2)⁻¹ • k-p) =
      ∑ i, (c b i + radialAngularInverse (d b i) x) * a b i k) :
    let v := fun b i k => a b i k * faceFlatComplexFourier (f b) k
    ⇑(faceFlatComplexFourier D) =ᵐ[volume] fun k =>
      ∑ b, ∑ i, (c b i * v b i k + radialAngularProductSpectrum (d b i) (v b i) k) := by
  intro v
  classical
  let V (b : Component) (i : ι b) : Env :=
    SchwartzMap.smulLeftCLM ℂ (a b i) (faceFlatComplexFourier (f b))
  have hV (b : Component) (i : ι b) (k : Space3) : V b i k = v b i k :=
    SchwartzMap.smulLeftCLM_apply_apply (ha b i) _ _
  let P (b : Component) (i : ι b) := radialAngularProductSpectrum (d b i) (V b i)
  let B (b : Component) (i : ι b) (k : Space3) := c b i * V b i k + P b i k
  let F (k : Space3) := ∑ b, ∑ i, B b i k
  have hP₁ (b : Component) (i : ι b) : Integrable (P b i) :=
    ((hd b i).2.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (V b i).integrable).const_mul (radialAngularFactor : ℂ)
  have hB₁ (b : Component) (i : ι b) : Integrable (B b i) :=
    ((V b i).integrable.const_mul (c b i)).add (hP₁ b i)
  have hF₁ : Integrable F :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ => hB₁ b i
  have hF₂ : MemLp F 2 volume :=
    memLp_finsetSum _ fun b _ => memLp_finsetSum _ fun i _ =>
      (((V b i).memLp 2 volume).const_mul (c b i)).add
        (radialAngularProductSpectrum_memLp (hd b i).1 (V b i).continuous.measurable
          (hd b i).2 ((V b i).memLp 2 volume))
  have hScale : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let E (x k : Space3) := Complex.exp (↑(⟪k,x⟫_ℝ) * Complex.I)
  have hPhase (x : Space3) {g : Space3 → ℂ} (hg : Integrable g) :
      Integrable (fun k => E x k * g k) :=
    hg.bdd_mul (show Continuous (E x) by dsimp only [E]; fun_prop).aestronglyMeasurable
      (.of_forall fun k => (Complex.norm_exp_ofReal_mul_I _).le)
  have hInv (g : Space3 → ℂ) (x : Space3) :
      radialAngularInverse g x = (radialAngularFactor : ℂ) * ∫ k, E x k * g k := by
    rw [radialAngularInverse, Real.fourierInv_eq']
    congr 1
    apply integral_congr_ae (.of_forall fun k => ?_)
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hScale.ne', one_mul]
    rfl
  have hSum {κ : Type} [Fintype κ] (g : κ → Space3 → ℂ)
      (hg : ∀ j, Integrable (g j)) (x : Space3) :
      radialAngularInverse (fun k => ∑ j, g j k) x = ∑ j, radialAngularInverse (g j) x := by
    simp only [hInv, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hPhase x (hg j), Finset.mul_sum]
  have hMul (z : ℂ) (g : Space3 → ℂ) (x : Space3) :
      radialAngularInverse (fun k => z * g k) x = z * radialAngularInverse g x := by
    simp only [hInv, mul_left_comm (E x _), integral_const_mul]
    ring
  have hBInv (b : Component) (i : ι b) (x : Space3) :
      radialAngularInverse (B b i) x =
        (c b i + radialAngularInverse (d b i) x) * radialAngularInverse (V b i) x := by
    have hAdd : radialAngularInverse (B b i) x =
        radialAngularInverse (fun k => c b i * V b i k) x + radialAngularInverse (P b i) x := by
      simp only [hInv, B, mul_add]
      rw [integral_add (hPhase x ((V b i).integrable.const_mul (c b i)))
        (hPhase x (hP₁ b i))]
      ring
    rw [hAdd, hMul, radialAngularInverse_product (hd b i).2 (V b i).integrable, add_mul]
  have hReflect (g : Env) (x : Space3) :
      faceFlatComplexFourier g (-x) = radialAngularInverse g x := by
    rw [faceFlatComplexFourier_apply, hInv]
    change (radialAngularFactor : ℂ) * (∫ k, Complex.exp (-Complex.I * ⟪-x,k⟫_ℝ) * g k) = _
    congr 1
    apply integral_congr_ae (.of_forall fun k => ?_)
    simp only [E, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg,
      real_inner_comm x k, mul_comm Complex.I]
  have hRow (b : Component) (x : Space3) :
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
        (fun k => R b (x-y,(l^2)⁻¹ • k-p)) (faceFlatComplexFourier (f b))) (-x) =
      ∑ i, radialAngularInverse (B b i) x := by
    let q (i : ι b) := c b i + radialAngularInverse (d b i) x
    have hGrowth : (fun k => R b (x-y,(l^2)⁻¹ • k-p)).HasTemperateGrowth := by
      simp only [h]
      exact Function.HasTemperateGrowth.sum fun i _ =>
        (Function.HasTemperateGrowth.const (q i)).fun_mul (ha b i)
    have hSchwartz : (⇑(SchwartzMap.smulLeftCLM ℂ
        (fun k => R b (x-y,(l^2)⁻¹ • k-p)) (faceFlatComplexFourier (f b))) : Space3 → ℂ) =
        fun k => ∑ i, q i * V b i k := by
      funext k
      rw [SchwartzMap.smulLeftCLM_apply_apply hGrowth, smul_eq_mul, h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hV, ← mul_assoc]
    rw [hReflect, hSchwartz, hSum _ (fun i => (V b i).integrable.const_mul (q i))]
    exact Finset.sum_congr rfl fun i _ => by rw [hMul, hBInv]
  have hPhysical (x : Space3) : radialAngularInverse F x = D x := by
    rw [hD]
    simp only [pilotGrazingLeftRow, hRow]
    change radialAngularInverse (fun k => ∑ b, ∑ i, B b i k) x = _
    rw [hSum _ (fun b => integrable_finsetSum _ fun i _ => hB₁ b i)]
    exact Finset.sum_congr rfl fun b _ => hSum _ (hB₁ b) x
  let G := faceFlatComplexFourier D
  have hG₂ : MemLp G 2 volume := G.memLp 2 volume
  have hEq : hF₂.toLp F = hG₂.toLp G := by
    apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
    change (𝓕⁻ (hF₂.toLp F) : FourierLp) = 𝓕⁻ (hG₂.toLp G)
    apply Lp.ext
    filter_upwards [QG.Geometry.fourierInv_ae_eq_Lp hF₁ hF₂,
      QG.Geometry.fourierInv_ae_eq_Lp G.integrable hG₂] with x hFx hGx
    rw [← hFx, ← hGx]
    have hx := (hPhysical ((2 * Real.pi) • x)).trans
      (flight_frame_fourier D ((2 * Real.pi) • x)).1.symm
    simp only [radialAngularInverse, inv_smul_smul₀ hScale.ne'] at hx
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hScale _).ne') hx
  have hGAE := hG₂.coeFn_toLp
  rw [← hEq] at hGAE
  refine (hGAE.symm.trans hF₂.coeFn_toLp).trans (.of_forall fun k => ?_)
  have hV' (b : Component) (i : ι b) : (V b i : Space3 → ℂ) = v b i := funext (hV b i)
  simp only [F, B, P, hV']

end QG.Scalar.Fields
