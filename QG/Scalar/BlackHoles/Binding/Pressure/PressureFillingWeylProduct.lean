import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! First-order scalar Weyl composition in the momentum representation. Volume V uses
radian momenta. The Lebesgue `L²` Fourier coordinates here use cycles, so a scaled midpoint
is `(p + z/2) / (K/(2π))`. -/

noncomputable section

open Filter FourierTransform Function MeasureTheory Set QG.ScalarModel
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace QG.Scalar.Binding.PressureFillingWeylProduct

open PressureFillingSemiclassical (Spatial kernelIntegrand kernelOperator kernelOperator_norm kernelOperator_inner)

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Fourier transform of the symbol in position, evaluated at displacement
`d` and scaled average momentum `ξ`. -/
def positionFourier (a : Space3 × Space3 → ℂ) (d ξ : Space3) : ℂ :=
  𝓕 (fun x => a (x,ξ)) d

def inverseWeight (n : ℕ) (z : Space3) : ℝ := ((1 + ‖z‖) ^ n)⁻¹

private theorem inverseWeight_nonneg (n : ℕ) (z : Space3) : 0 ≤ inverseWeight n z := by
  unfold inverseWeight
  positivity

private theorem inverseWeight_le_one (n : ℕ) (z : Space3) : inverseWeight n z ≤ 1 := by
  unfold inverseWeight
  have h : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  exact inv_le_one_of_one_le₀ h

private theorem inverseWeight_continuous (n : ℕ) : Continuous (inverseWeight n) := by
  unfold inverseWeight
  exact ((continuous_const.add continuous_norm).pow n).inv₀
    (fun z => pow_ne_zero _ (by positivity : (1 + ‖z‖) ≠ 0))

private theorem inverseWeight_integrable : Integrable (inverseWeight 4) := by
  have h := integrable_one_add_norm (E := Space3) (μ := (volume : Measure Space3)) (r := 4)
    (by norm_num [finrank_euclideanSpace])
  convert h using 1
  ext z
  rw [inverseWeight, Real.rpow_neg (by positivity)]
  congr 1
  exact (Real.rpow_natCast (1 + ‖z‖) 4).symm

private theorem weight5_le_weight4 (z : Space3) : inverseWeight 5 z ≤ inverseWeight 4 z := by
  unfold inverseWeight
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide)

private theorem norm_weight5_le_weight4 (z : Space3) : ‖z‖ * inverseWeight 5 z ≤ inverseWeight 4 z := by
  unfold inverseWeight
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, mul_inv, ← mul_assoc, mul_comm ‖z‖,
    mul_assoc, ← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith))
    (inv_nonneg.mpr (by positivity))).trans_eq (mul_one _)

/-- Uniform zeroth and first-order momentum bounds for a partially
Fourier-transformed scalar symbol. The fifth power leaves an integrable
fourth-power envelope after one momentum displacement. -/
structure FourierJet (f : Space3 → Space3 → ℂ) (A L : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ L
  measurable : Measurable (uncurry f)
  value : ∀ d ξ, ‖f d ξ‖ ≤ A * inverseWeight 5 d
  difference : ∀ d ξ η, ‖f d ξ - f d η‖ ≤ L * (‖ξ - η‖ * inverseWeight 5 d)

private def average (K : ℝ) (p z : Space3) : Space3 :=
  (K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • z)

/-- Momentum kernel with input `p + z`, in the Lebesgue coordinates
of Mathlib's unitary Fourier transform. -/
def momentumKernel (f : Space3 → Space3 → ℂ) (K : ℝ) (q : Space3 × Space3) : ℂ :=
  f (-q.2) (average K q.1 q.2)

/-- Product through intermediate momentum `p + w`. -/
def productIntegrand (f g : Space3 → Space3 → ℂ) (K : ℝ) (p z w : Space3) : ℂ :=
  momentumKernel f K (p,w) * momentumKernel g K (p + w,z - w)

/-- Freeze both momenta at the external midpoint. At this fixed value,
convolution in displacement is the Fourier transform of the product. -/
def frozenIntegrand (f g : Space3 → Space3 → ℂ) (K : ℝ) (p z w : Space3) : ℂ :=
  f (-w) (average K p z) * g (w - z) (average K p z)

private theorem average_first (K : ℝ) (p z w : Space3) :
    average K p w - average K p z = ((K / (2 * Real.pi))⁻¹ / 2) • (w - z) := by
  simp only [average, smul_add, add_sub_add_left_eq_sub, smul_smul, ← smul_sub, div_eq_mul_inv]
  norm_num

private theorem average_second (K : ℝ) (p z w : Space3) :
    average K (p + w) (z - w) - average K p z = ((K / (2 * Real.pi))⁻¹ / 2) • w := by
  simp only [average, smul_add, smul_sub, smul_smul]
  module

private theorem scale_half {K : ℝ} (hK : 0 < K) :
    (K / (2 * Real.pi))⁻¹ / 2 = Real.pi / K := by
  field_simp [hK.ne', Real.pi_ne_zero]

private theorem productIntegrand_measurable {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) :
    Measurable (fun q : (Space3 × Space3) × Space3 => productIntegrand f g K q.1.1 q.1.2 q.2) := by
  have h₁ : Measurable (fun q : (Space3 × Space3) × Space3 => (-q.2, average K q.1.1 q.2)) := by
    unfold average
    fun_prop
  have h₂ : Measurable (fun q : (Space3 × Space3) × Space3 =>
      (-(q.1.2 - q.2), average K (q.1.1 + q.2) (q.1.2 - q.2))) := by
    unfold average
    fun_prop
  exact (hf.measurable.comp h₁).mul (hg.measurable.comp h₂)

private theorem frozenIntegrand_measurable {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) :
    Measurable (fun q : (Space3 × Space3) × Space3 => frozenIntegrand f g K q.1.1 q.1.2 q.2) := by
  have h₁ : Measurable (fun q : (Space3 × Space3) × Space3 => (-q.2, average K q.1.1 q.1.2)) := by
    unfold average
    fun_prop
  have h₂ : Measurable (fun q : (Space3 × Space3) × Space3 => (q.2 - q.1.2, average K q.1.1 q.1.2)) := by
    unfold average
    fun_prop
  exact (hf.measurable.comp h₁).mul (hg.measurable.comp h₂)

/-- The pointwise first-order momentum kernel error, with the exact
`π/K` coefficient from each midpoint displacement. -/
theorem productIntegrand_error {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) {K : ℝ} (hK : 0 < K)
    (p z w : Space3) :
    ‖productIntegrand f g K p z w - frozenIntegrand f g K p z w‖ ≤
      (Real.pi / K * (L * B + A * M)) * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
  let ξ := average K p z
  let η := average K p w
  let ζ := average K (p + w) (z - w)
  have hη : ‖η - ξ‖ = Real.pi / K * ‖w - z‖ := by
    rw [show η - ξ = _ from average_first K p z w, scale_half hK, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / K)]
  have hζ : ‖ζ - ξ‖ = Real.pi / K * ‖w‖ := by
    rw [show ζ - ξ = _ from average_second K p z w, scale_half hK, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / K)]
  have hneg (n : ℕ) : inverseWeight n (-w) = inverseWeight n w := by simp [inverseWeight]
  have hdecomp : productIntegrand f g K p z w - frozenIntegrand f g K p z w =
      (f (-w) η - f (-w) ξ) * g (w - z) ζ + f (-w) ξ * (g (w - z) ζ - g (w - z) ξ) := by
    simp only [productIntegrand, momentumKernel, frozenIntegrand, neg_sub]
    change f (-w) η * g (w - z) ζ - f (-w) ξ * g (w - z) ξ = _
    ring
  have hc₁ := hf.difference (-w) η ξ
  have hc₂ := hg.difference (w - z) ζ ξ
  have hb := hg.value (w - z) ζ
  have ha := hf.value (-w) ξ
  rw [hη, hneg] at hc₁
  rw [hζ] at hc₂
  rw [hneg] at ha
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (L * ((Real.pi / K * ‖w - z‖) * inverseWeight 5 w)) *
          (B * inverseWeight 5 (w - z)) +
        (A * inverseWeight 5 w) * (M * ((Real.pi / K * ‖w‖) * inverseWeight 5 (w - z))) := by
      have hπK : 0 ≤ Real.pi / K := by positivity
      exact add_le_add (mul_le_mul hc₁ hb (norm_nonneg _)
        (mul_nonneg hf.nonneg.2 (mul_nonneg (mul_nonneg hπK (norm_nonneg _)) (inverseWeight_nonneg _ _))))
        (mul_le_mul ha hc₂ (norm_nonneg _) (mul_nonneg hf.nonneg.1 (inverseWeight_nonneg _ _)))
    _ = (Real.pi / K * (L * B)) * (inverseWeight 5 w * (‖w - z‖ * inverseWeight 5 (w - z))) +
        (Real.pi / K * (A * M)) * ((‖w‖ * inverseWeight 5 w) * inverseWeight 5 (w - z)) := by ring
    _ ≤ (Real.pi / K * (L * B)) * (inverseWeight 4 w * inverseWeight 4 (w - z)) +
        (Real.pi / K * (A * M)) * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
      have h₁ := mul_le_mul (weight5_le_weight4 w) (norm_weight5_le_weight4 (w - z))
        (mul_nonneg (norm_nonneg _) (inverseWeight_nonneg _ _)) (inverseWeight_nonneg _ _)
      have h₂ := mul_le_mul (norm_weight5_le_weight4 w) (weight5_le_weight4 (w - z))
        (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _)
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity [hf.nonneg.2, hg.nonneg.1]))
        (mul_le_mul_of_nonneg_left h₂ (by positivity [hf.nonneg.1, hg.nonneg.2]))
    _ = _ := by ring


/-- Convolution of the two integrable fourth-power majorants on
three-dimensional displacement space. -/
def convolutionEnvelope (z : Space3) : ℝ :=
  ∫ w, inverseWeight 4 w * inverseWeight 4 (w - z)

private theorem convolutionRow_integrable (z : Space3) :
    Integrable (fun w => inverseWeight 4 w * inverseWeight 4 (w - z)) := by
  refine inverseWeight_integrable.mono' (((inverseWeight_continuous 4).mul
    ((inverseWeight_continuous 4).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _))]
  exact (mul_le_mul_of_nonneg_left (inverseWeight_le_one 4 _) (inverseWeight_nonneg _ _)).trans_eq
    (mul_one _)

private theorem weight_even (n : ℕ) (x : Space3) : inverseWeight n (-x) = inverseWeight n x := by
  simp [inverseWeight]

private theorem convolutionProd_integrable : Integrable
    (fun q : Space3 × Space3 => inverseWeight 4 q.2 * inverseWeight 4 (q.2 - q.1))
    ((volume : Measure Space3).prod volume) := by
  have h := (measurePreserving_prod_sub_swap (volume : Measure Space3) volume).integrable_comp_of_integrable
    (inverseWeight_integrable.mul_prod inverseWeight_integrable)
  change Integrable (fun q : Space3 × Space3 => inverseWeight 4 q.2 * inverseWeight 4 (q.1 - q.2)) _ at h
  convert h using 1
  ext q
  rw [← neg_sub q.1 q.2, weight_even]

theorem convolutionEnvelope_integral : Integrable convolutionEnvelope ∧
    (∫ z, convolutionEnvelope z) = (∫ w, inverseWeight 4 w) ^ 2 := by
  refine ⟨convolutionProd_integrable.integral_prod_left, ?_⟩
  unfold convolutionEnvelope
  rw [← integral_prod _ convolutionProd_integrable, integral_prod_symm _ convolutionProd_integrable]
  have he (w : Space3) : (∫ z, inverseWeight 4 w * inverseWeight 4 (w - z)) =
      inverseWeight 4 w * ∫ z, inverseWeight 4 z := by
    rw [integral_const_mul]
    congr 1
    calc
      _ = ∫ z : Space3, inverseWeight 4 (z - w) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change inverseWeight 4 (w - z) = inverseWeight 4 (z - w)
        rw [← neg_sub z w, weight_even]
      _ = _ := integral_sub_right_eq_self (inverseWeight 4) w
  simp_rw [he, integral_mul_const, pow_two]

/-- The difference of the two product kernels after integrating through
the intermediate momentum. -/
def productRemainder (f g : Space3 → Space3 → ℂ) (K : ℝ)
    (q : Space3 × Space3) : ℂ :=
  ∫ w, productIntegrand f g K q.1 q.2 w - frozenIntegrand f g K q.1 q.2 w

theorem productRemainder_measurable {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) :
    Measurable (productRemainder f g K) :=
  ((productIntegrand_measurable hf hg K).sub (frozenIntegrand_measurable hf hg K)).stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure Space3)) |>.measurable

set_option maxHeartbeats 600000 in
theorem productRemainder_bound {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) {K : ℝ} (hK : 0 < K) (p z : Space3) :
    ‖productRemainder f g K (p,z)‖ ≤
      (Real.pi / K * (L * B + A * M)) * convolutionEnvelope z := by
  let b := Real.pi / K * (L * B + A * M)
  let F : Space3 → ℂ := fun w => productIntegrand f g K p z w - frozenIntegrand f g K p z w
  let G : Space3 → ℝ := fun w => b * (inverseWeight 4 w * inverseWeight 4 (w - z))
  have hbound : Integrable G :=
    (convolutionRow_integrable z).const_mul b
  have hrow : Measurable (fun w : Space3 => ((p,z),w)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable F := ((productIntegrand_measurable hf hg K).sub
    (frozenIntegrand_measurable hf hg K)).comp hrow
  have hmajorant : ∀ w, ‖F w‖ ≤ G w := productIntegrand_error hf hg hK p z
  have hi : Integrable F := hbound.mono' hm.aestronglyMeasurable (ae_of_all _ hmajorant)
  change ‖∫ w, F w‖ ≤ b * convolutionEnvelope z
  refine (norm_integral_le_integral_norm F).trans ((integral_mono hi.norm hbound hmajorant).trans_eq ?_)
  exact integral_const_mul _ _

private theorem remainderConstant_nonneg {A B L M K : ℝ} {f g : Space3 → Space3 → ℂ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (hK : 0 < K) :
    0 ≤ Real.pi / K * (L * B + A * M) :=
  mul_nonneg (by positivity) (add_nonneg (mul_nonneg hf.nonneg.2 hg.nonneg.1)
    (mul_nonneg hf.nonneg.1 hg.nonneg.2))

/-- The integrated first-order error is a Lebesgue `L²` operator, with
an explicit Schur bound and the literal weak kernel read. -/
theorem productRemainder_operator {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) {K : ℝ} (hK : 0 < K) :
    ∃ E : Spatial →L[ℂ] Spatial,
      ‖E‖ ≤ Real.pi / K * (L * B + A * M) * (∫ w, inverseWeight 4 w) ^ 2 ∧
      ∀ u v : Spatial, ⟪E u,v⟫_ℂ = ∫ q, kernelIntegrand (productRemainder f g K) u v q
        ∂((volume : Measure Space3).prod volume) := by
  let b := Real.pi / K * (L * B + A * M)
  let h := convolutionEnvelope_integral.1.const_mul b
  let hm := productRemainder_measurable hf hg K
  let hd := productRemainder_bound hf hg hK
  refine ⟨kernelOperator hm h hd, (kernelOperator_norm hm h hd).trans_eq ?_, kernelOperator_inner hm h hd⟩
  rw [integral_const_mul, convolutionEnvelope_integral.2]

private theorem compactPositionSlice {F : Type*} [Zero F] {a : Space3 × Space3 → F}
    (ha : HasCompactSupport a) (ξ : Space3) : HasCompactSupport (fun x => a (x,ξ)) := by
  let S := Prod.fst '' tsupport a
  have hS : IsCompact S := ha.image continuous_fst
  refine hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hS.isClosed)
  intro x hx
  exact ⟨(x,ξ), subset_closure hx, rfl⟩

private theorem smoothPositionSlice {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (ξ : Space3) : ContDiff ℝ ∞ (fun x => a (x,ξ)) :=
  ha.comp (contDiff_id.prodMk contDiff_const)

open scoped SchwartzMap Convolution in
/-- At the external midpoint, the frozen product is exactly the momentum
kernel of the pointwise symbol product. -/
theorem frozenIntegrand_integral {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (K : ℝ) (p z : Space3) :
    (∫ w, frozenIntegrand (positionFourier a) (positionFourier b) K p z w) =
      momentumKernel (positionFourier (a * b)) K (p,z) := by
  let ξ := average K p z
  let F : 𝓢(Space3, ℂ) := (compactPositionSlice hca ξ).toSchwartzMap (smoothPositionSlice ha ξ)
  let G : 𝓢(Space3, ℂ) := (compactPositionSlice hcb ξ).toSchwartzMap (smoothPositionSlice hb ξ)
  let m := ContinuousLinearMap.mul ℂ ℂ
  have hneg (H : 𝓢(Space3, ℂ)) (x : Space3) : 𝓕 (𝓕 H) x = H (-x) := by
    calc
      _ = 𝓕⁻ (𝓕 H) (-x) := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
        rfl
      _ = _ := by rw [fourierInv_fourier_eq]
  have hfourier : SchwartzMap.convolution m (𝓕 F) (𝓕 G) = 𝓕 (SchwartzMap.pairing m F G) := by
    apply (fourierCLE ℂ 𝓢(Space3, ℂ)).injective
    ext x
    simp only [fourierCLE_apply, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, hneg]
  calc
    _ = ∫ w, frozenIntegrand (positionFourier a) (positionFourier b) K p z (-w) :=
      (integral_neg_eq_self _ (volume : Measure Space3)).symm
    _ = SchwartzMap.convolution m (𝓕 F) (𝓕 G) (-z) := by
      rw [SchwartzMap.convolution_apply]
      simp only [convolution, frozenIntegrand, neg_neg, SchwartzMap.fourier_coe, positionFourier]
      congr 1
      ext w
      rw [show -w - z = -z - w by abel]
      rfl
    _ = _ := by
      rw [hfourier, SchwartzMap.fourier_coe]
      rfl

private theorem positionFourier_decay {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (n : ℕ) :
    ∃ C ≥ 0, ∀ d ξ, ‖positionFourier a d ξ‖ ≤ C * inverseWeight n d := by
  obtain ⟨r, hr⟩ := (hc.image continuous_fst).isBounded.subset_closedBall (0 : Space3)
  let b : Space3 × Space3 → ℂ := a ∘ Prod.swap
  have hb : ContDiff ℝ ∞ b := ha.comp (contDiff_snd.prodMk contDiff_fst)
  have hcb : HasCompactSupport b := hc.comp_homeomorph (Homeomorph.prodComm Space3 Space3)
  have hpos (ξ x : Space3) (hx : b (ξ,x) ≠ 0) : ‖x‖ ≤ r := by
    have hball := hr (show x ∈ Prod.fst '' tsupport a from ⟨(x,ξ), subset_closure hx, rfl⟩)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  obtain ⟨C, hC, h⟩ := PressureFillingSemiclassical.symbol_fourier_decay hb hcb hpos n
  exact ⟨C, hC, fun d ξ => h ξ d⟩

private def fourierPhase (d x : Space3) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪x,d⟫_ℝ) * Complex.I)

private theorem fourierPhase_norm (d x : Space3) : ‖fourierPhase d x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem fourierPhase_continuous : Continuous (uncurry fourierPhase) := by
  unfold uncurry fourierPhase
  fun_prop

set_option maxHeartbeats 600000 in
private theorem positionFourier_measurable {a : Space3 × Space3 → ℂ} (ha : Continuous a) :
    Measurable (uncurry (positionFourier a)) := by
  have hphase : Continuous (fun q : (Space3 × Space3) × Space3 => (q.1.1,q.2)) := by fun_prop
  have hsymbol : Continuous (fun q : (Space3 × Space3) × Space3 => (q.2,q.1.2)) := by fun_prop
  have h : Continuous (fun q : (Space3 × Space3) × Space3 => fourierPhase q.1.1 q.2 • a (q.2,q.1.2)) :=
    (fourierPhase_continuous.comp hphase).smul (ha.comp hsymbol)
  change Measurable (fun q : Space3 × Space3 => 𝓕 (fun x => a (x,q.2)) q.1)
  simpa only [Real.fourier_eq', fourierPhase] using
    (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space3))).measurable

private def positionFourierDerivative (a : Space3 × Space3 → ℂ) (d ξ x : Space3) : Space3 →L[ℝ] ℂ :=
  fourierPhase d x • (fderiv ℝ a (x,ξ)).comp (ContinuousLinearMap.inr ℝ Space3 Space3)

private theorem positionFourierDerivative_continuous {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (d ξ : Space3) : Continuous (positionFourierDerivative a d ξ) := by
  unfold positionFourierDerivative
  exact (fourierPhase_continuous.comp (continuous_const.prodMk continuous_id)).smul
    (((ha.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const)

private theorem positionFourierDerivative_integrable {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (d ξ : Space3) :
    Integrable (positionFourierDerivative a d ξ) := by
  apply (positionFourierDerivative_continuous ha d ξ).integrable_of_hasCompactSupport
  have hc' : HasCompactSupport (fderiv ℝ a) := HasCompactSupport.fderiv ℝ hc
  apply (compactPositionSlice hc' ξ).mono
  intro x hx
  by_contra he
  have hz : fderiv ℝ a (x,ξ) = 0 := notMem_support.mp he
  apply hx
  rw [← norm_eq_zero, positionFourierDerivative, norm_smul, hz, ContinuousLinearMap.zero_comp,
    norm_zero, mul_zero]

private theorem positionFourier_hasFDerivAt {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (d ξ : Space3) :
    HasFDerivAt (positionFourier a d) (∫ x, positionFourierDerivative a d ξ x) ξ := by
  let F : Space3 → Space3 → ℂ := fun η x => fourierPhase d x • a (x,η)
  have hcont (η : Space3) : Continuous (F η) :=
    (fourierPhase_continuous.comp (continuous_const.prodMk continuous_id)).smul
      (ha.continuous.comp (continuous_id.prodMk continuous_const))
  have hi : Integrable (F ξ) := by
    apply (hcont ξ).integrable_of_hasCompactSupport
    apply (compactPositionSlice hc ξ).mono
    intro x hx
    by_contra he
    exact hx (by simp [F, notMem_support.mp he])
  let S : Set Space3 := Prod.fst '' tsupport a
  have hS : IsCompact S := hc.image continuous_fst
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (ha.continuous_fderiv (by simp)).continuousOn
  let B : Space3 → ℝ := S.indicator fun _ => max C 0
  have hB : Integrable B := (integrable_indicator_iff hS.isClosed.measurableSet).2
    (integrableOn_const hS.measure_lt_top.ne)
  have hdom (x η : Space3) : ‖positionFourierDerivative a d η x‖ ≤ B x := by
    by_cases hx : (x,η) ∈ tsupport a
    · have hxS : x ∈ S := ⟨(x,η), hx, rfl⟩
      rw [show B x = max C 0 from indicator_of_mem hxS _,
        positionFourierDerivative, norm_smul, fourierPhase_norm, one_mul]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ Space3 Space3)
          (norm_nonneg _)).trans_eq (mul_one _))).trans ((hC (x,η) hx).trans (le_max_left _ _))
    · rw [positionFourierDerivative, fderiv_of_notMem_tsupport ℝ hx,
        ContinuousLinearMap.zero_comp, norm_smul, norm_zero, mul_zero]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hdiff (x η : Space3) : HasFDerivAt (fun η => F η x) (positionFourierDerivative a d η x) η := by
    have hd := (ha.differentiable (by simp) (x,η)).hasFDerivAt
    have he : HasFDerivAt (fun p : Space3 => (x,p)) (ContinuousLinearMap.inr ℝ Space3 Space3) η :=
      hasFDerivAt_prodMk_right x η
    exact (hd.comp η he).const_smul (fourierPhase d x)
  have hr : HasFDerivAt (fun η => ∫ x, F η x) (∫ x, positionFourierDerivative a d ξ x) ξ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
      (Eventually.of_forall fun η => (hcont η).aestronglyMeasurable) hi
      (positionFourierDerivative_continuous ha d ξ).aestronglyMeasurable
      (ae_of_all _ fun x η _ => hdom x η) hB (ae_of_all _ fun x η _ => hdiff x η)
  have he : positionFourier a d = fun η => ∫ x, F η x := by
    funext η
    rw [positionFourier, Real.fourier_eq']
    rfl
  rwa [he]

/-- Compact smooth symbols supply the uniform Fourier value and momentum
Lipschitz bounds used by the first-order product estimate. -/
theorem positionFourier_jet {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ∃ A L, FourierJet (positionFourier a) A L := by
  obtain ⟨A, hA, hav⟩ := positionFourier_decay ha hc 5
  let e := stdOrthonormalBasis ℝ Space3
  let b (i : Fin (Module.finrank ℝ Space3)) (q : Space3 × Space3) : ℂ :=
    fderiv ℝ a q (0,e i)
  have hb (i : Fin (Module.finrank ℝ Space3)) : ContDiff ℝ ∞ (b i) := by
    unfold b
    exact (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose C hC hdecay using fun i => positionFourier_decay (hb i) (HasCompactSupport.fderiv_apply ℝ hc (0,e i)) 5
  let L : ℝ := ∑ i, C i
  refine ⟨A, L, ⟨hA, Finset.sum_nonneg (fun i _ => hC i)⟩, positionFourier_measurable ha.continuous, hav, ?_⟩
  intro d ξ η
  have hd (θ : Space3) := positionFourier_hasFDerivAt ha hc d θ
  have hn (θ : Space3) : ‖fderiv ℝ (positionFourier a d) θ‖ ≤ L * inverseWeight 5 d := by
    let D : Space3 →L[ℝ] ℂ := ∫ x, positionFourierDerivative a d θ x
    rw [(hd θ).fderiv]
    change ‖D‖ ≤ _
    apply D.opNorm_le_bound (mul_nonneg (Finset.sum_nonneg (fun i _ => hC i)) (inverseWeight_nonneg _ _))
    intro v
    have hD (i : Fin (Module.finrank ℝ Space3)) : D (e i) = positionFourier (b i) d θ := by
      rw [show D = _ from rfl, ContinuousLinearMap.integral_apply (positionFourierDerivative_integrable ha hc d θ)]
      rw [positionFourier, Real.fourier_eq']
      rfl
    calc
      ‖D v‖ = ‖∑ i, ⟪e i,v⟫_ℝ • D (e i)‖ := by
        conv_lhs => rw [← e.sum_repr' v, map_sum]
        simp only [map_smul]
      _ ≤ ∑ i, ‖⟪e i,v⟫_ℝ • D (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * (C i * inverseWeight 5 d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, hD]
        refine mul_le_mul ?_ (hdecay i d θ) (norm_nonneg _) (norm_nonneg _)
        simpa only [e.norm_eq_one, one_mul] using norm_inner_le_norm (e i) v
      _ = L * inverseWeight 5 d * ‖v‖ := by
        unfold L
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hm := (convex_univ : Convex ℝ (univ : Set Space3)).norm_image_sub_le_of_norm_fderiv_le
    (fun θ _ => (hd θ).differentiableAt) (fun θ _ => hn θ) (mem_univ η) (mem_univ ξ)
  exact hm.trans_eq (by ring)

/-- Momentum kernel obtained by integrating through the intermediate momentum. -/
def integratedProductKernel (f g : Space3 → Space3 → ℂ) (K : ℝ)
    (q : Space3 × Space3) : ℂ := ∫ w, productIntegrand f g K q.1 q.2 w

private theorem productRow_majorant {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) (p z w : Space3) :
    ‖productIntegrand f g K p z w‖ ≤ (A * B) * (inverseWeight 4 w * inverseWeight 4 (w - z)) ∧
      ‖frozenIntegrand f g K p z w‖ ≤ (A * B) * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
  have h {ξ η : Space3} : ‖f (-w) ξ * g (w - z) η‖ ≤
      (A * B) * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
    have h₁ := (hf.value (-w) ξ).trans
      (mul_le_mul_of_nonneg_left (weight5_le_weight4 (-w)) hf.nonneg.1)
    have h₂ := (hg.value (w - z) η).trans
      (mul_le_mul_of_nonneg_left (weight5_le_weight4 (w - z)) hg.nonneg.1)
    rw [weight_even] at h₁
    rw [norm_mul]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hf.nonneg.1 (inverseWeight_nonneg _ _))).trans_eq ?_
    ring
  exact ⟨by simpa only [productIntegrand, momentumKernel, neg_sub] using h, h⟩

set_option maxHeartbeats 600000 in
private theorem productRows_integrable {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) (p z : Space3) :
    Integrable (productIntegrand f g K p z) ∧ Integrable (frozenIntegrand f g K p z) := by
  have hrow : Measurable (fun w : Space3 => ((p,z),w)) := measurable_const.prodMk measurable_id
  let G : Space3 → ℝ := fun w => (A * B) * (inverseWeight 4 w * inverseWeight 4 (w - z))
  have hi : Integrable G := (convolutionRow_integrable z).const_mul (A * B)
  have hp : Measurable (productIntegrand f g K p z) := (productIntegrand_measurable hf hg K).comp hrow
  have hq : Measurable (frozenIntegrand f g K p z) := (frozenIntegrand_measurable hf hg K).comp hrow
  have hpm (w : Space3) : ‖productIntegrand f g K p z w‖ ≤ G w := (productRow_majorant hf hg K p z w).1
  have hqm (w : Space3) : ‖frozenIntegrand f g K p z w‖ ≤ G w := (productRow_majorant hf hg K p z w).2
  exact ⟨hi.mono' hp.aestronglyMeasurable (ae_of_all _ hpm), hi.mono' hq.aestronglyMeasurable (ae_of_all _ hqm)⟩

/-- First-order error for compact smooth symbols. The formula on the right
is the literal difference of the integrated product and the product-symbol kernels. -/
theorem smoothMomentumProduct_remainder {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ A B L M, FourierJet (positionFourier a) A L ∧ FourierJet (positionFourier b) B M ∧
      ∀ K > 0, ∃ E : Spatial →L[ℂ] Spatial,
        ‖E‖ ≤ Real.pi / K * (L * B + A * M) * (∫ w, inverseWeight 4 w) ^ 2 ∧
        ∀ u v : Spatial, ⟪E u,v⟫_ℂ = ∫ q, kernelIntegrand
          (integratedProductKernel (positionFourier a) (positionFourier b) K -
            momentumKernel (positionFourier (a * b)) K) u v q ∂((volume : Measure Space3).prod volume) := by
  obtain ⟨A, L, hfa⟩ := positionFourier_jet ha hca
  obtain ⟨B, M, hfb⟩ := positionFourier_jet hb hcb
  refine ⟨A, B, L, M, hfa, hfb, ?_⟩
  intro K hK
  obtain ⟨E, hE, hr⟩ := productRemainder_operator hfa hfb hK
  refine ⟨E, hE, fun u v => (hr u v).trans ?_⟩
  have he : productRemainder (positionFourier a) (positionFourier b) K =
      integratedProductKernel (positionFourier a) (positionFourier b) K -
        momentumKernel (positionFourier (a * b)) K := by
    funext q
    rcases q with ⟨p,z⟩
    have hi := productRows_integrable hfa hfb K p z
    simp only [productRemainder, integral_sub hi.1 hi.2, frozenIntegrand_integral ha hca hb hcb,
      integratedProductKernel, Pi.sub_apply]
  rw [he]

/-- Compact correction to the positive square root, with the constant
part kept apart for quantization as a multiple of the identity. -/
def sqrtCorrection (ε : ℝ) (a : Space3 × Space3 → ℝ) (q : Space3 × Space3) : ℝ :=
  Real.sqrt (1 + ε - (a q) ^ 2) - Real.sqrt (1 + ε)

theorem sqrtCorrection_smooth_compact {ε : ℝ} (hε : 0 < ε)
    {a : Space3 × Space3 → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hb : ∀ q, |a q| ≤ 1) : ContDiff ℝ ∞ (sqrtCorrection ε a) ∧ HasCompactSupport (sqrtCorrection ε a) := by
  refine ⟨?_, HasCompactSupport.intro hc (fun q hq => ?_)⟩
  · exact ((contDiff_const.sub (ha.pow 2)).sqrt (fun q => by
      have hsq : (a q) ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb q) 2
      exact (show 0 < 1 + ε - (a q) ^ 2 by linarith).ne')).sub contDiff_const
  · have hz : a q = 0 := notMem_support.mp (fun h => hq (subset_closure h))
    simp [sqrtCorrection, hz]

theorem sqrtCorrection_square {ε : ℝ} (hε : 0 < ε)
    {a : Space3 × Space3 → ℝ} (hb : ∀ q, |a q| ≤ 1) (q : Space3 × Space3) :
    (a q) ^ 2 + (sqrtCorrection ε a q) ^ 2 +
      2 * Real.sqrt (1 + ε) * sqrtCorrection ε a q = 0 := by
  have hsq : (a q) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb q) 2
  have hx := Real.sq_sqrt (x := 1 + ε - (a q) ^ 2) (by linarith)
  have hy := Real.sq_sqrt (x := 1 + ε) (by linarith)
  unfold sqrtCorrection
  nlinarith

private theorem weakKernel_adjoint_eq {k : Space3 × Space3 → ℂ}
    (hk : ∀ x z, k (x + z,-z) = conj (k (x,z))) {T : Spatial →L[ℂ] Spatial}
    (hT : ∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand k u v q ∂((volume : Measure Space3).prod volume)) :
    T.adjoint = T := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff T T).2
  intro u v
  rw [← inner_conj_symm u (T v), hT u v, hT v u, ← integral_conj]
  let reverse : Space3 × Space3 → Space3 × Space3 := fun q => (q.1 + q.2,-q.2)
  have hm : Measurable reverse := by unfold reverse; fun_prop
  have hi : Involutive reverse := by
    intro q
    simp [reverse]
  let e : (Space3 × Space3) ≃ᵐ (Space3 × Space3) :=
    MeasurableEquiv.ofInvolutive reverse hi hm
  have hp : MeasurePreserving e ((volume : Measure Space3).prod volume) (volume.prod volume) :=
    ((MeasurePreserving.id (volume : Measure Space3)).prod (Measure.measurePreserving_neg volume)).comp
      (measurePreserving_add_prod volume volume)
  rw [← hp.integral_comp' (kernelIntegrand k u v)]
  apply integral_congr_ae
  apply ae_of_all
  rintro ⟨x,z⟩
  change conj (k (x + z,-z) * u (x + z + -z)) * v (x + z) = conj (conj (k (x,z) * v (x + z)) * u x)
  rw [hk, add_neg_cancel_right]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- The weak position Weyl kernel of a real scalar symbol is self-adjoint. -/
theorem weylPosition_adjoint_eq {a : Space3 × Space3 → ℂ}
    (ha : ∀ q, conj (a q) = a q) (K : ℝ) {T : Spatial →L[ℂ] Spatial}
    (hT : ∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand
      (PressureFillingSemiclassical.weylKernel a K) u v q ∂((volume : Measure Space3).prod volume)) :
    T.adjoint = T := by
  refine weakKernel_adjoint_eq (fun x z => ?_) hT
  simp only [PressureFillingSemiclassical.weylKernel]
  change (K / (2 * Real.pi)) ^ 3 • (∫ ξ : Space3,
      Complex.exp (↑(-K * ⟪ξ,-z⟫_ℝ) * Complex.I) * a (x + z + (1 / 2 : ℝ) • (-z), ξ)) =
    conj ((K / (2 * Real.pi)) ^ 3 • (∫ ξ : Space3,
      Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I) * a (x + (1 / 2 : ℝ) • z, ξ)))
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [map_mul, ha, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  rw [show x + z + (1 / 2 : ℝ) • (-z) = x + (1 / 2 : ℝ) • z by module]
  push_cast
  ring_nf

/-- A square-sum error of norm `η` gives the sharp squared bound for the
scaled annular sandwich. The square-sum identity is the premise supplied
by operator composition for the symbol and its compact square-root correction. -/
theorem sharpSandwich_normSq_of_squareSum {T S E : Spatial →L[ℂ] Spatial} {ε η : ℝ}
    (hε : 0 ≤ ε) (hE : ‖E‖ ≤ η)
    (h : T.adjoint.comp T + S.adjoint.comp S =
      ((1 + ε : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Spatial + E)
    (α β δ K : ℝ) :
    ‖(PressureFillingSemiclassical.scaledAnnularGate α β δ K).comp
      (T.comp (PressureFillingSemiclassical.scaledAnnularGate α β δ K))‖ ^ 2 ≤ 1 + ε + η := by
  have hη := (norm_nonneg E).trans hE
  have hrad : 0 ≤ 1 + ε + η := by positivity
  have ht : ‖T‖ ≤ Real.sqrt (1 + ε + η) := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun u => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hrad]
    have he : RCLike.re ⟪E u,u⟫_ℂ ≤ η * ‖u‖ ^ 2 := by
      calc
        _ ≤ ‖E u‖ * ‖u‖ := re_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ (η * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (E.le_of_opNorm_le hE u) (norm_nonneg _)
        _ = η * ‖u‖ ^ 2 := by ring
    have hsum : ‖T u‖ ^ 2 + ‖S u‖ ^ 2 = (1 + ε) * ‖u‖ ^ 2 + RCLike.re ⟪E u,u⟫_ℂ := by
      have hI : RCLike.re ⟪((1 + ε : ℝ) : ℂ) • u,u⟫_ℂ = (1 + ε) * ‖u‖ ^ 2 := by
        change RCLike.re ⟪(algebraMap ℝ ℂ (1 + ε)) • u,u⟫_ℂ = _
        rw [inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq]
      have hu := congrArg (fun L : Spatial →L[ℂ] Spatial => RCLike.re ⟪L u,u⟫_ℂ) h
      simpa only [add_apply, inner_add_left, map_add, smul_apply, ContinuousLinearMap.id_apply, hI,
        ← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left] using hu
    nlinarith [sq_nonneg ‖S u‖]
  let B := PressureFillingSemiclassical.scaledAnnularGate α β δ K
  calc
    ‖B.comp (T.comp B)‖ ^ 2 ≤ (Real.sqrt (1 + ε + η)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2
        ((PressureFillingSemiclassical.scalar_sandwich_norm α β δ K).trans ht)
    _ = _ := Real.sq_sqrt hrad

set_option maxHeartbeats 600000 in
/-- The two first-order square remainders give the norm bound when the
quantizations of `a²`, `r²` and `r` satisfy the corrected-symbol identity. -/
theorem sharpSandwich_normSq_of_squareErrors {T R U V : Spatial →L[ℂ] Spatial}
    {ε η₁ η₂ : ℝ} (hε : 0 ≤ ε) (hT : T.adjoint = T) (hR : R.adjoint = R)
    (hlinear : U + V + ((2 * Real.sqrt (1 + ε) : ℝ) : ℂ) • R = 0)
    (hU : ‖T.comp T - U‖ ≤ η₁) (hV : ‖R.comp R - V‖ ≤ η₂)
    (α β δ K : ℝ) :
    ‖(PressureFillingSemiclassical.scaledAnnularGate α β δ K).comp
      (T.comp (PressureFillingSemiclassical.scaledAnnularGate α β δ K))‖ ^ 2 ≤ 1 + ε + (η₁ + η₂) := by
  let c := Real.sqrt (1 + ε)
  let I := ContinuousLinearMap.id ℂ Spatial
  let S := (c : ℂ) • I + R
  let E := (T.comp T - U) + (R.comp R - V)
  have hconj : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hS : S.adjoint = S := by
    simp only [S, I, map_add, map_smulₛₗ, hconj, ContinuousLinearMap.adjoint_id, hR]
  have hcc : (c : ℂ) * (c : ℂ) = ((1 + ε : ℝ) : ℂ) := by
    exact_mod_cast (show c * c = 1 + ε from Real.mul_self_sqrt (by positivity))
  have hprod : S.comp S = ((1 + ε : ℝ) : ℂ) • I + (c : ℂ) • R + (c : ℂ) • R + R.comp R := by
    simp only [S, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, I, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
    rw [smul_add (c : ℂ), ← mul_smul (c : ℂ) (c : ℂ), hcc]
    abel
  have hlin : U + V + (c : ℂ) • R + (c : ℂ) • R = 0 := by
    have hcast : (c : ℂ) + (c : ℂ) = ((2 * Real.sqrt (1 + ε) : ℝ) : ℂ) := by
      exact_mod_cast (show c + c = 2 * Real.sqrt (1 + ε) from by dsimp [c]; ring)
    rw [add_assoc (U + V), ← add_smul (c : ℂ) (c : ℂ) R, hcast]
    exact hlinear
  refine sharpSandwich_normSq_of_squareSum (T := T) (S := S) (E := E) hε
    ((norm_add_le _ _).trans (add_le_add hU hV)) ?_ α β δ K
  rw [hT, hS, hprod]
  calc
    _ = ((1 + ε : ℝ) : ℂ) • I + E + (U + V + (c : ℂ) • R + (c : ℂ) • R) := by
      dsimp only [E]
      abel
    _ = _ := by rw [hlin, add_zero]

end QG.Scalar.Binding.PressureFillingWeylProduct
