import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Composition of Weyl kernels on the scaled Lebesgue `L²` space. -/

noncomputable section

open Filter FourierTransform Function MeasureTheory Set QG.ScalarModel
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingWeylComposition

open PressureFillingSemiclassical (Spatial kernelIntegrand kernelIntegrand_bound kernelOperator kernelOperator_inner)
open PressureFillingWeylProduct

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev μ : Measure Space3 := volume
private abbrev μ₂ : Measure (Space3 × Space3) := μ.prod μ

/-- Read a displacement kernel at an output point using the chosen `L²` representative. -/
def rowRead (k : Space3 × Space3 → ℂ) (u : Spatial) (x : Space3) : ℂ :=
  ∫ z, k (x,z) * u (x + z)

private theorem kernelInner_row {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z)
    (u v : Spatial) : Integrable (fun x => conj (rowRead k u x) * v x) ∧
      ⟪kernelOperator hk hg hkg u,v⟫_ℂ = ∫ x, conj (rowRead k u x) * v x := by
  have hi := (kernelIntegrand_bound hk hg hkg u v).1
  have hdecomp (x : Space3) : (∫ z, kernelIntegrand k u v (x,z) ∂μ) = conj (rowRead k u x) * v x := by
    unfold rowRead kernelIntegrand
    rw [← integral_conj, ← integral_mul_const]
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ hdecomp), ?_⟩
  rw [kernelOperator_inner, integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ hdecomp)

/-- The weak Schur operator agrees almost everywhere with its row integral.
The identity uses Lebesgue `L²` representatives and finite-set tests. -/
theorem kernelOperator_ae_rowRead {k : Space3 × Space3 → ℂ} (hk : Measurable k)
    {g : Space3 → ℝ} (hg : Integrable g) (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z) (u : Spatial) :
    (kernelOperator hk hg hkg u : Space3 → ℂ) =ᵐ[μ] rowRead k u := by
  let T := kernelOperator hk hg hkg
  have hIndicator (s : Set Space3) (hs : MeasurableSet s) (hsμ : μ s < (∞ : ℝ≥0∞)) :
      let v : Spatial := indicatorConstLp 2 hs hsμ.ne (1 : ℂ)
      (fun x => conj (rowRead k u x) * v x) =ᵐ[μ]
        s.indicator (fun x => conj (rowRead k u x)) := by
    let v : Spatial := indicatorConstLp 2 hs hsμ.ne (1 : ℂ)
    have hv : (v : Space3 → ℂ) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    change (fun x => conj (rowRead k u x) * v x) =ᵐ[μ] _
    filter_upwards [hv] with x hx
    by_cases hxS : x ∈ s <;> simp [hx, hxS]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hsμ => integrableOn_Lp_of_measure_ne_top (T u) (by norm_num) hsμ.ne) ?_ ?_
  · intro s hs hsμ
    let v : Spatial := indicatorConstLp 2 hs hsμ.ne (1 : ℂ)
    have hi := ((kernelInner_row hk hg hkg u v).1.congr (hIndicator s hs hsμ))
    rw [integrable_indicator_iff hs] at hi
    have hj : Integrable (fun x => conj (conj (rowRead k u x))) (μ.restrict s) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
    exact hj.congr (ae_of_all _ fun x => Complex.conj_conj (rowRead k u x))
  · intro s hs hsμ
    let v : Spatial := indicatorConstLp 2 hs hsμ.ne (1 : ℂ)
    have hw := (kernelInner_row hk hg hkg u v).2.trans (integral_congr_ae (hIndicator s hs hsμ))
    rw [integral_indicator hs, integral_conj, ← inner_conj_symm (T u) v, L2.inner_indicatorConstLp_one hs hsμ.ne] at hw
    exact (starRingEnd ℂ).injective hw

private theorem shiftedInput_memLp (u : Spatial) (x : Space3) :
    MemLp (fun z => u (x + z)) 2 μ :=
  (Lp.memLp u).comp_measurePreserving (measurePreserving_add_left μ x)

set_option maxHeartbeats 700000 in
private theorem shiftedInput_mul_integral_bound {h : Space3 → ℝ} (hh : MemLp h 2 μ)
    (u : Spatial) (x : Space3) : (∫ z, ‖h z‖ * ‖u (x + z)‖) ≤ lpNorm h 2 μ * ‖u‖ := by
  have hu := shiftedInput_memLp u x
  have hm := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := h) (g := fun z => ‖u (x + z)‖) (by simpa using hh) (by simpa using hu.norm)
  have he : eLpNorm (fun z => u (x + z)) 2 μ = eLpNorm u 2 μ :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) (measurePreserving_add_left μ x)
  have hnorm {F : Type} [NormedAddCommGroup F] (f : Space3 → F) (hf : MemLp f 2 μ) :
      lpNorm f 2 μ = (∫ z, ‖f z‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hr : lpNorm (fun z => u (x + z)) 2 μ = ‖u‖ := by
    simp only [← toReal_eLpNorm, he]
    rfl
  calc
    _ ≤ (∫ z, ‖h z‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫ z, ‖u (x + z)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hm
    _ = _ := congrArg₂ (· * ·) (hnorm h hh).symm ((hnorm (F := ℂ) (fun z => u (x + z)) hu).symm.trans hr)

/-- The integrated kernel in output and input-minus-output coordinates. -/
def composedKernel (k l : Space3 × Space3 → ℂ) (q : Space3 × Space3) : ℂ :=
  ∫ w, k (q.1,w) * l (q.1 + w,q.2 - w)

set_option maxHeartbeats 800000 in
private theorem rowRead_composition {k l : Space3 × Space3 → ℂ}
    (hk : Measurable k) (hl : Measurable l) {g h : Space3 → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hh₂ : MemLp h 2 μ)
    (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z) (hlh : ∀ x z, ‖l (x,z)‖ ≤ h z)
    (u : Spatial) (x : Space3) : rowRead k (kernelOperator hl hh hlh u) x = rowRead (composedKernel k l) u x := by
  let D : Space3 × Space3 → ℂ := fun q => k (x,q.1) * l (x + q.1,q.2) * u (x + q.1 + q.2)
  have harg : Measure.QuasiMeasurePreserving (fun q : Space3 × Space3 => x + q.1 + q.2) μ₂ μ := by
    have hx := (measurePreserving_add_left μ x).quasiMeasurePreserving.comp (quasiMeasurePreserving_add μ μ)
    simpa only [Function.comp_def, ← add_assoc] using hx
  have hkm : Measurable (fun q : Space3 × Space3 => k (x,q.1)) := hk.comp (measurable_const.prodMk measurable_fst)
  have hlm : Measurable (fun q : Space3 × Space3 => l (x + q.1,q.2)) :=
    hl.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hm : AEStronglyMeasurable D μ₂ :=
    (hkm.mul hlm).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving harg)
  let C : ℝ := lpNorm h 2 μ * ‖u‖
  have hrow (w : Space3) : Integrable (fun z => D (w,z)) ∧ (∫ z, ‖D (w,z)‖) ≤ g w * C := by
    let V : Space3 → ℝ := fun z => ‖h z‖ * ‖u (x + w + z)‖
    have hv : Integrable V := hh₂.norm.integrable_mul (shiftedInput_memLp u (x + w)).norm (p := 2) (q := 2)
    have hg₀ : 0 ≤ g w := (norm_nonneg _).trans (hkg x w)
    have hv₀ : ∀ z, ‖D (w,z)‖ ≤ g w * V z := by
      intro z
      simp only [D, V, norm_mul, mul_assoc]
      refine mul_le_mul (hkg x w) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity) hg₀
      exact (hlh (x + w) z).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
    have hlw : Measurable (fun z : Space3 => l (x + w,z)) := hl.comp (measurable_const.prodMk measurable_id)
    have hm' : AEStronglyMeasurable (fun z => D (w,z)) μ :=
      (hlw.aestronglyMeasurable.const_mul (k (x,w))).mul (shiftedInput_memLp u (x + w)).aestronglyMeasurable
    have hi := (hv.const_mul (g w)).mono' hm' (ae_of_all _ hv₀)
    refine ⟨hi, (integral_mono hi.norm (hv.const_mul (g w)) hv₀).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (shiftedInput_mul_integral_bound hh₂ u (x + w)) hg₀
  have hmajor (w : Space3) : ‖∫ z, ‖D (w,z)‖ ∂μ‖ ≤ g w * C := by
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hrow w).2
  have hD : Integrable D μ₂ := (integrable_prod_iff hm).2
    ⟨ae_of_all _ fun w => (hrow w).1, (hg.mul_const C).mono' hm.norm.integral_prod_right' (ae_of_all _ hmajor)⟩
  let e : (Space3 × Space3) ≃ᵐ (Space3 × Space3) := MeasurableEquiv.shearSubRight Space3
  have he : MeasurePreserving e μ₂ μ₂ := measurePreserving_prod_sub μ μ
  have hDe : Integrable (D ∘ e) μ₂ := he.integrable_comp_of_integrable hD
  calc
    _ = ∫ w, ∫ z, D (w,z) := by
      unfold rowRead
      apply integral_congr_ae
      filter_upwards [(measurePreserving_add_left μ x).quasiMeasurePreserving.ae
        (kernelOperator_ae_rowRead hl hh hlh u)] with w hw
      rw [hw, rowRead, ← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      change k (x,w) * (l (x + w,z) * u (x + w + z)) = _
      rw [← mul_assoc]
    _ = ∫ q, D q ∂μ₂ := (integral_prod D hD).symm
    _ = ∫ q, (D ∘ e) q ∂μ₂ := (he.integral_comp' D).symm
    _ = ∫ z, ∫ w, (D ∘ e) (w,z) := integral_prod_symm _ hDe
    _ = _ := by
      unfold rowRead composedKernel
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [← integral_mul_const]
      apply integral_congr_ae (ae_of_all _ fun w => ?_)
      change k (x,w) * l (x + w,z - w) * u (x + w + (z - w)) = _
      rw [show x + w + (z - w) = x + z by abel]

/-- Composition of two Schur operators through the literal displacement
kernel. The second envelope is also square integrable, which makes the
two intermediate integrals absolutely convergent at each output point. -/
theorem kernelOperator_comp_eq {k l : Space3 × Space3 → ℂ}
    (hk : Measurable k) (hl : Measurable l) {g h J : Space3 → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hh₂ : MemLp h 2 μ)
    (hkg : ∀ x z, ‖k (x,z)‖ ≤ g z) (hlh : ∀ x z, ‖l (x,z)‖ ≤ h z)
    (hm : Measurable (composedKernel k l)) (hJ : Integrable J)
    (hc : ∀ x z, ‖composedKernel k l (x,z)‖ ≤ J z) :
    (kernelOperator hk hg hkg).comp (kernelOperator hl hh hlh) = kernelOperator hm hJ hc := by
  ext u : 1
  apply Lp.ext
  filter_upwards [kernelOperator_ae_rowRead hk hg hkg (kernelOperator hl hh hlh u),
    kernelOperator_ae_rowRead hm hJ hc u] with x hx hy
  change kernelOperator hk hg hkg (kernelOperator hl hh hlh u) x = _
  rw [hx, hy]
  exact rowRead_composition hk hl hg hh hh₂ hkg hlh u x

private theorem inverseWeight_nonneg (n : ℕ) (z : Space3) : 0 ≤ inverseWeight n z := by
  unfold inverseWeight
  positivity

private theorem inverseWeight_continuous (n : ℕ) : Continuous (inverseWeight n) := by
  unfold inverseWeight
  exact ((continuous_const.add continuous_norm).pow n).inv₀
    (fun z => pow_ne_zero _ (by positivity : (1 + ‖z‖) ≠ 0))

private theorem fourthWeight_le_one (z : Space3) : inverseWeight 4 z ≤ 1 := by
  unfold inverseWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

private theorem fourthWeight_integrable : Integrable (inverseWeight 4) := by
  have h := integrable_one_add_norm (E := Space3) (μ := μ) (r := 4)
    (by norm_num [finrank_euclideanSpace])
  convert h using 1
  ext z
  rw [inverseWeight, Real.rpow_neg (by positivity)]
  congr 1
  exact (Real.rpow_natCast (1 + ‖z‖) 4).symm

private theorem fourthWeight_memLp : MemLp (inverseWeight 4) 2 μ := by
  have hmeas := fourthWeight_integrable.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 (fourthWeight_integrable.mono' (hmeas.pow 2) ?_)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (fourthWeight_le_one z) (inverseWeight_nonneg 4 z)

private theorem momentumKernel_measurable {f : Space3 → Space3 → ℂ} {A L : ℝ}
    (hf : FourierJet f A L) (K : ℝ) : Measurable (momentumKernel f K) := by
  have hm : Measurable (fun q : Space3 × Space3 =>
      (-q.2, (K / (2 * Real.pi))⁻¹ • (q.1 + (1 / 2 : ℝ) • q.2))) := by fun_prop
  exact hf.measurable.comp hm

private theorem momentumKernel_bound {f : Space3 → Space3 → ℂ} {A L : ℝ}
    (hf : FourierJet f A L) (K : ℝ) (p z : Space3) : ‖momentumKernel f K (p,z)‖ ≤ A * inverseWeight 4 z := by
  have h := hf.value (-z) ((K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • z))
  have h' : inverseWeight 5 (-z) ≤ inverseWeight 4 z := by
    simp only [inverseWeight, norm_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide))
  exact h.trans (mul_le_mul_of_nonneg_left h' hf.nonneg.1)

/-- Weyl momentum operator for any partially transformed symbol with a uniform Fourier jet. -/
def momentumOperator {f : Space3 → Space3 → ℂ} {A L : ℝ} (hf : FourierJet f A L) (K : ℝ) :
    Spatial →L[ℂ] Spatial :=
  kernelOperator (momentumKernel_measurable hf K) (fourthWeight_integrable.const_mul A) (momentumKernel_bound hf K)

theorem momentumOperator_inner {f : Space3 → Space3 → ℂ} {A L : ℝ}
    (hf : FourierJet f A L) (K : ℝ) (u v : Spatial) :
    ⟪momentumOperator hf K u,v⟫_ℂ = ∫ q, kernelIntegrand (momentumKernel f K) u v q ∂μ₂ :=
  kernelOperator_inner _ _ _ u v

private theorem momentumProduct_control {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) :
    Measurable (integratedProductKernel f g K) ∧
      ∀ p z, ‖integratedProductKernel f g K (p,z)‖ ≤ (A * B) * convolutionEnvelope z := by
  let F : (Space3 × Space3) × Space3 → ℂ := fun q => productIntegrand f g K q.1.1 q.1.2 q.2
  have h₁ : Measurable (fun q : (Space3 × Space3) × Space3 => (q.1.1,q.2)) := by fun_prop
  have h₂ : Measurable (fun q : (Space3 × Space3) × Space3 => (q.1.1 + q.2,q.1.2 - q.2)) := by fun_prop
  have hm : Measurable F :=
    ((momentumKernel_measurable hf K).comp h₁).mul ((momentumKernel_measurable hg K).comp h₂)
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, fun p z => ?_⟩
  let H : Space3 → ℝ := fun w => inverseWeight 4 w * inverseWeight 4 (w - z)
  have hH : Integrable H := by
    have hmeas : Continuous H := (inverseWeight_continuous 4).mul
      ((inverseWeight_continuous 4).comp (continuous_id.sub continuous_const))
    refine fourthWeight_integrable.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [show H w = _ from rfl, Real.norm_of_nonneg (mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_left (fourthWeight_le_one (w - z)) (inverseWeight_nonneg _ _)).trans_eq (mul_one _)
  have hb (w : Space3) : ‖productIntegrand f g K p z w‖ ≤ (A * B) * H w := by
    unfold productIntegrand
    dsimp only [H]
    rw [norm_mul, show inverseWeight 4 (w-z) = inverseWeight 4 (z-w) by simp [inverseWeight, norm_sub_rev]]
    exact (mul_le_mul (momentumKernel_bound hf K p w) (momentumKernel_bound hg K (p + w) (z - w))
      (norm_nonneg _) (mul_nonneg hf.nonneg.1 (inverseWeight_nonneg _ _))).trans_eq (by ring)
  unfold integratedProductKernel
  exact (norm_integral_le_of_norm_le (hH.const_mul (A * B)) (ae_of_all _ hb)).trans_eq (integral_const_mul _ _)

/-- The weak kernel of the momentum composition integrates through the
literal intermediate momentum `p+w`. -/
theorem momentumOperator_comp_inner {f g : Space3 → Space3 → ℂ} {A B L M : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (K : ℝ) (u v : Spatial) :
    ⟪(momentumOperator hf K).comp (momentumOperator hg K) u,v⟫_ℂ =
      ∫ q, kernelIntegrand (integratedProductKernel f g K) u v q ∂μ₂ := by
  have h := momentumProduct_control hf hg K
  unfold momentumOperator
  rw [kernelOperator_comp_eq (momentumKernel_measurable hf K) (momentumKernel_measurable hg K)
    (fourthWeight_integrable.const_mul A) (fourthWeight_integrable.const_mul B) (fourthWeight_memLp.const_mul B)
    (momentumKernel_bound hf K) (momentumKernel_bound hg K) h.1 (convolutionEnvelope_integral.1.const_mul (A * B)) h.2]
  exact kernelOperator_inner _ _ _ u v

private def phase (t : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * t) * Complex.I)

private theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) {c : ℝ} (hc : 0 ≤ c) (b : Space3) :
    (∫ x, f (c • x + b)) = (c ^ 3)⁻¹ • ∫ x, f x := by
  rw [show (∫ x, f (c • x + b)) = (c ^ Module.finrank ℝ Space3)⁻¹ • ∫ x, f (x + b) from
      μ.integral_comp_smul_of_nonneg (fun x => f (x + b)) c (hR := hc),
    integral_add_right_eq_self, show Module.finrank ℝ Space3 = 3 by norm_num [finrank_euclideanSpace]]

private theorem integrable_affine {F : Type*} [NormedAddCommGroup F] {f : Space3 → F}
    (hf : Integrable f) {c : ℝ} (hc : c ≠ 0) (b : Space3) : Integrable (fun x => f (c • x + b)) := by
  exact (integrable_comp_smul_iff μ (fun y => f (y + b)) hc).2
    ((measurePreserving_add_right μ b).integrable_comp_of_integrable hf)

private theorem symbolMajorant {a : Space3 × Space3 → ℂ} (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ P Q : Space3 → ℝ, Integrable P ∧ Integrable Q ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, P x ≤ 1) ∧ (∀ ξ, 0 ≤ Q ξ) ∧
      ∀ x ξ, ‖a (x,ξ)‖ ≤ P x * Q ξ := by
  let X := Prod.fst '' tsupport a
  let Ξ := Prod.snd '' tsupport a
  have hX : IsCompact X := hc.image continuous_fst
  have hΞ : IsCompact Ξ := hc.image continuous_snd
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  let P : Space3 → ℝ := X.indicator fun _ => 1
  let Q : Space3 → ℝ := Ξ.indicator fun _ => max C 0
  refine ⟨P, Q, ?_, ?_, fun x => indicator_nonneg (fun _ _ => zero_le_one) x, ?_,
    fun ξ => indicator_nonneg (fun _ _ => le_max_right _ _) ξ, ?_⟩
  · exact (integrable_indicator_iff hX.isClosed.measurableSet).2 (integrableOn_const hX.measure_lt_top.ne)
  · exact (integrable_indicator_iff hΞ.isClosed.measurableSet).2 (integrableOn_const hΞ.measure_lt_top.ne)
  · intro x
    by_cases hx : x ∈ X <;> simp [P, hx]
  · intro x ξ
    by_cases hx : (x,ξ) ∈ tsupport a
    · have hxX : x ∈ X := ⟨(x,ξ), hx, rfl⟩
      have hξΞ : ξ ∈ Ξ := ⟨(x,ξ), hx, rfl⟩
      simpa only [P, Q, indicator_of_mem hxX, indicator_of_mem hξΞ, one_mul] using
        (hC (x,ξ) hx).trans (le_max_left C 0)
    · rw [show a (x,ξ) = 0 from image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
        (indicator_nonneg (fun _ _ => le_max_right _ _) ξ)

private def positionAmplitude (a : Space3 × Space3 → ℂ) (u : Space3 → ℂ) (R : ℝ)
    (x ξ y : Space3) : ℂ :=
  phase (R * ⟪ξ,y - x⟫_ℝ) * a ((1 / 2 : ℝ) • (x + y), ξ) * u y

private def positionRead (a : Space3 × Space3 → ℂ) (u : Space3 → ℂ) (R : ℝ) (x : Space3) : ℂ :=
  R ^ 3 • ∫ q : Space3 × Space3, positionAmplitude a u R x q.1 q.2 ∂μ₂

private theorem positionAmplitude_bound {a : Space3 × Space3 → ℂ} {P Q : Space3 → ℝ}
    (hPQ : ∀ x ξ, ‖a (x,ξ)‖ ≤ P x * Q ξ) (u : Space3 → ℂ) (R : ℝ) (x ξ y : Space3) :
    ‖positionAmplitude a u R x ξ y‖ ≤ P ((1 / 2 : ℝ) • (x + y)) * Q ξ * ‖u y‖ := by
  simp only [positionAmplitude, norm_mul, phase_norm, one_mul]
  exact mul_le_mul_of_nonneg_right (hPQ _ _) (norm_nonneg _)

private theorem positionAmplitude_integrable_right {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    {u : Space3 → ℂ} (hu : Integrable u) {P Q : Space3 → ℝ}
    (hQ : Integrable Q) (hP₁ : ∀ x, P x ≤ 1) (hQ₀ : ∀ ξ, 0 ≤ Q ξ)
    (hPQ : ∀ x ξ, ‖a (x,ξ)‖ ≤ P x * Q ξ) (R : ℝ) (x : Space3) :
    Integrable (fun q : Space3 × Space3 => positionAmplitude a u R x q.1 q.2) μ₂ := by
  have h : Continuous (fun q : Space3 × Space3 =>
      phase (R * ⟪q.1,q.2 - x⟫_ℝ) * a ((1 / 2 : ℝ) • (x + q.2), q.1)) := by
    refine (phase_continuous.comp ?_).mul (ha.comp ?_) <;> fun_prop
  refine (hQ.mul_prod hu.norm).mono' (h.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd)
    (ae_of_all _ fun q => (positionAmplitude_bound hPQ u R x q.1 q.2).trans ?_)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hP₁ _) (hQ₀ _)).trans_eq (one_mul _))
    (norm_nonneg _)

private theorem positionRead_eq_integral {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) {u : Space3 → ℂ} (hu : Integrable u) (R : ℝ) (x : Space3) :
    positionRead a u R x = ∫ z, PressureFillingSemiclassical.weylKernel a (2 * Real.pi * R) (x,z) * u (x + z) := by
  obtain ⟨P, Q, _, hQ, _, hP₁, hQ₀, hPQ⟩ := symbolMajorant ha hc
  have hi := positionAmplitude_integrable_right ha hu hQ hP₁ hQ₀ hPQ R x
  unfold positionRead
  rw [integral_prod_symm _ hi, ← integral_smul]
  rw [← integral_add_left_eq_self (fun y => R ^ 3 • ∫ ξ, positionAmplitude a u R x ξ y) x]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [positionAmplitude, add_sub_cancel_left, integral_mul_const,
    PressureFillingSemiclassical.weylKernel]
  have hR : 2 * (Real.pi * R) / (2 * Real.pi) = R := by field_simp [Real.pi_ne_zero]
  simp only [Complex.real_smul, mul_assoc, hR]
  congr 2
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change phase (R * ⟪ξ,z⟫_ℝ) * a ((1 / 2 : ℝ) • (x + (x + z)), ξ) =
    Complex.exp (↑(-(2 * (Real.pi * R)) * ⟪ξ,z⟫_ℝ) * Complex.I) * a (x + (1 / 2 : ℝ) • z, ξ)
  rw [show (1 / 2 : ℝ) • (x + (x + z)) = x + (1 / 2 : ℝ) • z by module]
  unfold phase
  congr 3
  ring

private def fourierAmplitude (a : Space3 × Space3 → ℂ) (u : Space3 → ℂ) (R : ℝ) (p : Space3)
    (q : Space3 × (Space3 × Space3)) : ℂ :=
  phase ⟪q.1,p⟫_ℝ * positionAmplitude a u R q.1 q.2.1 q.2.2

set_option maxHeartbeats 700000 in
private theorem fourierAmplitude_integrable {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) {u : Space3 → ℂ} (hu : Integrable u) (R : ℝ) (p : Space3) :
    Integrable (fourierAmplitude a u R p) (μ.prod μ₂) := by
  obtain ⟨P, Q, hP, hQ, _, _, _, hPQ⟩ := symbolMajorant ha hc
  let C : ℝ := 8 * ∫ X, P X
  have hM : Continuous (fun q : Space3 × (Space3 × Space3) =>
      phase ⟪q.1,p⟫_ℝ * (phase (R * ⟪q.2.1,q.2.2 - q.1⟫_ℝ) * a ((1 / 2 : ℝ) • (q.1 + q.2.2), q.2.1))) := by
    refine (phase_continuous.comp ?_).mul ((phase_continuous.comp ?_).mul (ha.comp ?_)) <;> fun_prop
  have hu₂ : AEStronglyMeasurable (fun q : Space3 × Space3 => u q.2) μ₂ := hu.aestronglyMeasurable.comp_snd
  have hu₃ : AEStronglyMeasurable (fun q : Space3 × (Space3 × Space3) => u q.2.2) (μ.prod μ₂) := hu₂.comp_snd
  have hm : AEStronglyMeasurable (fourierAmplitude a u R p) (μ.prod μ₂) := by
    refine (hM.aestronglyMeasurable.mul hu₃).congr (ae_of_all _ fun q => ?_)
    change (phase ⟪q.1,p⟫_ℝ * (phase (R * ⟪q.2.1,q.2.2 - q.1⟫_ℝ) *
      a ((1 / 2 : ℝ) • (q.1 + q.2.2), q.2.1))) * u q.2.2 = fourierAmplitude a u R p q
    simp only [fourierAmplitude, positionAmplitude, mul_assoc]
  have hrow (q : Space3 × Space3) :
      Integrable (fun x => fourierAmplitude a u R p (x,q)) ∧
      (∫ x, ‖fourierAmplitude a u R p (x,q)‖) ≤ (Q q.1 * ‖u q.2‖) * C := by
    let H : Space3 → ℝ := fun x => P ((1 / 2 : ℝ) • (x + q.2)) * (Q q.1 * ‖u q.2‖)
    have hPaff : Integrable (fun x => P ((1 / 2 : ℝ) • (x + q.2))) := by
      simpa only [smul_add] using integrable_affine hP (c := (1 / 2 : ℝ)) (by norm_num) ((1 / 2 : ℝ) • q.2)
    have hH : Integrable H := hPaff.mul_const _
    have hcont : Continuous (fun x : Space3 =>
        phase ⟪x,p⟫_ℝ * (phase (R * ⟪q.1,q.2 - x⟫_ℝ) * a ((1 / 2 : ℝ) • (x + q.2), q.1)) * u q.2) := by
      refine ((phase_continuous.comp ?_).mul ((phase_continuous.comp ?_).mul (ha.comp ?_))).mul
        continuous_const <;> fun_prop
    have hm' : AEStronglyMeasurable (fun x => fourierAmplitude a u R p (x,q)) μ := by
      simpa only [fourierAmplitude, positionAmplitude, mul_assoc] using hcont.aestronglyMeasurable
    have hdom (x : Space3) : ‖fourierAmplitude a u R p (x,q)‖ ≤ H x := by
      simpa only [fourierAmplitude, norm_mul, phase_norm, one_mul, H, mul_assoc] using
        positionAmplitude_bound hPQ u R x q.1 q.2
    have hi := hH.mono' hm' (ae_of_all _ hdom)
    refine ⟨hi, (integral_mono hi.norm hH hdom).trans_eq ?_⟩
    have hscale : (∫ x, P ((1 / 2 : ℝ) • (x + q.2))) = C := by
      rw [integral_add_right_eq_self (fun X => P ((1 / 2 : ℝ) • X)) q.2,
        μ.integral_comp_smul_of_nonneg P (1 / 2 : ℝ) (hR := by norm_num)]
      norm_num [C, finrank_euclideanSpace, smul_eq_mul]
    change (∫ x, P ((1 / 2 : ℝ) • (x + q.2)) * (Q q.1 * ‖u q.2‖)) = _
    rw [integral_mul_const, hscale, mul_comm]
  have houter : Integrable (fun q : Space3 × Space3 => ∫ x, ‖fourierAmplitude a u R p (x,q)‖) μ₂ := by
    refine ((hQ.mul_prod hu.norm).mul_const C).mono' hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hrow q).2
  exact (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun q => (hrow q).1, houter⟩

private theorem positionRead_integrable {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) {u : Space3 → ℂ} (hu : Integrable u) (R : ℝ) :
    Integrable (positionRead a u R) := by
  have hi : Integrable (fun x => ∫ q : Space3 × Space3, positionAmplitude a u R x q.1 q.2 ∂μ₂) := by
    simpa only [fourierAmplitude, inner_zero_right, phase, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul] using (fourierAmplitude_integrable ha hc hu R 0).integral_prod_left
  exact Integrable.smul (R ^ 3) hi

private theorem fourierAmplitude_integral_left (a : Space3 × Space3 → ℂ) (u : Space3 → ℂ)
    (R : ℝ) (p ξ y : Space3) :
    (∫ x, fourierAmplitude a u R p (x,(ξ,y))) =
      (8 : ℝ) • (positionFourier a ((2 : ℝ) • p - (2 * R) • ξ) ξ *
        (phase ⟪y,(2 * R) • ξ - p⟫_ℝ * u y)) := by
  let T := (2 : ℝ) • p - (2 * R) • ξ
  let s := (2 * R) • ξ - p
  let b : Space3 → ℂ := fun X => phase ⟪X,T⟫_ℝ * a (X,ξ)
  have hphase (x : Space3) : ⟪x,p⟫_ℝ + R * ⟪ξ,y - x⟫_ℝ =
      ⟪(1 / 2 : ℝ) • (x + y), T⟫_ℝ + ⟪y,s⟫_ℝ := by
    simp only [T, s, real_inner_smul_left, inner_add_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm ξ x, real_inner_comm ξ y]
    ring
  have hb : (∫ X, b X) = positionFourier a T ξ := by
    rw [positionFourier, Real.fourier_eq']
    rfl
  calc
    (∫ x, fourierAmplitude a u R p (x,(ξ,y))) =
        ∫ x, b ((1 / 2 : ℝ) • (x + y)) * (phase ⟪y,s⟫_ℝ * u y) := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [fourierAmplitude, positionAmplitude, b]
      rw [← mul_assoc, ← mul_assoc, ← phase_add, hphase, phase_add]
      ring
    _ = (8 : ℝ) • (positionFourier a T ξ * (phase ⟪y,s⟫_ℝ * u y)) := by
      rw [integral_mul_const, integral_add_right_eq_self (fun X => b ((1 / 2 : ℝ) • X)) y,
        μ.integral_comp_smul_of_nonneg b (1 / 2 : ℝ) (hR := by norm_num), hb]
      norm_num [finrank_euclideanSpace, Complex.real_smul, mul_assoc]

set_option maxHeartbeats 900000 in
private theorem fourier_positionRead {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) {u : Space3 → ℂ} (hu : Integrable u) {R : ℝ} (hR : 0 < R) (p : Space3) :
    𝓕 (positionRead a u R) p = ∫ z, momentumKernel (positionFourier a) (2 * Real.pi * R) (p,z) * 𝓕 u (p + z) := by
  let F := fourierAmplitude a u R p
  have hF : Integrable F (μ.prod μ₂) := fourierAmplitude_integrable ha hc hu R p
  let J : Space3 → ℂ := fun z => positionFourier a (-z) (R⁻¹ • (p + (1 / 2 : ℝ) • z)) * 𝓕 u (p + z)
  have hJ (ξ : Space3) : J ((2 * R) • ξ + -(2 : ℝ) • p) =
      positionFourier a ((2 : ℝ) • p - (2 * R) • ξ) ξ * 𝓕 u ((2 * R) • ξ - p) := by
    have hd : -((2 * R) • ξ + -(2 : ℝ) • p) = (2 : ℝ) • p - (2 * R) • ξ := by module
    have hm : p + (1 / 2 : ℝ) • ((2 * R) • ξ + -(2 : ℝ) • p) = R • ξ := by module
    have hi : p + ((2 * R) • ξ + -(2 : ℝ) • p) = (2 * R) • ξ - p := by module
    simp only [J, hd, hm, hi, inv_smul_smul₀ hR.ne']
  have hphase (x : Space3) :
      phase ⟪x,p⟫_ℝ * positionRead a u R x = R ^ 3 • ∫ q : Space3 × Space3, F (x,q) ∂μ₂ := by
    change phase ⟪x,p⟫_ℝ * (R ^ 3 • ∫ q : Space3 × Space3, positionAmplitude a u R x q.1 q.2 ∂μ₂) =
      R ^ 3 • ∫ q : Space3 × Space3, phase ⟪x,p⟫_ℝ * positionAmplitude a u R x q.1 q.2 ∂μ₂
    rw [integral_const_mul]
    simp only [Complex.real_smul]
    ring
  calc
    𝓕 (positionRead a u R) p = ∫ x, phase ⟪x,p⟫_ℝ * positionRead a u R x := by
      rw [Real.fourier_eq']
      rfl
    _ = R ^ 3 • ∫ x, ∫ q : Space3 × Space3, F (x,q) ∂μ₂ := by
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ hphase)
    _ = R ^ 3 • ∫ q : Space3 × Space3, (∫ x : Space3, F (x,q) ∂μ) ∂μ₂ := by
      rw [← integral_prod F hF, integral_prod_symm F hF]
    _ = R ^ 3 • ∫ ξ, ∫ y, (8 : ℝ) • (positionFourier a ((2 : ℝ) • p - (2 * R) • ξ) ξ *
        (phase ⟪y,(2 * R) • ξ - p⟫_ℝ * u y)) := by
      rw [integral_prod _ hF.integral_prod_right]
      congr 1
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      exact integral_congr_ae (ae_of_all _ fun y => fourierAmplitude_integral_left a u R p ξ y)
    _ = R ^ 3 • ((8 : ℝ) • ∫ ξ, J ((2 * R) • ξ + -(2 : ℝ) • p)) := by
      congr 1
      rw [← integral_smul]
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      rw [integral_smul, hJ, integral_const_mul, Real.fourier_eq']
      rfl
    _ = ∫ z, J z := by
      rw [integral_affine J (show 0 ≤ 2 * R by positivity), smul_smul, smul_smul]
      have hscale : R ^ 3 * 8 * ((2 * R) ^ 3)⁻¹ = 1 := by field_simp [hR.ne']; ring
      rw [hscale, one_smul]
    _ = _ := by
      have hscale : 2 * Real.pi * R / (2 * Real.pi) = R := by field_simp [Real.pi_ne_zero]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      change J z = positionFourier a (-z) ((2 * Real.pi * R / (2 * Real.pi))⁻¹ •
        (p + (1 / 2 : ℝ) • z)) * 𝓕 u (p + z)
      rw [hscale]

private theorem integral_fourier_sesq {f g : Space3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p, conj (𝓕 f p) * g p) = ∫ x, conj (f x) * 𝓕⁻ g x := by
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ
    exact real_inner_comm _ _
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := ℂ))
    (L := innerₗ Space3) Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip] at h
  change (∫ p, ⟪𝓕 f p,g p⟫_ℂ) = ∫ x, ⟪f x,𝓕⁻ g x⟫_ℂ at h
  simpa only [RCLike.inner_apply'] using h

private theorem weylPosition_control {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) :
    ∃ H : Space3 → ℝ, Integrable H ∧ ∀ x z, ‖PressureFillingSemiclassical.weylKernel a K (x,z)‖ ≤ H z := by
  obtain ⟨r, hr⟩ := (hc.image continuous_snd).isBounded.subset_closedBall (0 : Space3)
  have hf (x ξ : Space3) (h : a (x,ξ) ≠ 0) : ‖ξ‖ ≤ r := by
    have hξ := hr (show ξ ∈ Prod.snd '' tsupport a from ⟨(x,ξ), subset_closure h, rfl⟩)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hξ
  obtain ⟨C, _, hbound⟩ := PressureFillingSemiclassical.symbol_fourier_decay ha hc hf 4
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let H : Space3 → ℝ := fun z => (R ^ 3 * C) * inverseWeight 4 (R • z)
  have hH : Integrable H := by
    simpa only [add_zero] using integrable_affine (fourthWeight_integrable.const_mul (R ^ 3 * C)) hR.ne' 0
  have hker (x z : Space3) : ‖PressureFillingSemiclassical.weylKernel a K (x,z)‖ ≤ H z := by
    rw [PressureFillingSemiclassical.weylKernel_fourier, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _)]
    exact (mul_le_mul_of_nonneg_left (hbound (x + (1 / 2 : ℝ) • z) (R • z)) (pow_nonneg hR.le _)).trans_eq
      (by simp only [H, inverseWeight, mul_assoc])
  exact ⟨H, hH, hker⟩

private theorem weylPosition_ae_rowRead {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) {T : Spatial →L[ℂ] Spatial}
    (hT : ∀ u v : Spatial, ⟪T u,v⟫_ℂ =
      ∫ q, kernelIntegrand (PressureFillingSemiclassical.weylKernel a K) u v q ∂μ₂) (u : Spatial) :
    (T u : Space3 → ℂ) =ᵐ[μ] rowRead (PressureFillingSemiclassical.weylKernel a K) u := by
  obtain ⟨H, hH, hker⟩ := weylPosition_control ha hc hK
  have hm := PressureFillingSemiclassical.weylKernel_measurable ha.continuous K
  have he : T = kernelOperator hm hH hker := by
    ext w : 1
    apply ext_inner_right ℂ
    intro v
    rw [hT, kernelOperator_inner]
  rw [he]
  exact kernelOperator_ae_rowRead hm hH hker u

set_option maxHeartbeats 1100000 in
/-- The checked position Weyl weak kernel is conjugated by the actual
unitary Lebesgue Fourier transform to the cycle-coordinate momentum kernel. -/
theorem weylFourier_intertwines {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {A L : ℝ} (hjet : FourierJet (positionFourier a) A L)
    {K : ℝ} (hK : 0 < K) {T : Spatial →L[ℂ] Spatial}
    (hT : ∀ u v : Spatial, ⟪T u,v⟫_ℂ =
      ∫ q, kernelIntegrand (PressureFillingSemiclassical.weylKernel a K) u v q ∂μ₂) (u : Spatial) :
    (𝓕 (T u) : Spatial) = momentumOperator hjet K (𝓕 u) := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  let M := momentumOperator hjet K
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  have hK' : 2 * Real.pi * R = K := by dsimp [R]; field_simp [Real.pi_ne_zero]
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := Space3) ℂ 2 μ) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  change F (T u) = M (F u)
  refine hd.induction_on (p := fun w => F (T w) = M (F w)) u
    (isClosed_eq (F.continuous.comp T.continuous) (M.continuous.comp F.continuous)) ?_
  intro s
  let U : Spatial := s.toLp 2 μ
  change F (T U) = M (F U)
  have hU : F U = (𝓕 s).toLp 2 μ := SchwartzMap.toLp_fourier_eq s
  have hrowT : (T U : Space3 → ℂ) =ᵐ[μ] positionRead a s R := by
    refine (weylPosition_ae_rowRead ha hc hK hT U).trans (ae_of_all _ fun x => ?_)
    rw [positionRead_eq_integral ha.continuous hc s.integrable, hK']
    apply integral_congr_ae
    filter_upwards [(measurePreserving_add_left μ x).quasiMeasurePreserving.ae (s.coeFn_toLp 2 μ)] with z hz
    change PressureFillingSemiclassical.weylKernel a K (x,z) * U (x + z) =
      PressureFillingSemiclassical.weylKernel a K (x,z) * s (x + z)
    rw [hz]
  have hrowM : (M (F U) : Space3 → ℂ) =ᵐ[μ] 𝓕 (positionRead a s R) := by
    have hrow : (M (F U) : Space3 → ℂ) =ᵐ[μ] rowRead (momentumKernel (positionFourier a) K) (F U) :=
      kernelOperator_ae_rowRead (momentumKernel_measurable hjet K) (fourthWeight_integrable.const_mul A)
        (momentumKernel_bound hjet K) (F U)
    refine hrow.trans (ae_of_all _ fun p => ?_)
    rw [fourier_positionRead ha.continuous hc s.integrable hR p, hK']
    have hs : (F U : Space3 → ℂ) =ᵐ[μ] 𝓕 (s : Space3 → ℂ) := by
      rw [hU, ← SchwartzMap.fourier_coe]
      exact (𝓕 s).coeFn_toLp 2 μ
    apply integral_congr_ae
    filter_upwards [(measurePreserving_add_left μ p).quasiMeasurePreserving.ae hs] with z hz
    change momentumKernel (positionFourier a) K (p,z) * F U (p + z) =
      momentumKernel (positionFourier a) K (p,z) * 𝓕 (s : Space3 → ℂ) (p + z)
    rw [hz]
  apply ext_inner_right ℂ
  intro v
  refine hd.induction_on (p := fun w => ⟪F (T U),w⟫_ℂ = ⟪M (F U),w⟫_ℂ) v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro t
  let V : Spatial := t.toLp 2 μ
  change ⟪F (T U),V⟫_ℂ = ⟪M (F U),V⟫_ℂ
  have hV : F.symm V = (𝓕⁻ t).toLp 2 μ := SchwartzMap.toLp_fourierInv_eq t
  calc
    _ = ∫ x, conj (positionRead a s R x) * (𝓕⁻ (t : Space3 → ℂ)) x := by
      rw [F.inner_map_eq_flip, hV, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrowT, (𝓕⁻ t).coeFn_toLp 2 μ] with x hx ht
      rw [RCLike.inner_apply', hx, ht, SchwartzMap.fourierInv_coe]
    _ = ∫ p, conj (𝓕 (positionRead a s R) p) * t p :=
      (integral_fourier_sesq (positionRead_integrable ha.continuous hc s.integrable R) t.integrable).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrowM, t.coeFn_toLp 2 μ] with p hp ht
      rw [RCLike.inner_apply', hp, ht]

/-- The weak operator relation for the exact position Weyl kernel. -/
def HasPositionWeylKernel (a : Space3 × Space3 → ℂ) (K : ℝ) (T : Spatial →L[ℂ] Spatial) : Prop :=
  ∀ u v : Spatial, ⟪T u,v⟫_ℂ = ∫ q, kernelIntegrand (PressureFillingSemiclassical.weylKernel a K) u v q ∂μ₂

theorem weylPosition_kernel_exists {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {K : ℝ} (hK : 0 < K) :
    ∃ T : Spatial →L[ℂ] Spatial, HasPositionWeylKernel a K T := by
  obtain ⟨H, hH, hb⟩ := weylPosition_control ha hc hK
  let hm := PressureFillingSemiclassical.weylKernel_measurable ha.continuous K
  exact ⟨kernelOperator hm hH hb, kernelOperator_inner hm hH hb⟩

private theorem kernelIntegrand_sub (k l : Space3 × Space3 → ℂ) (u v : Spatial) :
    kernelIntegrand (k - l) u v = kernelIntegrand k u v - kernelIntegrand l u v := by
  ext q
  simp only [kernelIntegrand, Pi.sub_apply, sub_mul, map_sub]

set_option maxHeartbeats 800000 in
/-- First-order composition estimate on the exact position Weyl operators.
The constant depends on the fixed compact smooth symbols and is uniform
over all positive semiclassical scales and all Lebesgue `L²` inputs. -/
theorem weylPosition_product_norm {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T S U : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasPositionWeylKernel b K S →
      HasPositionWeylKernel (a * b) K U → ‖T.comp S - U‖ ≤ C / K := by
  obtain ⟨A, B, L, M, hja, hjb, herror⟩ := smoothMomentumProduct_remainder ha hca hb hcb
  have hab : ContDiff ℝ ∞ (a * b) := ha.mul hb
  have hcab : HasCompactSupport (a * b) := hca.mul_right
  obtain ⟨D, N, hjab⟩ := positionFourier_jet hab hcab
  let C := Real.pi * (L * B + A * M) * (∫ w, inverseWeight 4 w) ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg Real.pi_pos.le (add_nonneg (mul_nonneg hja.nonneg.2 hjb.nonneg.1)
      (mul_nonneg hja.nonneg.1 hjb.nonneg.2))) (sq_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro K hK T S U hT hS hU
  obtain ⟨E, hE, hread⟩ := herror K hK
  have hm := momentumProduct_control hja hjb K
  have hmomentum : (momentumOperator hja K).comp (momentumOperator hjb K) - momentumOperator hjab K = E := by
    ext w : 1
    apply ext_inner_right ℂ
    intro v
    have hI := (kernelIntegrand_bound hm.1 (convolutionEnvelope_integral.1.const_mul (A * B)) hm.2 w v).1
    have hJ := (kernelIntegrand_bound (momentumKernel_measurable hjab K) (fourthWeight_integrable.const_mul D)
      (momentumKernel_bound hjab K) w v).1
    rw [sub_apply, inner_sub_left, momentumOperator_comp_inner, momentumOperator_inner, hread,
      kernelIntegrand_sub]
    exact (integral_sub hI hJ).symm
  have hEC : ‖E‖ ≤ C / K := hE.trans_eq (by dsimp only [C]; ring)
  refine (T.comp S - U).opNorm_le_bound (div_nonneg hC hK.le) fun w => ?_
  have he : (𝓕 ((T.comp S - U) w) : Spatial) = E (𝓕 w) := by
    change (Lp.fourierTransformₗᵢ Space3 ℂ) ((T.comp S - U) w) = _
    rw [sub_apply, map_sub, ContinuousLinearMap.comp_apply]
    change (𝓕 (T (S w)) : Spatial) - (𝓕 (U w) : Spatial) = _
    rw [weylFourier_intertwines ha hca hja hK hT,
      weylFourier_intertwines hb hcb hjb hK hS, weylFourier_intertwines hab hcab hjab hK hU]
    rw [← hmomentum, sub_apply, ContinuousLinearMap.comp_apply]
  calc
    ‖(T.comp S - U) w‖ = ‖(𝓕 ((T.comp S - U) w) : Spatial)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖E (𝓕 w)‖ := congrArg norm he
    _ ≤ C / K * ‖𝓕 w‖ := E.le_of_opNorm_le hEC _
    _ = _ := by rw [Lp.norm_fourier_eq]

private theorem frequencySlice_compact {a : Space3 × Space3 → ℂ} (hc : HasCompactSupport a) (x : Space3) :
    HasCompactSupport (fun ξ => a (x,ξ)) := by
  let Ξ := Prod.snd '' tsupport a
  have hΞ : IsCompact Ξ := hc.image continuous_snd
  exact hΞ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun ξ hξ => ⟨(x,ξ), subset_closure hξ, rfl⟩) hΞ.isClosed)

private theorem weylSlice_integrable {a : Space3 × Space3 → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) (K : ℝ) (x z : Space3) :
    Integrable (fun ξ : Space3 => Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I) * a (x,ξ)) := by
  have h : Continuous (fun ξ : Space3 => Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I) * a (x,ξ)) := by
    refine (show Continuous (fun ξ : Space3 => Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I)) by fun_prop).mul
      (ha.comp (continuous_const.prodMk continuous_id))
  refine h.integrable_of_hasCompactSupport ((frequencySlice_compact hc x).mono ?_)
  intro ξ hξ
  by_contra hn
  exact hξ (by simp only [notMem_support.mp hn, mul_zero])

private theorem weylKernel_cancel {a b r : Space3 × Space3 → ℂ}
    (ha : Continuous a) (hca : HasCompactSupport a) (hb : Continuous b) (hcb : HasCompactSupport b)
    (hr : Continuous r) (hcr : HasCompactSupport r) (c K : ℝ) (h : ∀ q, a q + b q + (c : ℂ) * r q = 0)
    (q : Space3 × Space3) : PressureFillingSemiclassical.weylKernel a K q +
      PressureFillingSemiclassical.weylKernel b K q + (c : ℂ) * PressureFillingSemiclassical.weylKernel r K q = 0 := by
  let X := q.1 + (1 / 2 : ℝ) • q.2
  let E : Space3 → ℂ := fun ξ => Complex.exp (↑(-K * ⟪ξ,q.2⟫_ℝ) * Complex.I)
  let A : Space3 → ℂ := fun ξ => E ξ * a (X,ξ)
  let B : Space3 → ℂ := fun ξ => E ξ * b (X,ξ)
  let D : Space3 → ℂ := fun ξ => E ξ * r (X,ξ)
  have hA : Integrable A := weylSlice_integrable ha hca K X q.2
  have hB : Integrable B := weylSlice_integrable hb hcb K X q.2
  have hD : Integrable D := weylSlice_integrable hr hcr K X q.2
  have h0 (ξ : Space3) : A ξ + B ξ + (c : ℂ) * D ξ = 0 := by
    calc
      _ = E ξ * (a (X,ξ) + b (X,ξ) + (c : ℂ) * r (X,ξ)) := by dsimp only [A, B, D]; ring
      _ = _ := by rw [h, mul_zero]
  have hI : (∫ ξ, A ξ) + (∫ ξ, B ξ) + (c : ℂ) * (∫ ξ, D ξ) = 0 := by
    have hAB : Integrable (fun ξ => A ξ + B ξ) := hA.add hB
    rw [← integral_add hA hB, ← integral_const_mul, ← integral_add hAB (hD.const_mul (c : ℂ))]
    simp only [h0, integral_zero]
  change (K / (2 * Real.pi)) ^ 3 • (∫ ξ, A ξ) + (K / (2 * Real.pi)) ^ 3 • (∫ ξ, B ξ) +
    (c : ℂ) * ((K / (2 * Real.pi)) ^ 3 • (∫ ξ, D ξ)) = 0
  simp only [Complex.real_smul]
  calc
    _ = (((K / (2 * Real.pi)) ^ 3 : ℝ) : ℂ) * ((∫ ξ, A ξ) + (∫ ξ, B ξ) + (c : ℂ) * (∫ ξ, D ξ)) := by ring
    _ = _ := by rw [hI, mul_zero]

set_option maxHeartbeats 800000 in
/-- A real scalar linear identity of compact smooth symbols is preserved
by their exact position Weyl operators. -/
theorem weylPosition_linear_cancel {a b r : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hr : ContDiff ℝ ∞ r) (hcr : HasCompactSupport r) {c K : ℝ} (hK : 0 < K)
    (h : ∀ q, a q + b q + (c : ℂ) * r q = 0) {U V R : Spatial →L[ℂ] Spatial}
    (hU : HasPositionWeylKernel a K U) (hV : HasPositionWeylKernel b K V) (hR : HasPositionWeylKernel r K R) :
    U + V + (c : ℂ) • R = 0 := by
  obtain ⟨G, hG, hAG⟩ := weylPosition_control ha hca hK
  obtain ⟨H, hH, hBH⟩ := weylPosition_control hb hcb hK
  obtain ⟨J, hJ, hRJ⟩ := weylPosition_control hr hcr hK
  unfold HasPositionWeylKernel at hU hV hR
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  let A := kernelIntegrand (PressureFillingSemiclassical.weylKernel a K) u v
  let B := kernelIntegrand (PressureFillingSemiclassical.weylKernel b K) u v
  let D := kernelIntegrand (PressureFillingSemiclassical.weylKernel r K) u v
  have hA : Integrable A μ₂ :=
    (kernelIntegrand_bound (PressureFillingSemiclassical.weylKernel_measurable ha.continuous K) hG hAG u v).1
  have hB : Integrable B μ₂ :=
    (kernelIntegrand_bound (PressureFillingSemiclassical.weylKernel_measurable hb.continuous K) hH hBH u v).1
  have hD : Integrable D μ₂ :=
    (kernelIntegrand_bound (PressureFillingSemiclassical.weylKernel_measurable hr.continuous K) hJ hRJ u v).1
  have h0 (q : Space3 × Space3) : A q + B q + (c : ℂ) * D q = 0 := by
    have he := congrArg (fun k : ℂ => conj (k * (u (q.1 + q.2))) * v q.1)
      (weylKernel_cancel ha.continuous hca hb.continuous hcb hr.continuous hcr c K h q)
    simp only [zero_mul, map_zero, add_mul, map_add, map_mul, Complex.conj_ofReal] at he
    dsimp only [A, B, D, kernelIntegrand]
    conv_lhs => simp only [map_mul]
    linear_combination he
  have hI : (∫ q, A q ∂μ₂) + (∫ q, B q ∂μ₂) + (c : ℂ) * (∫ q, D q ∂μ₂) = 0 := by
    have hAB : Integrable (fun q => A q + B q) μ₂ := hA.add hB
    rw [← integral_add hA hB, ← integral_const_mul, ← integral_add hAB (hD.const_mul (c : ℂ))]
    simp only [h0, integral_zero]
  have hconj : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  simpa only [add_apply, smul_apply, inner_add_left, inner_smul_left, hconj, zero_apply,
    inner_zero_left, hU, hV, hR, smul_eq_mul] using hI

private def complexSymbol (a : Space3 × Space3 → ℝ) (q : Space3 × Space3) : ℂ := (a q : ℂ)

private theorem complexSymbol_smooth {a : Space3 × Space3 → ℝ} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (complexSymbol a) := Complex.ofRealCLM.contDiff.comp h

private theorem complexSymbol_compact {a : Space3 × Space3 → ℝ} (h : HasCompactSupport a) :
    HasCompactSupport (complexSymbol a) := by
  refine h.mono (fun q hq => ?_)
  by_contra hq'
  exact hq (by simp [complexSymbol, notMem_support.mp hq'])

set_option maxHeartbeats 800000 in
/-- Sharp sandwiched Weyl norm for real compact smooth symbols bounded by
one. For each fixed positive margin the error constant is uniform in `K`. -/
theorem realWeyl_sandwich_normSq {a : Space3 × Space3 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hb : ∀ q, |a q| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial, HasPositionWeylKernel (complexSymbol a) K T →
      ∀ α β δ : ℝ, ‖(PressureFillingSemiclassical.scaledAnnularGate α β δ K).comp
        (T.comp (PressureFillingSemiclassical.scaledAnnularGate α β δ K))‖ ^ 2 ≤ 1 + ε + C / K := by
  let A := complexSymbol a
  let r := sqrtCorrection ε a
  let P := complexSymbol r
  have hAr : ContDiff ℝ ∞ A := complexSymbol_smooth ha
  have hAc : HasCompactSupport A := complexSymbol_compact hc
  obtain ⟨hrs, hrc⟩ := sqrtCorrection_smooth_compact hε ha hc hb
  have hPr : ContDiff ℝ ∞ P := complexSymbol_smooth hrs
  have hPc : HasCompactSupport P := complexSymbol_compact hrc
  obtain ⟨C₁, hC₁, hfirst⟩ := weylPosition_product_norm hAr hAc hAr hAc
  obtain ⟨C₂, hC₂, hsecond⟩ := weylPosition_product_norm hPr hPc hPr hPc
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro K hK T hT α β δ
  obtain ⟨R, hR⟩ := weylPosition_kernel_exists hPr hPc hK
  obtain ⟨U, hU⟩ := weylPosition_kernel_exists (hAr.mul hAr) (hAc.mul_right (f' := A)) hK
  obtain ⟨V, hV⟩ := weylPosition_kernel_exists (hPr.mul hPr) (hPc.mul_right (f' := P)) hK
  have hTs : T.adjoint = T := weylPosition_adjoint_eq (fun q => Complex.conj_ofReal (a q)) K hT
  have hRs : R.adjoint = R := weylPosition_adjoint_eq (fun q => Complex.conj_ofReal (r q)) K hR
  have hpoint (q : Space3 × Space3) : (A * A) q + (P * P) q +
      ((2 * Real.sqrt (1 + ε) : ℝ) : ℂ) * P q = 0 := by
    change (a q : ℂ) * (a q : ℂ) + (r q : ℂ) * (r q : ℂ) +
      ((2 * Real.sqrt (1 + ε) : ℝ) : ℂ) * (r q : ℂ) = 0
    exact_mod_cast (show a q * a q + r q * r q + (2 * Real.sqrt (1 + ε)) * r q = 0 from
      by simpa only [pow_two] using sqrtCorrection_square hε hb q)
  have hlin := weylPosition_linear_cancel (hAr.mul hAr) hAc.mul_right (hPr.mul hPr) hPc.mul_right hPr hPc
    hK hpoint hU hV hR
  have hl := sharpSandwich_normSq_of_squareErrors hε.le hTs hRs hlin
    (hfirst K hK T T U hT hT hU) (hsecond K hK R R V hR hR hV) α β δ K
  exact hl.trans_eq (by ring)

/-- The literal positive-half scalar symbol has the sharp annular sandwich bound at every
fixed collar and positive margin. -/
theorem positiveSymbol_sandwich_normSq {b α β δ d : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel (PressureFillingSemiclassical.positiveSymbol b α β δ d) K T →
      ‖(PressureFillingSemiclassical.scaledAnnularGate α β d K).comp
        (T.comp (PressureFillingSemiclassical.scaledAnnularGate α β d K))‖ ^ 2 ≤ 1 + ε + C / K := by
  let z := PressureFillingSemiclassical.positiveSymbol b α β δ d
  let a : Space3 × Space3 → ℝ := fun q => (z q).re
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp (PressureFillingSemiclassical.positiveSymbol_smooth ..)
  have hz : HasCompactSupport z := PressureFillingSemiclassical.positiveSymbol_compact hb hβ hd
  have hc : HasCompactSupport a := hz.mono (by
    intro q hq
    by_contra hn
    exact hq (by simp [a, notMem_support.mp hn]))
  have hab (q : Space3 × Space3) : |a q| ≤ 1 := by
    obtain ⟨x, hx, hq⟩ := PressureFillingSemiclassical.positiveSymbol_mem b α β δ d q
    change z q = (x : ℂ) at hq
    simp only [a, hq, Complex.ofReal_re, abs_of_nonneg hx.1]
    exact hx.2
  have he : complexSymbol a = z := by
    funext q
    obtain ⟨x, _, hq⟩ := PressureFillingSemiclassical.positiveSymbol_mem b α β δ d q
    change z q = (x : ℂ) at hq
    simp only [complexSymbol, a, hq, Complex.ofReal_re]
  obtain ⟨C, hC, h⟩ := realWeyl_sandwich_normSq ha hc hab hε
  rw [he] at h
  exact ⟨C, hC, fun K hK T hT => h K hK T hT α β d⟩

/-- The same bound for the positive operator `B† ∘L B`, with `B` the exact scaled annular
sandwich. -/
theorem positiveSymbol_sandwich_adjoint_norm {b α β δ d : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel (PressureFillingSemiclassical.positiveSymbol b α β δ d) K T →
      let G := PressureFillingSemiclassical.scaledAnnularGate α β d K
      let B := G.comp (T.comp G)
      ‖B.adjoint.comp B‖ ≤ 1 + ε + C / K := by
  have h := positiveSymbol_sandwich_normSq (α := α) (δ := δ) hb hβ hd hε
  obtain ⟨C, hC, hB⟩ := h
  refine ⟨C, hC, fun K hK T hT => ?_⟩
  dsimp only
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
  exact hB K hK T hT

end QG.Scalar.Binding.PressureFillingWeylComposition
