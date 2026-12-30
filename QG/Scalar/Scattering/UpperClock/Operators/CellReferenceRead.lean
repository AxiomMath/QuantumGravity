import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The two-body reference read and its adjoint in product Lebesgue coordinates. -/
noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering.ReferenceFibre

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]

theorem lpNormSq {Z : Type*} [MeasurableSpace Z] {η : Measure Z} (f : Lp ℂ 2 η) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂η := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (f z)).symm)

theorem lpSlices (f : Lp ℂ 2 (μ.prod ν)) :
    ∀ᵐ a ∂μ, MemLp (fun b => f (a,b)) 2 ν := by
  filter_upwards [((Lp.memLp f).integrable_norm_pow (by decide)).prod_right_ae] with a ha
  exact (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).measurable.comp
      ((measurable_const (a := a)).prodMk measurable_id)).aestronglyMeasurable)).2 ha

/-- A measurable field of real reference profiles, normalized wherever present. -/
structure Profile (μ : Measure A) (ν : Measure B) where
  value : A × B → ℝ
  measurable : Measurable value
  l2 : ∀ a, MemLp (fun b => value (a,b)) 2 ν
  bound : ∀ a, (∫ b, value (a,b) ^ 2 ∂ν) ≤ 1

namespace Profile

variable (ψ : Profile μ ν)

def readValue (f : Lp ℂ 2 (μ.prod ν)) (a : A) : ℂ :=
  ∫ b, (ψ.value (a,b) : ℂ) * f (a,b) ∂ν

omit [SFinite μ] in
theorem readValue_measurable (f : Lp ℂ 2 (μ.prod ν)) : Measurable (ψ.readValue f) :=
  ((Complex.continuous_ofReal.measurable.comp ψ.measurable).mul
    (Lp.stronglyMeasurable f).measurable).stronglyMeasurable.integral_prod_right'.measurable

omit [SFinite μ] [SFinite ν] in
private theorem readValue_bound (f : Lp ℂ 2 (μ.prod ν)) (a : A)
    (ha : MemLp (fun b => f (a,b)) 2 ν) :
    ‖ψ.readValue f a‖ ≤ Real.sqrt (∫ b, ‖f (a,b)‖ ^ 2 ∂ν) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_real]
  refine (integral_mul_le_sqrt_integral_sq_mul (ψ.l2 a).norm ha.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have he := Real.sqrt_le_sqrt (ψ.bound a)
  rw [Real.sqrt_one] at he
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)

private theorem read_memLp (f : Lp ℂ 2 (μ.prod ν)) : MemLp (ψ.readValue f) 2 μ := by
  let G (a : A) := ∫ b, ‖f (a,b)‖ ^ 2 ∂ν
  have hi : Integrable G μ := ((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left
  refine (memLp_two_iff_integrable_sq_norm (ψ.readValue_measurable f).aestronglyMeasurable).2
    (hi.mono' ((ψ.readValue_measurable f).norm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [lpSlices f] with a ha
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (show 0 ≤ G a from integral_nonneg fun _ => sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (ψ.readValue_bound f a ha) 2

private def readLp (f : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 μ :=
  (ψ.read_memLp f).toLp _

private theorem readLp_ae (f : Lp ℂ 2 (μ.prod ν)) :
    ψ.readLp f =ᵐ[μ] ψ.readValue f := (ψ.read_memLp f).coeFn_toLp

omit [SFinite μ] [SFinite ν] in
theorem value_l2_complex (a : A) :
    MemLp (fun b => (ψ.value (a,b) : ℂ)) 2 ν := by
  refine (ψ.l2 a).congr_norm (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (ψ.l2 a).aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun b => (Complex.norm_real _).symm

/-- Read the coefficient against the real unit vector at each base point. -/
def read : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := ψ.readLp
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [ψ.readLp_ae (f+g), ψ.readLp_ae f, ψ.readLp_ae g,
          Lp.coeFn_add (ψ.readLp f) (ψ.readLp g), lpSlices f, lpSlices g,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)] with a h₁ h₂ h₃ hadd hf hg hw
        have hi : Integrable (fun b => (ψ.value (a,b) : ℂ) * f (a,b)) ν :=
          (ψ.value_l2_complex a).integrable_mul hf
        have hj : Integrable (fun b => (ψ.value (a,b) : ℂ) * g (a,b)) ν :=
          (ψ.value_l2_complex a).integrable_mul hg
        rw [h₁, hadd, Pi.add_apply, h₂, h₃, readValue, readValue, readValue, ← integral_add hi hj]
        exact integral_congr_ae (hw.mono fun b hb => by
          change _ * (f + g) (a,b) = _ * f (a,b) + _ * g (a,b)
          rw [hb, Pi.add_apply, mul_add])
      map_smul' := by
        intro t f
        apply Lp.ext
        filter_upwards [ψ.readLp_ae (t • f), ψ.readLp_ae f,
          Lp.coeFn_smul t (ψ.readLp f), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul t f)]
          with a h₁ h₂ hsmul hw
        rw [h₁, RingHom.id_apply, hsmul, Pi.smul_apply, h₂]
        simp only [readValue, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (hw.mono fun b hb => by
          change _ * (t • f) (a,b) = t * (_ * f (a,b))
          rw [hb, Pi.smul_apply, smul_eq_mul, mul_left_comm]) }
  refine L.mkContinuous 1 fun f => ?_
  change ‖ψ.readLp f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [lpNormSq, lpNormSq f, integral_prod _ ((Lp.memLp f).integrable_norm_pow (by decide))]
  refine integral_mono_ae ((Lp.memLp (ψ.readLp f)).integrable_norm_pow (by decide))
    (((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left) ?_
  filter_upwards [ψ.readLp_ae f, lpSlices f] with a h₁ hf
  rw [h₁, ← Real.sq_sqrt (show 0 ≤ ∫ b, ‖f (a,b)‖ ^ 2 ∂ν from integral_nonneg fun _ => sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (ψ.readValue_bound f a hf) 2

theorem read_ae (f : Lp ℂ 2 (μ.prod ν)) : ψ.read f =ᵐ[μ] ψ.readValue f := ψ.readLp_ae f

def writeValue (g : Lp ℂ 2 μ) (z : A × B) : ℂ :=
  (ψ.value z : ℂ) * g z.1

omit [SFinite μ] [SFinite ν] in
private theorem writeValue_measurable (g : Lp ℂ 2 μ) : Measurable (ψ.writeValue g) :=
  (Complex.continuous_ofReal.measurable.comp ψ.measurable).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)

omit [SFinite μ] in
private theorem write_memLp (g : Lp ℂ 2 μ) : MemLp (ψ.writeValue g) 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq_norm (ψ.writeValue_measurable g).aestronglyMeasurable).2 ?_
  have hslice (a : A) :
      Integrable (fun b => ‖ψ.writeValue g (a,b)‖ ^ 2) ν := by
    simpa only [writeValue, norm_mul, mul_pow] using
      (((ψ.value_l2_complex a).integrable_norm_pow (by decide)).mul_const (‖g a‖ ^ 2))
  refine integrable_prod_iff ((ψ.writeValue_measurable g).norm.pow_const 2).aestronglyMeasurable |>.mpr
    ⟨Eventually.of_forall fun a => hslice a, ?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _), writeValue, norm_mul, Complex.norm_real, mul_pow,
    integral_mul_const, Real.norm_eq_abs, sq_abs]
  have hgI := (Lp.memLp g).integrable_norm_pow (by decide : 2 ≠ 0)
  have hmeas : Measurable (fun a => (∫ b, ψ.value (a,b) ^ 2 ∂ν) * ‖g a‖ ^ 2) :=
    (ψ.measurable.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.mul
      ((Lp.stronglyMeasurable g).measurable.norm.pow_const 2)
  apply hgI.mono' hmeas.aestronglyMeasurable
  refine Eventually.of_forall fun a => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (ψ.bound a) (sq_nonneg ‖g a‖)

theorem adjoint_ae (g : Lp ℂ 2 μ) : ψ.read.adjoint g =ᵐ[μ.prod ν] ψ.writeValue g := by
  let G := (ψ.write_memLp g).toLp (ψ.writeValue g)
  have hG : G =ᵐ[μ.prod ν] ψ.writeValue g := (ψ.write_memLp g).coeFn_toLp
  suffices h : ψ.read.adjoint g = G by rw [h]; exact hG
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  have hI : Integrable (fun z => conj (f z) * ψ.writeValue g z) (μ.prod ν) :=
    (Lp.memLp f).star.integrable_mul (ψ.write_memLp g)
  calc
    _ = ∫ a, conj (ψ.readValue f a) * g a ∂μ := by
      apply integral_congr_ae
      filter_upwards [ψ.read_ae f] with a ha
      rw [RCLike.inner_apply', ha]
    _ = ∫ z, conj (f z) * ψ.writeValue g z ∂μ.prod ν := by
      rw [integral_prod _ hI]
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      simp only [readValue, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun b => ?_
      change conj ((ψ.value (a,b) : ℂ) * f (a,b)) * g a =
        conj (f (a,b)) * ((ψ.value (a,b) : ℂ) * g a)
      rw [map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hG] with z hz
      rw [RCLike.inner_apply', hz]

end Profile

end QG.Scalar.Scattering.ReferenceFibre
