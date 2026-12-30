import QG.Recognition.Spectral

/-! Squared weights for scalar measures. Fourier uniqueness on positive
finite measures suffices for L² density, by comparing the two signs of a constant. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X A : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

def weight (μ : Measure X) (f : X → ℂ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (‖f x‖ ^ 2))

theorem weightFinite (hf : MemLp f 2 μ) : IsFiniteMeasure (weight μ f) :=
  isFiniteMeasure_withDensity_ofReal (sqInt hf).hasFiniteIntegral

theorem weightReal (hf : MemLp f 2 μ) {s : Set X} (hs : MeasurableSet s) :
    (weight μ f).real s = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [measureReal_def, weight, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (sqInt hf).integrableOn.aestronglyMeasurable]

theorem weightIntegral (hf : MemLp f 2 μ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : X → V) :
    (∫ x, g x ∂weight μ f) = ∫ x, (‖f x‖ ^ 2 : ℝ) • g x ∂μ := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul₀
    (sqInt hf).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp

theorem weightInner (hf : MemLp f 2 μ) (hg : IsBoundedBorel g) :
    (∫ x, g x ∂weight μ f) = ⟪sqRep μ f, sqRep μ (g * f)⟫_ℂ := by
  rw [weightIntegral hf, sqInner hf (bbTimes hg hf)]
  congr 1
  ext x
  rw [Complex.real_smul, Pi.mul_apply, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow, mul_comm]

theorem weightEq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) [IsFiniteMeasure μ]
    (he : weight μ f = weight μ g) :
    ∀ᵐ x ∂μ, ‖f x‖ ^ 2 = ‖g x‖ ^ 2 := by
  have ha := (withDensity_eq_iff_of_sigmaFinite (sqInt hf).aemeasurable.ennreal_ofReal
    (sqInt hg).aemeasurable.ennreal_ofReal).mp he
  filter_upwards [ha] with x hx
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal hx

def Determines (p : A → X → ℂ) : Prop :=
  ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ a, (∫ x, p a x ∂μ) = ∫ x, p a x ∂ν) → μ = ν

variable [IsFiniteMeasure μ] {p : A → X → ℂ}

theorem plusMinus (hb : ∀ a, IsBoundedBorel (p a))
    (hs : ∀ a, ∃ b, p b = star (p a)) (hd : Determines p) (hf : MemLp f 2 μ)
    (ho : ∀ a, ⟪sqRep μ (p a), sqRep μ f⟫_ℂ = 0) (c : ℂ) :
    ∀ᵐ x ∂μ, ‖f x + c‖ ^ 2 = ‖f x - c‖ ^ 2 := by
  let k := fun _ : X => c
  have hk : MemLp k 2 μ := bbLp _ (bbConst c)
  apply weightEq (hf.add hk) (hf.sub hk)
  let := weightFinite (hf.add hk)
  let := weightFinite (hf.sub hk)
  apply hd
  intro a
  obtain ⟨b, he⟩ := hs a
  have ht : ⟪sqRep μ k, sqRep μ (p a * f)⟫_ℂ = 0 := by
    have hz := ho b
    rw [he, sqInner (bbLp _ (bbStar (hb a))) hf] at hz
    simp only [Pi.star_apply, ← starRingEnd_apply, starRingEnd_self_apply] at hz
    rw [sqInner hk (bbTimes (hb a) hf)]
    change (∫ x, conj c * (p a x * f x) ∂μ) = _
    rw [integral_const_mul, hz, mul_zero]
  have hu : ⟪sqRep μ f, sqRep μ (p a * k)⟫_ℂ = 0 := by
    rw [show p a * k = c • p a by ext x; exact mul_comm _ _,
      sqSmul c (bbLp _ (hb a)), inner_smul_right, ← inner_conj_symm, ho, map_zero, mul_zero]
  rw [weightInner (hf.add hk) (hb a), weightInner (hf.sub hk) (hb a), mul_add, mul_sub,
    sqAdd hf hk, sqSub hf hk, sqAdd (bbTimes (hb a) hf) (bbTimes (hb a) hk),
    sqSub (bbTimes (hb a) hf) (bbTimes (hb a) hk)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, ht, hu]
  ring

theorem determiningTotal (hb : ∀ a, IsBoundedBorel (p a))
    (hs : ∀ a, ∃ b, p b = star (p a)) (hd : Determines p) (μ : Measure X) [IsFiniteMeasure μ] :
    Total (fun a => sqRep μ (p a)) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have hf := Lp.memLp y
  have he : sqRep μ y = y := by rw [sqRepEq hf]; exact Lp.ext hf.coeFn_toLp
  have ho (a : A) : ⟪sqRep μ (p a), sqRep μ y⟫_ℂ = 0 := by
    rw [he]
    exact (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span (Set.mem_range_self a))
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [plusMinus hb hs hd hf ho 1, plusMinus hb hs hd hf ho Complex.I] with x h1 hi
  simp only [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
    RCLike.inner_apply, one_mul, Complex.conj_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.conj_im, one_mul] at h1 hi
  exact Complex.ext (by change (y x).re = 0; linarith) (by change (y x).im = 0; linarith)

end QG.Recognition
