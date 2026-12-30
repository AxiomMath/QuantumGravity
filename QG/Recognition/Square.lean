import QG.Recognition.Total

/-! Square-integrable representatives and bounded Borel functions. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {f g : X → ℂ}

theorem bbBound (hf : IsBoundedBorel f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.2
  exact ⟨max 0 C, le_max_left _ _, fun x => (h x).trans (le_max_right _ _)⟩

theorem bbConst (c : ℂ) : IsBoundedBorel (fun _ : X => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem bbOne : IsBoundedBorel (1 : X → ℂ) := bbConst 1

theorem bbStar (hf : IsBoundedBorel f) : IsBoundedBorel (star f) := by
  obtain ⟨C, h⟩ := hf.2
  exact ⟨continuous_star.measurable.comp hf.1, C, fun x => by simpa using h x⟩

theorem bbAdd (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) : IsBoundedBorel (f + g) := by
  obtain ⟨C, h⟩ := hf.2
  obtain ⟨D, k⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (h x) (k x))⟩

theorem bbMul (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) : IsBoundedBorel (f * g) := by
  obtain ⟨C, hc, h⟩ := bbBound hf
  obtain ⟨D, k⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C * D, fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (h x) (k x) (norm_nonneg _) hc

theorem bbSmul (c : ℂ) (hf : IsBoundedBorel f) : IsBoundedBorel (c • f) :=
  bbMul (bbConst c) hf

theorem bbInd {s : Set X} (hs : MeasurableSet s) (hf : IsBoundedBorel f) :
    IsBoundedBorel (s.indicator f) := by
  obtain ⟨C, hc, h⟩ := bbBound hf
  refine ⟨hf.1.indicator hs, C, fun x => ?_⟩
  by_cases hx : x ∈ s
  · simpa only [Set.indicator_of_mem hx] using h x
  · simpa [hx] using hc

theorem bbLp (μ : Measure X) [IsFiniteMeasure μ] (hf : IsBoundedBorel f) :
    MemLp f 2 μ := by
  obtain ⟨C, h⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ h)

theorem bbInt (μ : Measure X) [IsFiniteMeasure μ] (hf : IsBoundedBorel f) :
    Integrable f μ := (bbLp μ hf).integrable (by norm_num)

theorem sqInt (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem bbTimes (hf : IsBoundedBorel f) (hg : MemLp g 2 μ) : MemLp (f * g) 2 μ := by
  obtain ⟨C, h⟩ := hf.2
  apply hg.of_le_mul (c := C) (hf.1.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- Totalized only to keep the domains external. Use sqRepEq on the square-integrable class. -/
def sqRep (μ : Measure X) (f : X → ℂ) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

theorem sqRepEq (hf : MemLp f 2 μ) : sqRep μ f = hf.toLp f := by simp [sqRep, hf]

theorem sqCoe (hf : MemLp f 2 μ) : ⇑(sqRep μ f) =ᵐ[μ] f := by
  rw [sqRepEq hf]
  exact hf.coeFn_toLp

theorem sqAdd (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    sqRep μ (f + g) = sqRep μ f + sqRep μ g := by
  rw [sqRepEq (hf.add hg), sqRepEq hf, sqRepEq hg, MemLp.toLp_add]

theorem sqSub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    sqRep μ (f - g) = sqRep μ f - sqRep μ g := by
  rw [sqRepEq (hf.sub hg), sqRepEq hf, sqRepEq hg, MemLp.toLp_sub]

theorem sqSmul (c : ℂ) (hf : MemLp f 2 μ) : sqRep μ (c • f) = c • sqRep μ f := by
  rw [sqRepEq (hf.const_smul c), sqRepEq hf, MemLp.toLp_const_smul]

@[simp] theorem sqZero (μ : Measure X) : sqRep μ 0 = 0 := by
  rw [sqRepEq MemLp.zero]
  simp

theorem sqInner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪sqRep μ f, sqRep μ g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sqCoe hf, sqCoe hg] with x hx hy
  rw [RCLike.inner_apply, hx, hy, mul_comm]

theorem sqNorm (hf : MemLp f 2 μ) : ‖sqRep μ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sqInner hf hf]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, RCLike.re_to_complex,
    Complex.ofReal_re]

theorem sqBound (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) (hμ : μ ≤ ν) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) : ‖sqRep μ f‖ ≤ C * ‖sqRep ν g‖ := by
  have hg' := hg.mono_measure hμ
  apply le_trans (b := C * ‖sqRep μ g‖)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [sqCoe hf, sqCoe hg'] with x hx hy
    rw [hx, hy]
    exact h x
  apply mul_le_mul_of_nonneg_left _ hc
  rw [sqRepEq hg', sqRepEq hg, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)

end QG.Recognition
