import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Bounded measurable kernels as square-integrable Hilbert-space columns. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Scattering

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

local instance boundedKernelColumnsExponent : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

local instance : MeasurableSpace (Lp ℂ 2 ν) := borel _
local instance : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩

private theorem L2_norm_sq_eq_integral (k : Lp ℂ 2 ν) : ‖k‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change RCLike.re ⟪k y, k y⟫_ℂ = ‖k y‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖k y‖ : ℝ) : ℂ) ^ 2).re = ‖k y‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Each section of a bounded jointly measurable scalar kernel is an outgoing
L² vector for its given finite measure. -/
def boundedKernelColumn [IsFiniteMeasure ν] {K : X × Y → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (x : X) : Lp ℂ 2 ν :=
  ((memLp_const B).mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => hB (x, y))).toLp (fun y => K (x, y))

theorem boundedKernelColumn_ae_eq [IsFiniteMeasure ν] {K : X × Y → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (x : X) :
    ⇑(boundedKernelColumn (ν := ν) hK hB x) =ᵐ[ν] fun y => K (x, y) :=
  MemLp.coeFn_toLp _

theorem norm_boundedKernelColumn_sq_eq [IsFiniteMeasure ν] {K : X × Y → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (x : X) :
    ‖boundedKernelColumn (ν := ν) hK hB x‖ ^ 2 = ∫ y, ‖K (x, y)‖ ^ 2 ∂ν := by
  rw [L2_norm_sq_eq_integral]
  exact integral_congr_ae
    ((boundedKernelColumn_ae_eq (ν := ν) hK hB x).mono fun _ hy => by simp only [hy])

theorem measurable_boundedKernelColumn [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated Y]
    {K : X × Y → ℂ} (hK : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) :
    Measurable (boundedKernelColumn (ν := ν) hK hB) := by
  let L := Lp ℂ 2 ν
  let c := boundedKernelColumn (ν := ν) hK hB
  have hm (g : L) : Measurable (fun x => ‖c x - g‖) := by
    have he (x : X) : ‖c x - g‖ ^ 2 = ∫ y, ‖K (x, y) - g y‖ ^ 2 ∂ν := by
      rw [L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (c x) g, boundedKernelColumn_ae_eq (ν := ν) hK hB x]
        with y hy hxy
      rw [hy, Pi.sub_apply, hxy]
    have hg := (Lp.stronglyMeasurable g).measurable.comp (measurable_snd : Measurable (Prod.snd : X × Y → Y))
    have hmeas : Measurable (fun x => ∫ y, ‖K (x, y) - g y‖ ^ 2 ∂ν) :=
      ((hK.sub hg).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    convert Real.continuous_sqrt.measurable.comp hmeas using 1
    funext x
    change ‖c x - g‖ = Real.sqrt (∫ y, ‖K (x, y) - g y‖ ^ 2 ∂ν)
    rw [← he x, Real.sqrt_sq (norm_nonneg _)]
  let S : Set (Set L) := {s | ∃ (g : L) (r : ℝ), s = Metric.ball g r}
  have hb : IsTopologicalBasis S := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨g, r, rfl⟩
      exact Metric.isOpen_ball
    · intro x s hx hs
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  have : SecondCountableTopology L := by
    change SecondCountableTopology (Lp ℂ 2 ν)
    infer_instance
  change @Measurable _ L _ (borel L) c
  rw [hb.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨g, r, rfl⟩
  simpa only [preimage, Metric.mem_ball, dist_eq_norm] using
    measurableSet_lt (hm g) (measurable_const : Measurable fun _ : X => r)

theorem memLp_boundedKernelColumn [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated Y] {K : X × Y → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) :
    MemLp (boundedKernelColumn (ν := ν) hK hB) 2 μ := by
  have hb (x : X) : ‖boundedKernelColumn (ν := ν) hK hB x‖ ≤
      Real.sqrt (B ^ 2 * ν.real univ) := by
    calc
      _ = Real.sqrt (‖boundedKernelColumn (ν := ν) hK hB x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := by
        rw [norm_boundedKernelColumn_sq_eq hK hB]
        apply Real.sqrt_le_sqrt
        calc
          _ ≤ ∫ _ : Y, B ^ 2 ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun y => pow_le_pow_left₀ (norm_nonneg _) (hB (x,y)) 2)
          _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  exact (memLp_const _).mono' (measurable_boundedKernelColumn hK hB).aestronglyMeasurable
    (ae_of_all _ hb)

/-- The integral of a packet against the vector column gives the exact
kernel pairing with every outgoing L² packet. -/
theorem boundedKernelColumn_inner [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated Y] {K : X × Y → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⟪v, ∫ x, u x • boundedKernelColumn (ν := ν) hK hB x ∂μ⟫_ℂ =
      ∫ x, ∫ y, conj (v y) * K (x, y) * u x ∂ν ∂μ := by
  have hc := memLp_boundedKernelColumn (μ := μ) (ν := ν) hK hB
  have hi : Integrable (fun x => u x • boundedKernelColumn (ν := ν) hK hB x) μ :=
    ((Lp.memLp u).norm.integrable_mul hc.norm).mono'
      ((Lp.aestronglyMeasurable u).smul hc.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul]; rfl)
  rw [← integral_inner hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪v, u x • boundedKernelColumn (ν := ν) hK hB x⟫_ℂ =
      ∫ y, conj (v y) * K (x, y) * u x ∂ν
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [boundedKernelColumn_ae_eq (ν := ν) hK hB x] with y hy
    change u x * ⟪v y, boundedKernelColumn (ν := ν) hK hB x y⟫_ℂ = _
    rw [RCLike.inner_apply', hy]
    ring

end QG.Scalar.Scattering
