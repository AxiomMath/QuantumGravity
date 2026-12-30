import QG.Scalar.Fields.Occupation.TripleForm
import QG.Scalar.Fields.Occupation.Frames
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Convex.Integral

/-! The frame-integrated guard and the full finite ordered sum on an L² shell. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace BigOperators ComplexConjugate ComplexOrder

namespace QG.Scalar.Fields
open ScalarModel BH
set_option maxHeartbeats 350000

private def sqIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ

private theorem eLpNorm_two_eq_sqIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (sqIntegral μ f) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [sqIntegral, ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

private theorem sqIntegral_eq_eLpNorm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    sqIntegral μ f = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_two_eq_sqIntegral hf, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem sqIntegral_marginal_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [SFinite ν]
    {g : X × Y → ℂ} (hg : Measurable g) (hg₂ : MemLp g 2 (μ.prod ν)) :
    sqIntegral ν (fun y => ∫ x, g (x, y) ∂μ) ≤ sqIntegral (μ.prod ν) g := by
  have hsq := (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
  have hc : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  unfold sqIntegral
  rw [lintegral_prod_symm _ (hg.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hsq.prod_left_ae] with y hy
  have hm : AEStronglyMeasurable (fun x => g (x, y)) μ :=
    (hg.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable
  have h₂ := (memLp_two_iff_integrable_sq_norm hm).mpr hy
  have h₁ := h₂.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hj := hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) h₁ hy
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun _ => sq_nonneg _))

private theorem marginal_integrable_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
    {g : X × Y → ℂ} (hg : Measurable g) (hg₂ : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x => g (x, y)) μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
  filter_upwards [hsq.prod_left_ae] with y hy
  have hm : AEStronglyMeasurable (fun x => g (x, y)) μ :=
    (hg.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq_norm hm).mpr hy).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private def frameRow {n : ℕ} (c : Constants) (j : ℕ) (A : Mat3 → Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) (v : Sector n) (z : Mat3 × Shell n) : ℂ :=
  Guard.average c j (A z.1) v a z.2 l

private theorem measurable_frameRow {n : ℕ} (c : Constants) (j : ℕ) (A : Mat3 → Mat3)
    (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : Measurable (fun k => v k l)) : Measurable (frameRow c j A a l v) :=
  (measurable_guardAverage c j v a l hv).comp ((hA.comp measurable_fst).prodMk measurable_snd)

private theorem frameRow_sqIntegral_le {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : Measurable (fun k => v k l)) (hv₂ : MemLp (fun k => v k l) 2 volume) :
    sqIntegral (μ.prod volume) (frameRow c j A a l v) ≤ sqIntegral volume (fun k => v k l) := by
  let g := frameRow c j A a l v
  have hg := measurable_frameRow c j A hA a l v hv
  have hrow (Q : Mat3) :
      sqIntegral volume (fun k => g (Q, k)) ≤ sqIntegral volume (fun k => v k l) := by
    have hbound := guardAverage_memLp_and_eLpNorm_le c j (A Q) v a l hv₂
    change sqIntegral volume (fun k => Guard.average c j (A Q) v a k l) ≤ _
    rw [sqIntegral_eq_eLpNorm_sq hbound.1.aestronglyMeasurable,
      sqIntegral_eq_eLpNorm_sq hv₂.aestronglyMeasurable]
    exact pow_le_pow_left' hbound.2 _
  unfold sqIntegral at hrow ⊢
  rw [lintegral_prod _ (hg.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  exact (lintegral_mono hrow).trans_eq (by simp)

private theorem frameRow_memLp {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : Measurable (fun k => v k l)) (hv₂ : MemLp (fun k => v k l) 2 volume) :
    MemLp (frameRow c j A a l v) 2 (μ.prod volume) := by
  rw [memLp_iff, eLpNorm_two_eq_sqIntegral
    (measurable_frameRow c j A hA a l v hv).aestronglyMeasurable]
  have h := ENNReal.rpow_le_rpow (frameRow_sqIntegral_le c μ j A hA a l v hv hv₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← eLpNorm_two_eq_sqIntegral hv₂.aestronglyMeasurable] at h
  exact h.trans_lt hv₂.eLpNorm_lt_top

private def frameValue {n : ℕ} (c : Constants) (μ : Measure Mat3) (j : ℕ) (A : Mat3 → Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n) (k : Shell n) : ℂ :=
  ∫ Q, Guard.average c j (A Q) v a k l ∂μ

private theorem frameValue_borel_bound {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : Measurable (fun k => v k l)) (hv₂ : MemLp (fun k => v k l) 2 volume) :
    MemLp (frameValue c μ j A a l v) 2 volume ∧
      eLpNorm (frameValue c μ j A a l v) 2 volume ≤ eLpNorm (fun k => v k l) 2 volume := by
  have hm := measurable_frameRow c j A hA a l v hv
  have h₂ := frameRow_memLp c μ j A hA a l v hv hv₂
  have hmeas : Measurable (frameValue c μ j A a l v) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  have hsq := (sqIntegral_marginal_le hm h₂).trans (frameRow_sqIntegral_le c μ j A hA a l v hv hv₂)
  have h := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hnorm : eLpNorm (frameValue c μ j A a l v) 2 volume ≤ eLpNorm (fun k => v k l) 2 volume := by
    rw [eLpNorm_two_eq_sqIntegral hmeas.aestronglyMeasurable,
      eLpNorm_two_eq_sqIntegral hv₂.aestronglyMeasurable]
    exact h
  exact ⟨memLp_iff.mpr (hnorm.trans_lt hv₂.eLpNorm_lt_top), hnorm⟩

private theorem frameValue_congr_ae {n : ℕ} (c : Constants) (μ : Measure Mat3) (j : ℕ)
    (A : Mat3 → Mat3) (a : Fin 3 ↪ Fin n) (l : Spins n) {v w : Sector n}
    (h : (fun k => v k l) =ᵐ[volume] fun k => w k l) :
    frameValue c μ j A a l v =ᵐ[volume] frameValue c μ j A a l w :=
  (guardAverage_congr_ae c j a l h).mono fun _ hk => integral_congr_ae (ae_of_all _ fun Q => hk (A Q))

private theorem frameValue_bound {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv₂ : MemLp (fun k => v k l) 2 volume) :
    MemLp (frameValue c μ j A a l v) 2 volume ∧
      eLpNorm (frameValue c μ j A a l v) 2 volume ≤ eLpNorm (fun k => v k l) 2 volume := by
  let w : Sector n := fun k _ => hv₂.aestronglyMeasurable.mk (fun k' => v k' l) k
  have hrep : (fun k => v k l) =ᵐ[volume] fun k => w k l := hv₂.aestronglyMeasurable.ae_eq_mk
  have h := frameValue_borel_bound c μ j A hA a l w
    hv₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable (MemLp.ae_eq hrep hv₂)
  have he := frameValue_congr_ae c μ j A a l hrep
  refine ⟨(memLp_congr_ae he).mpr h.1, ?_⟩
  rw [eLpNorm_congr_ae he, eLpNorm_congr_ae hrep]
  exact h.2

private theorem frameRow_integrable_ae {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n) (hv₂ : MemLp (fun k => v k l) 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), Integrable (fun Q => Guard.average c j (A Q) v a k l) μ := by
  let w : Sector n := fun k _ => hv₂.aestronglyMeasurable.mk (fun k' => v k' l) k
  have hrep : (fun k => v k l) =ᵐ[volume] fun k => w k l := hv₂.aestronglyMeasurable.ae_eq_mk
  have hw := hv₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hI := marginal_integrable_ae (measurable_frameRow c j A hA a l w hw)
    (frameRow_memLp c μ j A hA a l w hw (MemLp.ae_eq hrep hv₂))
  filter_upwards [hI, guardAverage_congr_ae c j a l hrep] with k hk hEq
  exact hk.congr (ae_of_all _ fun Q => (hEq (A Q)).symm)

private theorem frameValue_add_ae {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v w : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) (hw : MemLp (fun k => w k l) 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)),
      frameValue c μ j A a l (fun k' l' => v k' l' + w k' l') k =
        frameValue c μ j A a l v k + frameValue c μ j A a l w k := by
  filter_upwards [frameRow_integrable_ae c μ j A hA a l v hv,
    frameRow_integrable_ae c μ j A hA a l w hw, guardAverage_add_ae c j a l v w hv hw] with k hi hj hk
  unfold frameValue
  rw [integral_congr_ae (ae_of_all μ fun Q => hk (A Q)), integral_add hi hj]

private theorem frameValue_smul {n : ℕ} (c : Constants) (μ : Measure Mat3) (j : ℕ)
    (A : Mat3 → Mat3) (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n) (d : ℂ) (k : Shell n) :
    frameValue c μ j A a l (fun k' l' => d • v k' l') k = d • frameValue c μ j A a l v k := by
  unfold frameValue
  simp_rw [guardAverage_smul]
  exact integral_smul d _

private def frameValueL2 {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (f : GuardShellL2 n) : GuardShellL2 n :=
  let v : Sector n := fun k _ => f k
  (frameValue_bound c μ j A hA a l v (Lp.memLp f)).1.toLp (frameValue c μ j A a l v)

private theorem frameValueL2_ae {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (f : GuardShellL2 n) :
    (frameValueL2 c μ j A hA a l f : Shell n → ℂ) =ᵐ[volume]
      frameValue c μ j A a l (fun k _ => f k) :=
  MemLp.coeFn_toLp (frameValue_bound c μ j A hA a l (fun k _ => f k) (Lp.memLp f)).1

private theorem frameValueL2_norm {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (f : GuardShellL2 n) : ‖frameValueL2 c μ j A hA a l f‖ ≤ ‖f‖ := by
  unfold frameValueL2
  rw [Lp.norm_toLp, Lp.norm_def f]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (frameValue_bound c μ j A hA a l (fun k _ => f k) (Lp.memLp f)).2

private def frameValueLinear {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n) :
    GuardShellL2 n →ₗ[ℂ] GuardShellL2 n where
  toFun := frameValueL2 c μ j A hA a l
  map_add' f g := by
    apply Lp.ext
    have hc := frameValue_congr_ae c μ j A a l
      (v := fun k _ => (f + g) k) (w := fun k _ => f k + g k) (Lp.coeFn_add f g)
    have ha := frameValue_add_ae c μ j A hA a l (fun k _ => f k) (fun k _ => g k)
      (Lp.memLp f) (Lp.memLp g)
    filter_upwards [frameValueL2_ae c μ j A hA a l (f + g), hc, ha,
      Lp.coeFn_add (frameValueL2 c μ j A hA a l f) (frameValueL2 c μ j A hA a l g),
      frameValueL2_ae c μ j A hA a l f, frameValueL2_ae c μ j A hA a l g] with k hs hc ha hp hf hg
    rw [hs, hc, ha, hp]
    exact congrArg₂ (· + ·) hf.symm hg.symm
  map_smul' d f := by
    apply Lp.ext
    have hc := frameValue_congr_ae c μ j A a l
      (v := fun k _ => (d • f) k) (w := fun k _ => d • f k) (Lp.coeFn_smul d f)
    filter_upwards [frameValueL2_ae c μ j A hA a l (d • f), hc,
      Lp.coeFn_smul d (frameValueL2 c μ j A hA a l f), frameValueL2_ae c μ j A hA a l f]
      with k hs hc hp hf
    change (frameValueL2 c μ j A hA a l (d • f)) k = (d • frameValueL2 c μ j A hA a l f) k
    rw [hs, hc, frameValue_smul c μ j A a l (fun k _ => f k) d k, hp]
    exact congrArg (d • ·) hf.symm

/-- The average over a probability of ordered triple-cell operators at the frames A(Q). -/
def guardFrameAverageOp {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A) (a : Fin 3 ↪ Fin n) (l : Spins n) :
    GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  (frameValueLinear c μ j A hA a l).mkContinuous 1 fun f => by
    change ‖frameValueL2 c μ j A hA a l f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact frameValueL2_norm c μ j A hA a l f

/-- Exact shell action on any L² representative. -/
theorem guardFrameAverageOp_apply_toLp_ae {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n) (hv : MemLp (fun k => v k l) 2 volume) :
    (guardFrameAverageOp c μ j A hA a l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => ∫ Q, Guard.average c j (A Q) v a k l ∂μ :=
  (frameValueL2_ae c μ j A hA a l _).trans
    (frameValue_congr_ae c μ j A a l
      (v := fun k _ => (hv.toLp (fun x => v x l)) k) (w := v) hv.coeFn_toLp)

theorem guardFrameAverageOp_norm_le_one {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : ‖guardFrameAverageOp c μ j A hA a l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    change ‖frameValueL2 c μ j A hA a l f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact frameValueL2_norm c μ j A hA a l f

private theorem integrable_inner_of_memLp {X : Type*} {m : MeasurableSpace X} {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) μ :=
  (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h₁, h₂⟩ => congrArg₂ (inner ℂ) h₁ h₂)

private theorem integral_inner_first {X : Type*} {m : MeasurableSpace X} {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) (y : ℂ) :
    (∫ x, ⟪f x, y⟫_ℂ ∂μ) = ⟪∫ x, f x ∂μ, y⟫_ℂ := by
  calc
    _ = ∫ x, conj ⟪y, f x⟫_ℂ ∂μ := integral_congr_ae
      (ae_of_all _ fun x => (inner_conj_symm (f x) y).symm)
    _ = conj (∫ x, ⟪y, f x⟫_ℂ ∂μ) := integral_conj
    _ = _ := by rw [integral_inner hf y, inner_conj_symm]

private theorem guardFrameAverageOp_inner {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (f g : GuardShellL2 n) :
    Integrable (fun Q => ⟪guardAverageOp c j (A Q) a l f, g⟫_ℂ) μ ∧
      ⟪guardFrameAverageOp c μ j A hA a l f, g⟫_ℂ =
        ∫ Q, ⟪guardAverageOp c j (A Q) a l f, g⟫_ℂ ∂μ := by
  let w : Sector n := fun k _ => (Lp.memLp f).aestronglyMeasurable.mk (f : Shell n → ℂ) k
  have hrep : (f : Shell n → ℂ) =ᵐ[volume] fun k => w k l := (Lp.memLp f).aestronglyMeasurable.ae_eq_mk
  have hw := (Lp.memLp f).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw₂ := MemLp.ae_eq hrep (Lp.memLp f)
  let H (z : Mat3 × Shell n) := ⟪frameRow c j A a l w z, g z.2⟫_ℂ
  have hI : Integrable H (μ.prod volume) := integrable_inner_of_memLp
    (frameRow_memLp c μ j A hA a l w hw hw₂) ((Lp.memLp g).comp_snd μ)
  have hQ (Q : Mat3) : (∫ k, H (Q, k)) = ⟪guardAverageOp c j (A Q) a l f, g⟫_ℂ := by
    rw [L2.inner_def]
    have hr := (guardAverageOp_apply_ae c j (A Q) a l f).trans
      ((guardAverage_congr_ae c j a l (v := fun k _ => f k) (w := w) hrep).mono fun _ hk => hk (A Q))
    exact integral_congr_ae (hr.mono fun k hk => congrArg (fun z => ⟪z, g k⟫_ℂ) hk.symm)
  refine ⟨hI.integral_prod_left.congr (ae_of_all _ hQ), ?_⟩
  have ha : (guardFrameAverageOp c μ j A hA a l f : Shell n → ℂ) =ᵐ[volume]
      frameValue c μ j A a l w :=
    (frameValueL2_ae c μ j A hA a l f).trans
      (frameValue_congr_ae c μ j A a l (v := fun k _ => f k) (w := w) hrep)
  have hgood := frameRow_integrable_ae c μ j A hA a l w hw₂
  calc
    _ = ∫ k, ∫ Q, H (Q, k) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha, hgood] with k hk hi
      rw [hk]
      exact (integral_inner_first hi (g k)).symm
    _ = ∫ Q, ∫ k, H (Q, k) ∂volume ∂μ := (integral_prod_symm H hI).symm.trans (integral_prod H hI)
    _ = _ := integral_congr_ae (ae_of_all _ hQ)

theorem guardFrameAverageOp_positive {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : (guardFrameAverageOp c μ j A hA a l).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro f
  obtain ⟨hi, he⟩ := guardFrameAverageOp_inner c μ j A hA a l f f
  let u (Q : Mat3) := ⟪guardAverageOp c j (A Q) a l f, f⟫_ℂ
  have hp (Q : Mat3) := (ContinuousLinearMap.isPositive_iff_complex
    (guardAverageOp c j (A Q) a l)).mp (guardAverageOp_positive c j (A Q) a l) f
  rw [he]
  change (((∫ Q, u Q ∂μ).re : ℝ) : ℂ) = (∫ Q, u Q ∂μ) ∧ 0 ≤ (∫ Q, u Q ∂μ).re
  have hre : (∫ Q, u Q ∂μ).re = ∫ Q, (u Q).re ∂μ := (integral_re hi).symm
  rw [hre]
  constructor
  · have hcast : (∫ Q, ((u Q).re : ℂ) ∂μ) = Complex.ofReal (∫ Q, (u Q).re ∂μ) :=
      integral_complex_ofReal (f := fun Q => (u Q).re)
    exact hcast.symm.trans (integral_congr_ae (ae_of_all _ fun Q => (hp Q).1))
  · exact integral_nonneg fun Q => (hp Q).2


private theorem measurable_frameNeg : Measurable (fun Q : Mat3 => -Q) :=
  continuous_neg.measurable

/-- The integrand in the prescribed ± frame average is integrable for almost every shell point. -/
theorem guardSignedFrame_integrable_ae {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), Integrable
      (fun Q => (Guard.average c j Q v a k l + Guard.average c j (-Q) v a k l) / 2) μ := by
  filter_upwards [frameRow_integrable_ae c μ j id measurable_id a l v hv,
    frameRow_integrable_ae c μ j (fun Q => -Q) measurable_frameNeg a l v hv] with k hp hn
  exact (hp.add hn).div_const 2

private def signedFrameOp {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  ((1 / 2 : ℝ) : ℂ) •
    (guardFrameAverageOp c μ j id measurable_id a l +
      guardFrameAverageOp c μ j (fun Q => -Q) measurable_frameNeg a l)

private theorem signedFrameOp_norm {n : ℕ} (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n) : ‖signedFrameOp c μ j a l‖ ≤ 1 := by
  unfold signedFrameOp
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  calc
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add
        (guardFrameAverageOp_norm_le_one c μ j id measurable_id a l)
        (guardFrameAverageOp_norm_le_one c μ j (fun Q => -Q) measurable_frameNeg a l))) (by norm_num)
    _ = 1 := by norm_num

private theorem signedFrameOp_positive {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n) :
    (signedFrameOp c μ j a l).IsPositive :=
  ((guardFrameAverageOp_positive c μ j id measurable_id a l).add
    (guardFrameAverageOp_positive c μ j (fun Q => -Q) measurable_frameNeg a l)).smul_of_nonneg
      (by exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num))

private theorem signedFrameOp_apply {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    (signedFrameOp c μ j a l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => ∫ Q, (Guard.average c j Q v a k l + Guard.average c j (-Q) v a k l) / 2 ∂μ := by
  let f := hv.toLp (fun k => v k l)
  let u := guardFrameAverageOp c μ j id measurable_id a l f
  let w := guardFrameAverageOp c μ j (fun Q => -Q) measurable_frameNeg a l f
  have hU := guardFrameAverageOp_apply_toLp_ae c μ j id measurable_id a l v hv
  have hW := guardFrameAverageOp_apply_toLp_ae c μ j (fun Q => -Q) measurable_frameNeg a l v hv
  filter_upwards [Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (u + w), Lp.coeFn_add u w, hU, hW,
    frameRow_integrable_ae c μ j id measurable_id a l v hv,
    frameRow_integrable_ae c μ j (fun Q => -Q) measurable_frameNeg a l v hv] with k hs ha hu hw hi hj
  change (((1 / 2 : ℝ) : ℂ) • (u + w)) k = _
  change u k = (∫ Q, Guard.average c j Q v a k l ∂μ) at hu
  change w k = (∫ Q, Guard.average c j (-Q) v a k l ∂μ) at hw
  change Integrable (fun Q => Guard.average c j Q v a k l) μ at hi
  rw [hs]
  change ((1 / 2 : ℝ) : ℂ) * (u + w) k = _
  rw [ha]
  change ((1 / 2 : ℝ) : ℂ) * (u k + w k) = _
  rw [hu, hw, integral_div, integral_add hi hj]
  push_cast
  ring

/-- The full normalized sum over all ordered triples on a fixed shell and spin component. -/
def guardTriplesOp (n : ℕ) (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (l : Spins n) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  ((1 / (r j) ^ 6 : ℝ) : ℂ) • ∑ a : Fin 3 ↪ Fin n, signedFrameOp c μ j a l

theorem guardTriplesOp_norm_le (n : ℕ) (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (l : Spins n) : ‖guardTriplesOp n c μ j l‖ ≤ (Fintype.card (Fin 3 ↪ Fin n) : ℝ) / (r j)^6 := by
  have hr : 0 ≤ (r j)^6 := by unfold r; positivity
  unfold guardTriplesOp
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hr)]
  calc
    _ ≤ (1 / (r j)^6) * ∑ a : Fin 3 ↪ Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => signedFrameOp_norm c μ j a l))
      (one_div_nonneg.mpr hr)
    _ = _ := by simp [div_eq_mul_inv, mul_comm]

theorem guardTriplesOp_positive (n : ℕ) (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (l : Spins n) : (guardTriplesOp n c μ j l).IsPositive := by
  have hr : 0 ≤ (1 / (r j)^6 : ℝ) := by unfold r; positivity
  exact (ContinuousLinearMap.isPositive_sum Finset.univ
    (fun a _ => signedFrameOp_positive c μ j a l)).smul_of_nonneg (by exact_mod_cast hr)

theorem guardTriplesOp_selfAdjoint (n : ℕ) (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (l : Spins n) : IsSelfAdjoint (guardTriplesOp n c μ j l) :=
  (guardTriplesOp_positive n c μ j l).isSelfAdjoint

/-- The bounded shell operator has the exact prescribed ordered action for every L² representative. -/
theorem guardTriplesOp_apply_toLp_ae {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (l : Spins n) (v : Sector n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    (guardTriplesOp n c μ j l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.triples c μ j v k l := by
  let f := hv.toLp (fun k => v k l)
  let u (a : Fin 3 ↪ Fin n) := signedFrameOp c μ j a l f
  have hu := eventuallyEq_sum (s := Finset.univ) (fun a _ => signedFrameOp_apply c μ j a l v hv)
  filter_upwards [Lp.coeFn_smul ((1 / (r j)^6 : ℝ) : ℂ) (∑ a, u a),
    Lp.coeFn_finsetSum Finset.univ u, hu] with k hs ha hu
  simp only [guardTriplesOp, smul_apply, sum_apply]
  change (((1 / (r j)^6 : ℝ) : ℂ) • ∑ a, u a) k = _
  rw [hs]
  change ((1 / (r j)^6 : ℝ) : ℂ) * (∑ a, u a) k = _
  rw [ha, hu]
  have hcast : ((1 / (r j)^6 : ℝ) : ℂ) = ((r j : ℂ)^6)⁻¹ := by
    push_cast
    exact one_div _
  rw [hcast]
  simp only [Finset.sum_apply, Guard.triples, div_eq_mul_inv, mul_comm]

/-- The operator using the normalized Haar rotation measure prescribed by the frame construction. -/
def guardTriplesHaarOp (n : ℕ) (c : Constants) (j : ℕ) (l : Spins n) :
    GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  letI := frameMeasure_frames.1
  guardTriplesOp n c frameMeasure j l

theorem guardTriplesHaarOp_apply_toLp_ae {n : ℕ} (c : Constants) (j : ℕ) (l : Spins n)
    (v : Sector n) (hv : MemLp (fun k => v k l) 2 volume) :
    (guardTriplesHaarOp n c j l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.triples c frameMeasure j v k l :=
  letI := frameMeasure_frames.1
  guardTriplesOp_apply_toLp_ae c frameMeasure j l v hv


end QG.Scalar.Fields
