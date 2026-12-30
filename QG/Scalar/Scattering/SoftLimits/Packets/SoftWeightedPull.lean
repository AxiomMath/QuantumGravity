import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Square-density pullbacks and their strong convergence on scalar L². -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {h : Y → ℝ} {φ : Y → X}

private theorem weightedPull_congr_ae (hh : Measurable h)
    (hp : MeasurePreserving φ (ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2))) μ)
    {f g : X → ℂ} (hfg : f =ᵐ[μ] g) :
    (fun y => (h y : ℂ) * f (φ y)) =ᵐ[ν] fun y => (h y : ℂ) * g (φ y) := by
  have hPull := hp.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [(ae_withDensity_iff (hh.pow_const 2).ennreal_ofReal).mp hPull] with y hy
  by_cases hz : h y = 0
  · simp [hz]
  · exact congrArg ((h y : ℂ) * ·) (hy (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hz)).ne')

private theorem weightedPull_memLp (hh : Measurable h)
    (hp : MeasurePreserving φ (ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2))) μ)
    (f : Lp ℂ 2 μ) :
    MemLp (fun y => (h y : ℂ) * f (φ y)) 2 ν ∧
      eLpNorm (fun y => (h y : ℂ) * f (φ y)) 2 ν = eLpNorm f 2 μ := by
  let g := (Lp.aestronglyMeasurable f).mk f
  have hg : Measurable g := (Lp.aestronglyMeasurable f).measurable_mk
  have hfg : (f : X → ℂ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  let H (y : Y) := (h y : ℂ) * g (φ y)
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hh).mul (hg.comp hp.measurable)
  have hEq := weightedPull_congr_ae hh hp hfg
  have hNorm : eLpNorm H 2 ν = eLpNorm g 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hH.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    let d (x : X) := ‖g x‖ₑ ^ 2
    have hd : Measurable d := hg.enorm.pow_const 2
    congr 1
    calc
      (∫⁻ y, ‖H y‖ₑ ^ 2 ∂ν) = ∫⁻ y, ENNReal.ofReal (h y ^ 2) * d (φ y) ∂ν := by
        apply lintegral_congr
        intro y
        dsimp only [H, d]
        rw [enorm_mul, mul_pow, ← enorm_pow, ← Complex.ofReal_pow]
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ∫⁻ y, d (φ y) ∂ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2)) :=
        (lintegral_withDensity_eq_lintegral_mul ν (hh.pow_const 2).ennreal_ofReal
          (hd.comp hp.measurable)).symm
      _ = ∫⁻ x, d x ∂μ := hp.lintegral_comp hd
  have hNorm' := (eLpNorm_congr_ae hEq).trans (hNorm.trans (eLpNorm_congr_ae hfg.symm))
  refine ⟨?_, hNorm'⟩
  rw [memLp_iff, hNorm']
  exact (Lp.memLp f).eLpNorm_lt_top

/-- Pulling back by a map that preserves the square-weighted measure, then
multiplying by the real weight, is a complex-linear isometry. -/
def softWeightedPull (hh : Measurable h)
    (hp : MeasurePreserving φ (ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2))) μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun f := (weightedPull_memLp hh hp f).1.toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(weightedPull_memLp hh hp (f + g)).1.coeFn_toLp,
      (weightedPull_memLp hh hp f).1.coeFn_toLp,
      (weightedPull_memLp hh hp g).1.coeFn_toLp,
      Lp.coeFn_add ((weightedPull_memLp hh hp f).1.toLp _) ((weightedPull_memLp hh hp g).1.toLp _),
      weightedPull_congr_ae hh hp (Lp.coeFn_add f g)] with y hAdd hf hg hDst hSrc
    rw [hAdd, hDst, Pi.add_apply, hf, hg, hSrc, Pi.add_apply, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(weightedPull_memLp hh hp (a • f)).1.coeFn_toLp,
      (weightedPull_memLp hh hp f).1.coeFn_toLp,
      Lp.coeFn_smul a ((weightedPull_memLp hh hp f).1.toLp _),
      weightedPull_congr_ae hh hp (Lp.coeFn_smul a f)] with y hSmul hf hDst hSrc
    simp only [RingHom.id_apply]
    rw [hSmul, hDst, Pi.smul_apply, hf, hSrc, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(weightedPull_memLp hh hp f).1.toLp (fun y => (h y : ℂ) * f (φ y))‖ = ‖f‖
    rw [Lp.norm_toLp, (weightedPull_memLp hh hp f).2, Lp.norm_def]

theorem softWeightedPull_ae (hh : Measurable h)
    (hp : MeasurePreserving φ (ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2))) μ)
    (f : Lp ℂ 2 μ) :
    (softWeightedPull hh hp f : Y → ℂ) =ᵐ[ν] fun y => (h y : ℂ) * f (φ y) :=
  (weightedPull_memLp hh hp f).1.coeFn_toLp

private theorem weightedPull_lintegral_norm_sq (f : Lp ℂ 2 ν) :
    (∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂ν) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hsq : (∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂ν) = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν :=
    lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsq, ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat]
  simpa only [ENNReal.rpow_two] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := (f : Y → ℂ)) (μ := ν)
      (by norm_num : (0 : ℝ) < 2))

private theorem weightedPull_tendsto_of_ae {u : ℕ → Lp ℂ 2 ν} {v : Lp ℂ 2 ν}
    (hNorm : ∀ n, ‖u n‖ = ‖v‖)
    (hAE : ∀ᵐ y ∂ν, Tendsto (fun n => u n y) atTop (𝓝 (v y))) :
    Tendsto u atTop (𝓝 v) := by
  by_cases hz : v = 0
  · have hu : ∀ n, u n = 0 := fun n => norm_eq_zero.mp (by simp [hNorm n, hz])
    rw [show u = (fun _ => 0) from funext hu, hz]
    exact tendsto_const_nhds
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have hs : ‖v + v‖ = 2 * ‖v‖ := by
    rw [← two_smul ℂ v, norm_smul]
    norm_num
  let G (n : ℕ) (y : Y) := ENNReal.ofReal (‖(u n + v) y‖ ^ 2)
  have hG : ∀ n, AEMeasurable (G n) ν := fun n =>
    ((Lp.aestronglyMeasurable (u n + v)).aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hAdd : ∀ᵐ y ∂ν, Tendsto (fun n => (u n + v) y) atTop (𝓝 ((v + v) y)) := by
    filter_upwards [hAE, ae_all_iff.mpr (fun n => Lp.coeFn_add (u n) v), Lp.coeFn_add v v]
      with y hy hn hlim
    rw [hlim, Pi.add_apply]
    exact (hy.add_const (v y)).congr (fun n => (hn n).symm)
  have hFatou : ENNReal.ofReal (4 * ‖v‖ ^ 2) ≤
      liminf (fun n => ENNReal.ofReal (‖u n + v‖ ^ 2)) atTop := by
    calc
      ENNReal.ofReal (4 * ‖v‖ ^ 2) =
          ∫⁻ y, ENNReal.ofReal (‖(v + v) y‖ ^ 2) ∂ν := by
        rw [weightedPull_lintegral_norm_sq, hs]
        ring_nf
      _ = ∫⁻ y, liminf (fun n => G n y) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hAdd] with y hy
        exact (ENNReal.tendsto_ofReal (hy.norm.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, G n y ∂ν) atTop := lintegral_liminf_le' hG
      _ = _ := by simp only [G, weightedPull_lintegral_norm_sq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : ENNReal.ofReal (4 * ‖v‖ ^ 2 - ε ^ 2) < ENNReal.ofReal (4 * ‖v‖ ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (sub_lt_self _ (sq_pos_of_pos hε))
  filter_upwards [eventually_lt_of_lt_liminf (hε'.trans_le hFatou)] with n hn
  have hLower : 4 * ‖v‖ ^ 2 - ε ^ 2 < ‖u n + v‖ ^ 2 := by
    by_contra! hle
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) hn
  have hPar := parallelogram_law_with_norm ℂ (u n) v
  rw [hNorm n] at hPar
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  linarith only [hLower, hPar]

/-- Pointwise convergence of the weights and maps gives strong convergence
of the induced isometries on every scalar L² input. -/
theorem softWeightedPull_tendsto [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
    [μ.WeaklyRegular] {hₙ : ℕ → Y → ℝ} {φₙ : ℕ → Y → X}
    (hh : Measurable h)
    (hp : MeasurePreserving φ (ν.withDensity (fun y => ENNReal.ofReal (h y ^ 2))) μ)
    (hhₙ : ∀ n, Measurable (hₙ n))
    (hpₙ : ∀ n, MeasurePreserving (φₙ n) (ν.withDensity (fun y => ENNReal.ofReal (hₙ n y ^ 2))) μ)
    (ht : ∀ y, Tendsto (fun n => hₙ n y) atTop (𝓝 (h y)))
    (hφ : ∀ y, Tendsto (fun n => φₙ n y) atTop (𝓝 (φ y)))
    (f : Lp ℂ 2 μ) :
    Tendsto (fun n => softWeightedPull (hhₙ n) (hpₙ n) f) atTop (𝓝 (softWeightedPull hh hp f)) := by
  let U (n : ℕ) := softWeightedPull (hhₙ n) (hpₙ n)
  let V := softWeightedPull hh hp
  let D := (Lp.boundedContinuousFunction ℂ 2 μ : Set (Lp ℂ 2 μ))
  have hD : Dense D := Lp.boundedContinuousFunction_dense ℂ μ (by norm_num)
  have hDense (v : Lp ℂ 2 μ) (hv : v ∈ D) :
      Tendsto (fun n => U n v) atTop (𝓝 (V v)) := by
    obtain ⟨g, hg⟩ := Lp.mem_boundedContinuousFunction_iff.mp hv
    have hvg : (v : X → ℂ) =ᵐ[μ] g.toContinuousMap := by
      simpa only [hg] using g.toContinuousMap.coeFn_toAEEqFun μ
    have hfₙ (n : ℕ) : (U n v : Y → ℂ) =ᵐ[ν] fun y => (hₙ n y : ℂ) * g (φₙ n y) :=
      (softWeightedPull_ae (hhₙ n) (hpₙ n) v).trans (weightedPull_congr_ae (hhₙ n) (hpₙ n) hvg)
    have hf : (V v : Y → ℂ) =ᵐ[ν] fun y => (h y : ℂ) * g (φ y) :=
      (softWeightedPull_ae hh hp v).trans (weightedPull_congr_ae hh hp hvg)
    apply weightedPull_tendsto_of_ae (fun n => ((U n).norm_map v).trans (V.norm_map v).symm)
    filter_upwards [ae_all_iff.mpr hfₙ, hf] with y hy hlim
    rw [hlim]
    have hw := Complex.continuous_ofReal.continuousAt.tendsto.comp (ht y)
    have hg' := g.continuous.continuousAt.tendsto.comp (hφ y)
    exact (hw.mul hg').congr (fun n => (hy n).symm)
  change Tendsto (fun n => U n f) atTop (𝓝 (V f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hD f) (ε / 3) (by positivity)
  have hconv := Metric.tendsto_nhds.mp (hDense g hg) (ε / 3) (by positivity)
  filter_upwards [hconv] with n hn
  have hdist := dist_triangle4 (U n f) (U n g) (V g) (V f)
  rw [(U n).isometry.dist_eq, V.isometry.dist_eq, dist_comm g f] at hdist
  linarith only [hdist, hfg, hn]

end QG.Scalar.Scattering
