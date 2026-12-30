import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval
import Mathlib.Probability.Kernel.Representation

/-! Normal states for probability mixtures of physical Hilbert-space columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal unitInterval

namespace QG.Scalar.Geometry

open ScalarModel QG.Scalar.Records

private abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem unitInterval_lt : (0 : ℝ) < 1 := zero_lt_one

private abbrev Columns (H : Hilbert) := Lp H.E 2 intervalMeasure

private def columnFourier (H : Hilbert) (f : Columns H) : lp (fun _ : ℤ => H.E) 2 :=
  ⟨clockColumnCoeffOn unitInterval_lt f, memℓp_gen (by
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
      (hasSum_sq_clockColumnCoeffOn unitInterval_lt (Lp.memLp f)).summable)⟩

private def phase (n : ℤ) (t : ℝ) : ℂ :=
  fourier (-n) (t : AddCircle ((1 : ℝ) - 0))

private theorem phase_integrable {H : Hilbert} {f : ℝ → H.E} (hf : MemLp f 2 intervalMeasure)
    (n : ℤ) : Integrable (fun t => phase n t • f t) intervalMeasure :=
  (hf.integrable (by norm_num)).bdd_smul 1
    (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' ((1 : ℝ) - 0))).aestronglyMeasurable)
    (ae_of_all _ (fun _ => by rw [phase, fourier_apply, Circle.norm_coe]))

private theorem columnFourier_apply {H : Hilbert} (f : Columns H) (n : ℤ) :
    columnFourier H f n = ∫ t, phase n t • f t ∂intervalMeasure := by
  change clockColumnCoeffOn unitInterval_lt f n = _
  simp only [clockColumnCoeffOn, fourierCoeffOn_eq_integral, sub_zero, Real.sqrt_one,
    one_smul, div_one, intervalIntegral.integral_of_le unitInterval_lt.le, phase, intervalMeasure]

private theorem columnFourier_comp {H : Hilbert} (L : Op H) (f : Columns H) (n : ℤ) :
    columnFourier H (L.compLp f) n = L (columnFourier H f n) := by
  rw [columnFourier_apply, columnFourier_apply]
  calc
    _ = ∫ t, L (phase n t • f t) ∂intervalMeasure := by
      apply integral_congr_ae
      filter_upwards [L.coeFn_compLp f] with t ht
      rw [ht, L.map_smul]
    _ = _ := (L.restrictScalars ℝ).integral_comp_comm (phase_integrable (Lp.memLp f) n)

private theorem columnFourier_norm {H : Hilbert} (f : Columns H) :
    ‖columnFourier H f‖ = ‖f‖ := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (columnFourier H f)
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  have hsq : ‖columnFourier H f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      _ = ∫ t, ‖f t‖ ^ 2 ∂intervalMeasure :=
        h.unique (by
          simpa only [intervalIntegral.integral_of_le unitInterval_lt.le, intervalMeasure, columnFourier] using
            hasSum_sq_clockColumnCoeffOn unitInterval_lt (Lp.memLp f))
      _ = _ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
        simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        rw [integral_ofReal, RCLike.ofReal_re]
  nlinarith only [hsq, norm_nonneg (columnFourier H f), norm_nonneg f]

private def columnFourierIso (H : Hilbert) :
    Columns H →ₗᵢ[ℂ] lp (fun _ : ℤ => H.E) 2 where
  toFun := columnFourier H
  map_add' f g := by
    ext n
    change columnFourier H (f + g) n = columnFourier H f n + columnFourier H g n
    rw [columnFourier_apply, columnFourier_apply, columnFourier_apply, ← integral_add
      (phase_integrable (Lp.memLp f) n) (phase_integrable (Lp.memLp g) n)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with t ht
    rw [ht, Pi.add_apply, smul_add]
  map_smul' c f := by
    ext n
    change columnFourier H (c • f) n = c • columnFourier H f n
    rw [columnFourier_apply, columnFourier_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with t ht
    rw [ht, Pi.smul_apply, smul_comm]
  norm_map' := columnFourier_norm

set_option maxHeartbeats 1000000 in
private theorem intervalState {H : Hilbert} (f : ℝ → H.E)
    (hf : MemLp f 2 intervalMeasure)
    (hn : ∀ᵐ t ∂intervalMeasure, ‖f t‖ = 1) :
    ∃ ρ : State H, ∀ L : Op H, ρ.read L = ∫ t, ⟪f t,L (f t)⟫_ℂ ∂intervalMeasure := by
  let F := hf.toLp f
  let w := columnFourierIso H F
  have hF : F =ᵐ[intervalMeasure] f := hf.coeFn_toLp
  have hμ : intervalMeasure.real Set.univ = 1 := by
    norm_num [intervalMeasure, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  have hnorm : ‖w‖ ^ 2 = 1 := by
    change ‖columnFourierIso H F‖ ^ 2 = 1
    rw [(columnFourierIso H).norm_map, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hInt : (∫ t, ⟪F t,F t⟫_ℂ ∂intervalMeasure) = 1 := by
      calc
        _ = ∫ _ : ℝ, (1 : ℂ) ∂intervalMeasure := by
          apply integral_congr_ae
          filter_upwards [hF,hn] with t ht ht'
          rw [ht, inner_self_eq_norm_sq_to_K, ht']
          norm_num
        _ = 1 := by simp [integral_const, hμ]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.one_re] using congrArg (RCLike.re (K := ℂ)) hInt
  let e := Equiv.intEquivNat.symm
  have hsum := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) w
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, hnorm] at hsum
  let ρ : State H := ⟨fun j => w (e j), e.hasSum_iff.mpr hsum⟩
  refine ⟨ρ, fun L => ?_⟩
  calc
    _ = ∑' n : ℤ, ⟪w n, L (w n)⟫_ℂ := e.tsum_eq _
    _ = ⟪columnFourierIso H F, columnFourierIso H (L.compLp F)⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      apply tsum_congr
      intro n
      rw [show columnFourierIso H (L.compLp F) n = L (w n) from columnFourier_comp L F n]
    _ = _ := by
      rw [(columnFourierIso H).inner_map_map, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hF, L.coeFn_compLp F] with t ht ht'
      rw [ht', ht]

/-- A probability mixture of unit columns on a standard Borel parameter
space defines a normal state on the original physical Hilbert space. -/
theorem exists_probabilityMixture {H : Hilbert} [MeasurableSpace H.E] [BorelSpace H.E] {X : Type}
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X → H.E) (hv : Measurable v) (hn : ∀ x, ‖v x‖ = 1) :
    ∃ ρ : State H, ∀ L : Op H, ρ.read L = ∫ x, ⟪v x,L (v x)⟫_ℂ ∂μ := by
  have : Nonempty X := (nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)).to_subtype.map Subtype.val
  obtain ⟨g, hg, hmap⟩ := μ.exists_measurable_map_eq
  let j := MeasurableEmbedding.subtype_coe (s := Icc (0 : ℝ) 1) measurableSet_Icc
  obtain ⟨f, hf, he⟩ := j.exists_measurable_extend (hv.comp hg) (fun _ => ⟨(0 : H.E)⟩)
  have hnorm : ∀ᵐ t ∂intervalMeasure, ‖f t‖ = 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
      with t ht
    exact (congrArg norm (congrFun he (⟨t,Ioc_subset_Icc_self ht⟩ : I))).trans (hn _)
  obtain ⟨ρ,hρ⟩ := intervalState f (MemLp.of_bound hf.aestronglyMeasurable 1
    (hnorm.mono fun _ ht => ht.le)) hnorm
  refine ⟨ρ, fun L => ?_⟩
  rw [hρ, show intervalMeasure = volume.restrict (Icc 0 1) from restrict_Ioc_eq_restrict_Icc,
    ← integral_subtype measurableSet_Icc, ← hmap, integral_map hg.aemeasurable]
  · exact integral_congr_ae (ae_of_all _ fun x => by
      have hx : f x.val = v (g x) := congrFun he x
      simp only [hx])
  · exact (hv.inner (L.continuous.measurable.comp hv)).aestronglyMeasurable

end QG.Scalar.Geometry
