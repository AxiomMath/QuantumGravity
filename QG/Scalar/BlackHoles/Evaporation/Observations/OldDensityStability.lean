import QG.Scalar.BlackHoles.Evaporation.Observations.HistoryDensity
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Stability of the measured raw old density under a change of the terminal view. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexOrder ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.BH.IdleLaw

open private historyKernel historyKernel_measurable historyKernel_integrable historyMiddleSwap
  historyMiddleSwap_preserving history_ev_nonneg history_ev_bound HistoryFibre historyFibreMeasure
  historyAgeAssoc from QG.Scalar.BlackHoles.Evaporation.Observations.HistoryDensity

private theorem oldDensity_pull_nonneg {H K : Hilbert} (L : Channel H K) {Q : Op K}
    (hQ : 0 ≤ Q) : 0 ≤ L.pull Q := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have h := L.cp 1 (fun _ _ => Q) (fun v => by
    simpa using (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).inner_nonneg_right (v 0))
      (fun _ => u)
  have hd : 0 ≤ ⟪u, (L.pull Q) u⟫_ℂ := by simpa using h
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hd
  have him' : (⟪(L.pull Q) u, u⟫_ℂ).im = 0 := by
    have hswap := inner_im_symm (𝕜 := ℂ) ((L.pull Q) u) u
    change (⟪(L.pull Q) u, u⟫_ℂ).im = -(⟪u, (L.pull Q) u⟫_ℂ).im at hswap
    rw [hswap, ← him, neg_zero]
  exact ⟨Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using him'.symm),
    (inner_re_symm (𝕜 := ℂ) ((L.pull Q) u) u).symm ▸ hre⟩

private theorem oldDensity_expectation_variation {H : Hilbert} {Q : Op H} (hQ : 0 ≤ Q)
    (u v : H.E) :
    ‖(ev u Q).re - (ev v Q).re‖ ≤
      (Real.sqrt (ev u Q).re + Real.sqrt (ev v Q).re) * Real.sqrt (ev (u-v) Q).re := by
  let S := CFC.sqrt Q
  have hS : S.adjoint = S := (CFC.sqrt_nonneg Q).isSelfAdjoint.adjoint_eq
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ
  have hroot (w : H.E) : ‖S w‖ = Real.sqrt (ev w Q).re := by
    rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right, hS]
    change Real.sqrt (ev w (S * S)).re = _
    rw [hSS]
  have hsq (w : H.E) : (ev w Q).re = ‖S w‖ ^ 2 := by
    rw [hroot, Real.sq_sqrt (history_ev_nonneg hQ w)]
  rw [← hroot u, ← hroot v, ← hroot (u-v), hsq u, hsq v, map_sub, Real.norm_eq_abs,
    show ‖S u‖ ^ 2 - ‖S v‖ ^ 2 = (‖S u‖ + ‖S v‖)*(‖S u‖ - ‖S v‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

private theorem oldDensity_expectation_variation_op {H : Hilbert} {Q : Op H} (hQ : 0 ≤ Q)
    {M : ℝ} (hM : ‖Q‖ ≤ M) (u v : H.E) :
    ‖(ev u Q).re - (ev v Q).re‖ ≤ M * ((‖u‖ + ‖v‖) * ‖u-v‖) := by
  have hM₀ := (norm_nonneg Q).trans hM
  have hs (w : H.E) : Real.sqrt (ev w Q).re ≤ Real.sqrt M * ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul hM₀]
    have h := history_ev_bound hM w
    rw [Real.norm_of_nonneg (history_ev_nonneg hQ w)] at h
    exact Real.sqrt_le_sqrt h
  refine (oldDensity_expectation_variation hQ u v).trans ?_
  calc
    _ ≤ (Real.sqrt M * ‖u‖ + Real.sqrt M * ‖v‖) * (Real.sqrt M * ‖u-v‖) :=
      mul_le_mul (add_le_add (hs u) (hs v)) (hs (u-v)) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← mul_add, mul_mul_mul_comm, Real.mul_self_sqrt hM₀]

private theorem oldDensity_mul_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hu₀ : ∀ z, 0 ≤ u z) (hv₀ : ∀ z, 0 ≤ v z) (hw₀ : ∀ z, 0 ≤ w z) :
    Integrable (fun z => (u z + v z) * w z) μ ∧
    (∫ z, (u z + v z) * w z ∂μ) ≤
      (Real.sqrt (∫ z, u z ^ 2 ∂μ) + Real.sqrt (∫ z, v z ^ 2 ∂μ)) *
        Real.sqrt (∫ z, w z ^ 2 ∂μ) := by
  have hiu : Integrable (fun z => u z * w z) μ := hu.integrable_mul hw
  have hiv : Integrable (fun z => v z * w z) μ := hv.integrable_mul hw
  have hCS {f : α → ℝ} (hf : MemLp f 2 μ) (hf₀ : ∀ z, 0 ≤ f z) :
      (∫ z, f z * w z ∂μ) ≤ Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, w z ^ 2 ∂μ) := by
    have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
    have hw' : MemLp w (ENNReal.ofReal 2) μ := by simpa using hw
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall hf₀) (Eventually.of_forall hw₀) hf' hw'
  have hsum : Integrable (fun z => u z * w z + v z * w z) μ := hiu.add hiv
  refine ⟨hsum.congr (.of_forall fun z => (add_mul _ _ _).symm), ?_⟩
  simp_rw [add_mul]
  rw [integral_add hiu hiv]
  exact add_le_add (hCS hu hu₀) (hCS hv hv₀)

/-- The L² size of a chosen representative in its original measure. -/
def oldDensityL2Size {α V : Type*} [MeasurableSpace α] [Norm V]
    (μ : Measure α) (u : α → V) : ℝ :=
  Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ)

/-- Raw age and distance density of a view with fibre measure `μ`. -/
def oldDensityFromView {H K : Hilbert} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (L : Channel H K) (P : ℝ → Op K) (ψ : ℝ × E → H.E) (a d : ℝ) : ℝ :=
  ∫ y, historyKernel L P ψ ((a, y), d) ∂μ

section View

variable {H K : Hilbert} {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
  (L : Channel H K) (P : ℝ → Op K) {ψ φ : ℝ × E → H.E}

local notation "μa" => Measure.prod (volume : Measure ℝ) μ

private theorem oldDensity_measurable (hψ : StronglyMeasurable ψ) (hP : Continuous P) :
    Measurable (Function.uncurry (oldDensityFromView μ L P ψ)) :=
  ((historyKernel_measurable L P ψ hψ hP).comp_measurable
    (historyMiddleSwap (E := E)).measurable).integral_prod_right'.measurable

private theorem oldDensity_kernel_integral_bound (u : ℝ × E → H.E)
    (hu : Integrable (fun z => ‖u z‖ ^ 2) μa) (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d)
    {C : ℝ} (hC : 0 ≤ C) (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2)
    (hi : Integrable (historyKernel L P u) ((μa).prod volume)) :
    (∫ z, historyKernel L P u z ∂((μa).prod volume)) ≤ C * ∫ z, ‖u z‖ ^ 2 ∂μa := by
  rw [integral_prod _ hi, ← integral_const_mul]
  exact integral_mono hi.integral_prod_left (hu.const_mul C) fun z =>
    (historyChannel_integrals L P hPcont hP hC hwhole (u z)).2.2.1

/-- Whole-distance L¹ stability, with the same constant as the whole-distance bound
on the original optical forms. -/
theorem oldDensityFromView_stability (hψ : StronglyMeasurable ψ) (hφ : StronglyMeasurable φ)
    (hψ₂ : MemLp ψ 2 μa) (hφ₂ : MemLp φ 2 μa)
    (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ u, Integrable (fun d => (ev u (P d)).re) ∧
      (∫ d, (ev u (P d)).re) ≤ C * ‖u‖ ^ 2) :
    Integrable (fun z : ℝ × ℝ => oldDensityFromView μ L P ψ z.1 z.2 -
      oldDensityFromView μ L P φ z.1 z.2) ∧
    (∫ z : ℝ × ℝ, ‖oldDensityFromView μ L P ψ z.1 z.2 -
      oldDensityFromView μ L P φ z.1 z.2‖) ≤
      C * ((oldDensityL2Size μa ψ + oldDensityL2Size μa φ) * oldDensityL2Size μa (ψ-φ)) := by
  let ν := (μa).prod (volume : Measure ℝ)
  let u (z : (ℝ × E) × ℝ) := historyKernel L P ψ z
  let v (z : (ℝ × E) × ℝ) := historyKernel L P φ z
  let w (z : (ℝ × E) × ℝ) := historyKernel L P (ψ-φ) z
  have hψsq := (memLp_two_iff_integrable_sq_norm hψ₂.aestronglyMeasurable).mp hψ₂
  have hφsq := (memLp_two_iff_integrable_sq_norm hφ₂.aestronglyMeasurable).mp hφ₂
  have hdiff := hψ₂.sub hφ₂
  have hdsq := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hu : Integrable u ν := historyKernel_integrable L P ψ hψ hψsq hPcont hP hC hwhole
  have hv : Integrable v ν := historyKernel_integrable L P φ hφ hφsq hPcont hP hC hwhole
  have hw : Integrable w ν := historyKernel_integrable L P (ψ-φ) (hψ.sub hφ) hdsq hPcont hP hC hwhole
  have hQ (d : ℝ) := oldDensity_pull_nonneg L (hP d)
  have hu₀ (z) : 0 ≤ u z := history_ev_nonneg (hQ z.2) _
  have hv₀ (z) : 0 ≤ v z := history_ev_nonneg (hQ z.2) _
  have hw₀ (z) : 0 ≤ w z := history_ev_nonneg (hQ z.2) _
  have hsqrt {f : ((ℝ × E) × ℝ) → ℝ} (hf : Integrable f ν) (hf₀ : ∀ z, 0 ≤ f z) :
      MemLp (Real.sqrt ∘ f) 2 ν := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr ?_
    exact hf.congr (.of_forall fun z => (Real.sq_sqrt (hf₀ z)).symm)
  obtain ⟨hprod, hCS⟩ := oldDensity_mul_integral (hsqrt hu hu₀) (hsqrt hv hv₀) (hsqrt hw hw₀)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hh {f : ((ℝ × E) × ℝ) → ℝ} (hf₀ : ∀ z, 0 ≤ f z) :
      (∫ z, (Real.sqrt ∘ f) z ^ 2 ∂ν) = ∫ z, f z ∂ν :=
    integral_congr_ae (.of_forall fun z => Real.sq_sqrt (hf₀ z))
  rw [hh hu₀, hh hv₀, hh hw₀] at hCS
  have hmass (f : ℝ × E → H.E) (hf : Integrable (fun z => ‖f z‖ ^ 2) μa)
      (hi : Integrable (historyKernel L P f) ν) :
      Real.sqrt (∫ z, historyKernel L P f z ∂ν) ≤ Real.sqrt C * oldDensityL2Size μa f := by
    rw [oldDensityL2Size, ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (oldDensity_kernel_integral_bound L P f hf hPcont hP hC hwhole hi)
  have hs := historyMiddleSwap_preserving (μ := μ)
  have hu' := hs.integrable_comp_of_integrable hu
  have hv' := hs.integrable_comp_of_integrable hv
  have hi := (hu.sub hv).norm
  have hi' := hs.integrable_comp_of_integrable hi
  refine ⟨hu'.integral_prod_left.sub hv'.integral_prod_left, ?_⟩
  calc
    _ ≤ ∫ z : ℝ × ℝ, ∫ y, ‖u (historyMiddleSwap (z, y)) - v (historyMiddleSwap (z, y))‖ ∂μ := by
      apply integral_mono_ae (hu'.integral_prod_left.sub hv'.integral_prod_left).norm hi'.integral_prod_left
      filter_upwards [hu'.prod_right_ae, hv'.prod_right_ae] with z hzu hzv
      have hnorm := norm_integral_le_integral_norm (μ := μ)
        (fun y => (u ∘ historyMiddleSwap) (z, y) - (v ∘ historyMiddleSwap) (z, y))
      rw [integral_sub hzu hzv] at hnorm
      exact hnorm
    _ = ∫ z, ‖u z - v z‖ ∂ν := by
      calc
        _ = ∫ q, ((fun z => ‖(u-v) z‖) ∘ historyMiddleSwap) q
            ∂(((volume : Measure ℝ).prod volume).prod μ) := (integral_prod _ hi').symm
        _ = _ := hs.integral_comp historyMiddleSwap.measurableEmbedding
          (fun z : (ℝ × E) × ℝ => ‖u z - v z‖)
    _ ≤ ∫ z, ((Real.sqrt ∘ u) z + (Real.sqrt ∘ v) z) * (Real.sqrt ∘ w) z ∂ν :=
      integral_mono hi hprod fun z => oldDensity_expectation_variation (hQ z.2) (ψ z.1) (φ z.1)
    _ ≤ _ := hCS
    _ ≤ (Real.sqrt C * oldDensityL2Size μa ψ + Real.sqrt C * oldDensityL2Size μa φ) *
        (Real.sqrt C * oldDensityL2Size μa (ψ-φ)) :=
      mul_le_mul (add_le_add (hmass ψ hψsq hu) (hmass φ hφsq hv)) (hmass (ψ-φ) hdsq hw)
        (Real.sqrt_nonneg _) (by unfold oldDensityL2Size; positivity)
    _ = _ := by rw [← mul_add, mul_mul_mul_comm, Real.mul_self_sqrt hC]

/-- A single integrable age envelope controls the perturbation at all distances
on one full-measure set of ages. -/
theorem oldDensityFromView_stability_envelope (hψ : StronglyMeasurable ψ) (hφ : StronglyMeasurable φ)
    (hψ₂ : MemLp ψ 2 μa) (hφ₂ : MemLp φ 2 μa) (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d)
    {M : ℝ} (hM : ∀ d, ‖P d‖ ≤ M) :
    ∃ e : ℝ → ℝ, Integrable e ∧
      (∫ a, e a) ≤ M * ((oldDensityL2Size μa ψ + oldDensityL2Size μa φ) * oldDensityL2Size μa (ψ-φ)) ∧
      (∀ᵐ a ∂volume, ∀ d, ‖oldDensityFromView μ L P ψ a d - oldDensityFromView μ L P φ a d‖ ≤ e a) ∧
      ∀ d : ℝ → ℝ, Measurable d →
        Integrable (fun a => oldDensityFromView μ L P ψ a (d a) - oldDensityFromView μ L P φ a (d a)) ∧
        (∫ a, ‖oldDensityFromView μ L P ψ a (d a) - oldDensityFromView μ L P φ a (d a)‖) ≤
          M * ((oldDensityL2Size μa ψ + oldDensityL2Size μa φ) * oldDensityL2Size μa (ψ-φ)) := by
  let g (z : ℝ × E) := (‖ψ z‖ + ‖φ z‖) * ‖(ψ-φ) z‖
  let e (a : ℝ) := M * ∫ y, g (a, y) ∂μ
  have hM₀ : 0 ≤ M := (norm_nonneg (P 0)).trans (hM 0)
  obtain ⟨hg, hgb⟩ := oldDensity_mul_integral hψ₂.norm hφ₂.norm (hψ₂.sub hφ₂).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have he : Integrable e := hg.integral_prod_left.const_mul M
  have hb : ∀ᵐ a ∂volume, ∀ d,
      ‖oldDensityFromView μ L P ψ a d - oldDensityFromView μ L P φ a d‖ ≤ e a := by
    have hψsq := (memLp_two_iff_integrable_sq_norm hψ₂.aestronglyMeasurable).mp hψ₂
    have hφsq := (memLp_two_iff_integrable_sq_norm hφ₂.aestronglyMeasurable).mp hφ₂
    filter_upwards [hψsq.prod_right_ae, hφsq.prod_right_ae, hg.prod_right_ae] with a haψ haφ hag
    intro d
    have hQ := oldDensity_pull_nonneg L (hP d)
    have hQnorm := (QG.Witness.pullNorm L.toOperation (P d)).trans (hM d)
    have hfibre (f : ℝ × E → H.E) (hf : StronglyMeasurable f)
        (hsq : Integrable (fun y => ‖f (a, y)‖ ^ 2) μ) :
        Integrable (fun y => historyKernel L P f ((a, y), d)) μ := by
      refine (hsq.const_mul M).mono' ?_ (.of_forall fun y => history_ev_bound hQnorm (f (a, y)))
      exact ((historyKernel_measurable L P f hf hPcont).comp_measurable
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable
    have hψa := hfibre ψ hψ haψ
    have hφa := hfibre φ hφ haφ
    rw [oldDensityFromView, oldDensityFromView, ← integral_sub hψa hφa]
    apply (norm_integral_le_integral_norm _).trans
    rw [show e a = M * ∫ y, g (a, y) ∂μ from rfl, ← integral_const_mul]
    exact integral_mono (hψa.sub hφa).norm (hag.const_mul M) fun y =>
      oldDensity_expectation_variation_op hQ hQnorm (ψ (a, y)) (φ (a, y))
  have he_bound : (∫ a, e a) ≤
      M * ((oldDensityL2Size μa ψ + oldDensityL2Size μa φ) * oldDensityL2Size μa (ψ-φ)) := by
    change (∫ a, M * ∫ y, g (a, y) ∂μ) ≤ _
    rw [integral_const_mul, ← integral_prod _ hg]
    exact mul_le_mul_of_nonneg_left hgb hM₀
  refine ⟨e, he, he_bound, hb, ?_⟩
  intro d hd
  have hdom := hb.mono fun a ha => ha (d a)
  have hi := he.mono' (((oldDensity_measurable L P hψ hPcont).sub
    (oldDensity_measurable L P hφ hPcont)).comp (measurable_id.prodMk hd)).aestronglyMeasurable hdom
  exact ⟨hi, (integral_mono_ae hi.norm he hdom).trans he_bound⟩

end View

section Terminal

open QG.ScalarModel.BH (Barrier Radius Letters)

private def oldDensity_terminalRep {H : Hilbert} {ν : Measure Mat3}
    (u : Lp H.E 2 (terminalMeasure ν)) : ℝ × HistoryFibre → H.E :=
  (Lp.aestronglyMeasurable u).mk u ∘ MeasurableEquiv.prodAssoc.symm

private theorem oldDensity_terminalRep_measurable {H : Hilbert} {ν : Measure Mat3}
    (u : Lp H.E 2 (terminalMeasure ν)) : StronglyMeasurable (oldDensity_terminalRep u) :=
  (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.comp_measurable
    MeasurableEquiv.prodAssoc.symm.measurable

private theorem oldDensity_terminalRep_ae {H : Hilbert} {ν : Measure Mat3} [SFinite ν]
    (u : Lp H.E 2 (terminalMeasure ν)) :
    oldDensity_terminalRep u =ᵐ[(volume : Measure ℝ).prod (historyFibreMeasure ν)]
      u ∘ MeasurableEquiv.prodAssoc.symm :=
  ((historyAgeAssoc ν).symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae
    (Lp.aestronglyMeasurable u).ae_eq_mk.symm

private theorem oldDensity_terminalRep_memLp {H : Hilbert} {ν : Measure Mat3} [SFinite ν]
    (u : Lp H.E 2 (terminalMeasure ν)) :
    MemLp (oldDensity_terminalRep u) 2 ((volume : Measure ℝ).prod (historyFibreMeasure ν)) :=
  (MemLp.ae_eq (Lp.aestronglyMeasurable u).ae_eq_mk (Lp.memLp u)).comp_measurePreserving
    ((historyAgeAssoc ν).symm MeasurableEquiv.prodAssoc)

private theorem oldDensity_terminalRep_size {H : Hilbert} {ν : Measure Mat3} [SFinite ν]
    (u : Lp H.E 2 (terminalMeasure ν)) :
    oldDensityL2Size ((volume : Measure ℝ).prod (historyFibreMeasure ν)) (oldDensity_terminalRep u) = ‖u‖ := by
  have hu : ‖u‖^2 = ∫ z, ‖u z‖^2 ∂terminalMeasure ν := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
    exact integral_congr_ae (.of_forall fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm)
  unfold oldDensityL2Size
  rw [integral_congr_ae ((oldDensity_terminalRep_ae u).mono fun _ hz => by rw [hz])]
  simp only [Function.comp_apply]
  rw [((historyAgeAssoc ν).symm MeasurableEquiv.prodAssoc).integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun z => ‖u z‖^2), ← hu,
    Real.sqrt_sq (norm_nonneg _)]

private theorem oldDensity_terminalRep_difference_size {H : Hilbert} {ν : Measure Mat3} [SFinite ν]
    (u v : Lp H.E 2 (terminalMeasure ν)) :
    oldDensityL2Size ((volume : Measure ℝ).prod (historyFibreMeasure ν))
      (oldDensity_terminalRep u - oldDensity_terminalRep v) = ‖u-v‖ := by
  rw [← oldDensity_terminalRep_size (u-v)]
  unfold oldDensityL2Size
  congr 1
  apply integral_congr_ae
  have hs := ((historyAgeAssoc ν).symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving
  filter_upwards [oldDensity_terminalRep_ae u, oldDensity_terminalRep_ae v,
    oldDensity_terminalRep_ae (u-v), hs.ae (Lp.coeFn_sub u v)] with z hu hv huv hsub
  simp only [Pi.sub_apply, Function.comp_apply] at hu hv huv hsub ⊢
  rw [hu, hv, huv, hsub]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L₀ : Chart D} {N : Link D L₀}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}

/-- The canonical raw read with a replacement view on the same terminal space. -/
def historyRawDensityForView (s : Live B) (P : ℝ → Op x.H)
    (u : Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ)) : ℝ → ℝ → ℝ :=
  oldDensityFromView (historyFibreMeasure (T.atKey s).frame.μ) (T.atKey s).join.joint.left P
    (oldDensity_terminalRep u)

/-- The measured raw density is stable in joint age and distance L¹ on the
original terminal fibre. -/
theorem historyRawDensity_stability (Z : Sorted N A i h) (s : Live B) (v : Letters.E)
    (P : ℝ → Op x.H) (u : Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ))
    (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d) {C : ℝ} (hC : 0 ≤ C)
    (hwhole : ∀ w, Integrable (fun d => (ev w (P d)).re) ∧
      (∫ d, (ev w (P d)).re) ≤ C * ‖w‖ ^ 2) :
    Integrable (fun z : ℝ × ℝ => historyRawDensity Z s v P z.1 z.2 -
      historyRawDensityForView s P u z.1 z.2) ∧
    (∫ z : ℝ × ℝ, ‖historyRawDensity Z s v P z.1 z.2 - historyRawDensityForView s P u z.1 z.2‖) ≤
      C * ((‖Z.view s (Z.state v)‖ + ‖u‖) * ‖Z.view s (Z.state v) - u‖) := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  let : SFinite (historyFibreMeasure (T.atKey s).frame.μ) := by unfold historyFibreMeasure; infer_instance
  let v₀ := Z.view s (Z.state v)
  have hstab := oldDensityFromView_stability (T.atKey s).join.joint.left P
    (oldDensity_terminalRep_measurable v₀) (oldDensity_terminalRep_measurable u)
    (oldDensity_terminalRep_memLp v₀) (oldDensity_terminalRep_memLp u) hPcont hP hC hwhole
  rw [oldDensity_terminalRep_size, oldDensity_terminalRep_size, oldDensity_terminalRep_difference_size] at hstab
  exact hstab

/-- At every measurable age-dependent raw distance the canonical perturbation has
an integrable age norm, with the uniform operator bound. -/
theorem historyRawDensity_stability_at_distance (Z : Sorted N A i h) (s : Live B) (v : Letters.E)
    (P : ℝ → Op x.H) (u : Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ))
    (hPcont : Continuous P) (hP : ∀ d, 0 ≤ P d) {M : ℝ} (hM : ∀ d, ‖P d‖ ≤ M) :
    ∃ e : ℝ → ℝ, Integrable e ∧
      (∫ a, e a) ≤ M * ((‖Z.view s (Z.state v)‖ + ‖u‖) * ‖Z.view s (Z.state v) - u‖) ∧
      (∀ᵐ a ∂volume, ∀ d, ‖historyRawDensity Z s v P a d - historyRawDensityForView s P u a d‖ ≤ e a) ∧
      ∀ d : ℝ → ℝ, Measurable d →
        Integrable (fun a => historyRawDensity Z s v P a (d a) - historyRawDensityForView s P u a (d a)) ∧
        (∫ a, ‖historyRawDensity Z s v P a (d a) - historyRawDensityForView s P u a (d a)‖) ≤
          M * ((‖Z.view s (Z.state v)‖ + ‖u‖) * ‖Z.view s (Z.state v) - u‖) := by
  let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
  let : SFinite (historyFibreMeasure (T.atKey s).frame.μ) := by unfold historyFibreMeasure; infer_instance
  let v₀ := Z.view s (Z.state v)
  have hstab := oldDensityFromView_stability_envelope (T.atKey s).join.joint.left P
    (oldDensity_terminalRep_measurable v₀) (oldDensity_terminalRep_measurable u)
    (oldDensity_terminalRep_memLp v₀) (oldDensity_terminalRep_memLp u) hPcont hP hM
  rw [oldDensity_terminalRep_size, oldDensity_terminalRep_size, oldDensity_terminalRep_difference_size] at hstab
  exact hstab

end Terminal

end QG.Scalar.Evaporation
