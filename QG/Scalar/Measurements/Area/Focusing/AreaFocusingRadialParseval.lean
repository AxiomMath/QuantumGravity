import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRegularParseval
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration of fixed-radius Parseval over the original affine interval. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private smooth_scalar_line from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
open private profile_quotient_contDiff from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular

local instance focusingRadialSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingRadialCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

local instance focusingRadialCountableSpecies : Countable Species :=
  Function.Injective.countable (f := fun s : Species =>
    match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance focusingRadialCountableModeIndex : Countable ModeIndex := Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

private theorem radialVariation_continuous_extension {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (F : ℝ → Space3 → ℝ → V) (E : ℝ × Space3 × ℝ → V)
    (hE : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (B+η),
      E (a,n.val,r) = F a n.val r) :
    ∃ J : Angle × ℝ → V, ContinuousOn J (univ ×ˢ Icc 0 B) ∧
      ∀ n : Angle, ∀ t ∈ Ioc 0 B, J (n,t) = deriv (fun r => deriv (fun a => F a n.val r) 0) t := by
  let a : ℝ × Space3 × ℝ := (1,0,0)
  let d : ℝ × Space3 × ℝ := (0,0,1)
  let G (p : ℝ × Space3 × ℝ) := fderiv ℝ E p a
  let J (p : ℝ × Space3 × ℝ) := fderiv ℝ G p d
  let q (p : Angle × ℝ) : ℝ × Space3 × ℝ := (0,p.1.val,p.2)
  have hq : Continuous q :=
    continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hZero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith,hρ⟩
  have hExt (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) : ContDiffAt ℝ 3 E (q (n,r)) :=
    hE _ ⟨Ioo_subset_Icc_self hZero,n.property,hr⟩
  have hG (n : Angle) (r : ℝ) (hr : r ∈ Icc 0 B) : ContDiffAt ℝ 2 G (q (n,r)) :=
    ((hExt n r hr).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine ⟨J ∘ q, ?_, ?_⟩
  · intro p hp
    have hJ : ContDiffAt ℝ 1 J (q p) :=
      ((hG p.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (hJ.continuousAt.comp (f := q) hq.continuousAt).continuousWithinAt
  · intro n t ht
    have hLine : HasDerivAt (fun r => q (n,r)) d t :=
      (hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_const t n.val).prodMk (hasDerivAt_id' t))
    have hDeriv := smooth_scalar_line ((hG n t (Ioc_subset_Icc_self ht)).differentiableAt (by norm_num))
      hLine rfl
    have hNear : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 3 E (q (n,r)) :=
      hLine.continuousAt.tendsto.eventually ((hExt n t (Ioc_subset_Icc_self ht)).eventually (by norm_num))
    symm
    apply (hDeriv.congr_of_eventuallyEq ?_).deriv
    have ht' : t ∈ Ioo 0 (B+η) := ⟨ht.1,by linarith [ht.2]⟩
    filter_upwards [hNear,isOpen_Ioo.mem_nhds ht'] with r hrE hr
    have hAmp : HasDerivAt (fun v : ℝ => (v,n.val,r)) a 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (n.val,r))
    have h := smooth_scalar_line (hrE.differentiableAt (by norm_num)) hAmp rfl
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hZero] with v hv
    exact (hMatch v hv n r hr).symm

private theorem rayFocusingRadial_integral_of_angular_hasSum (c : Constants) (I : Band)
    (Y : Profile) (hY : smoothList Y I.range) (s : Angle → ℝ → ℝ) (A : Angle → ℝ → Mat3)
    (sExt : Angle × ℝ → ℝ) (AExt : Angle × ℝ → Mat3)
    (hsExt : ContinuousOn sExt (univ ×ˢ Icc 0 I.B))
    (hAExt : ContinuousOn AExt (univ ×ˢ Icc 0 I.B))
    (hs : ∀ n t, t ∈ Ioo 0 I.B → sExt (n,t) = s n t)
    (hA : ∀ n t, t ∈ Ioo 0 I.B → AExt (n,t) = A n t)
    (hParseval : ∀ t ∈ Ioo 0 I.B, HasSum (fun j => (deriv (fun r => Y j r / r) t)^2)
      (∫ n : Angle, rayFocusingQuadratic c (s n t) (A n t) ∂solid)) :
    let G := fun (n : Angle) (t : ℝ) => (I.B-t) * (t * rayFocusingQuadratic c (s n t) (A n t))
    let J := fun n => ∫ t in (0 : ℝ)..I.B, G n t
    (∀ n, IntervalIntegrable (G n) volume 0 I.B) ∧
      Integrable J solid ∧ I.B * (∫ n, J n ∂solid) = focus I Y := by
  intro G J
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1,I.inside.2]
  let μ := (volume : Measure ℝ).restrict (Ioo 0 I.B)
  let V (p : Angle × ℝ) := (I.B-p.2) * (p.2 * rayFocusingQuadratic c (sExt p) (AExt p))
  have hV : ContinuousOn V (univ ×ˢ Icc 0 I.B) := by
    let mat : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    have hTr : Continuous (fun M : Mat3 => M.trace) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp mat.continuous)
    have hTrace : ContinuousOn (fun p => (AExt p * AExt p).trace) (univ ×ˢ Icc 0 I.B) :=
      hTr.comp_continuousOn (hAExt.mul hAExt)
    exact (continuousOn_const.sub continuous_snd.continuousOn).mul
      (continuous_snd.continuousOn.mul ((hsExt.pow 2).add (hTrace.div_const _)))
  have hVeq (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 I.B) : V (n,t) = G n t := by
    simp only [V,G,hs n t ht,hA n t ht]
  have hVInt : Integrable V (solid.prod μ) := by
    have hi := hV.integrableOn_compact (μ := solid.prod volume) (isCompact_univ.prod isCompact_Icc)
    have hSub : (univ ×ˢ Ioo (0 : ℝ) I.B : Set (Angle × ℝ)) ⊆ univ ×ˢ Icc 0 I.B :=
      prod_mono Subset.rfl Ioo_subset_Icc_self
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, μ] using hi.mono_set hSub
  have hJ (n : Angle) : J n = ∫ t, V (n,t) ∂μ := by
    change (∫ t in (0 : ℝ)..I.B, G n t) = _
    rw [intervalIntegral.integral_of_le hb.le,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => (hVeq n t ht).symm
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have hCont : ContinuousOn (fun t => V (n,t)) (Icc 0 I.B) :=
      hV.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _,ht⟩)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2
      (((hCont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
        (hVeq n) measurableSet_Ioo)
  · simpa only [show J = _ from funext hJ] using hVInt.integral_prod_left
  · let Q (t : ℝ) := I.B * (∫ n : Angle, V (n,t) ∂solid)
    let M (j : ModeIndex) (t : ℝ) := I.B * (I.B-t) * t * (deriv (fun r => Y j r / r) t)^2
    have hQ : Integrable Q μ := hVInt.integral_prod_right.const_mul _
    have hM (j : ModeIndex) : Integrable (M j) μ := by
      have h := (profile_quotient_contDiff I hY j).continuous_deriv (by norm_num)
      have hc : Continuous (M j) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_id).mul (h.pow 2)
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hNonneg (j : ModeIndex) (t : ℝ) (ht : t ∈ Ioo 0 I.B) : 0 ≤ M j t := by
      dsimp only [M]
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr ht.2.le)) ht.1.le) (sq_nonneg _)
    have hPoint (t : ℝ) (ht : t ∈ Ioo 0 I.B) : HasSum (fun j => M j t) (Q t) := by
      have hAng : (∫ n : Angle, V (n,t) ∂solid) =
          (I.B-t) * t * ∫ n : Angle, rayFocusingQuadratic c (s n t) (A n t) ∂solid := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with n
        calc
          V (n,t) = G n t := hVeq n t ht
          _ = _ := by dsimp only [G]; ring
      dsimp only [Q]
      rw [hAng,← mul_assoc,← mul_assoc]
      exact (hParseval t ht).mul_left (I.B * (I.B-t) * t)
    have hAE : ∀ᵐ t ∂μ, t ∈ Ioo 0 I.B := ae_restrict_mem measurableSet_Ioo
    have hSumEq : (fun t => ∑' j, M j t) =ᵐ[μ] Q :=
      hAE.mono fun t ht => (hPoint t ht).tsum_eq
    have hSeries := hasSum_integral_of_dominated_convergence (μ := μ) M
      (fun j => (hM j).aestronglyMeasurable)
      (fun j => hAE.mono fun t ht => le_of_eq (Real.norm_of_nonneg (hNonneg j t ht)))
      (hAE.mono fun t ht => (hPoint t ht).summable)
      (hQ.congr hSumEq.symm) (hAE.mono hPoint)
    rw [show J = _ from funext hJ, integral_integral_swap hVInt, ← integral_const_mul]
    change (∫ t, Q t ∂μ) = _
    rw [← hSeries.tsum_eq]
    unfold focus
    apply tsum_congr
    intro j
    rw [intervalIntegral.integral_of_le hb.le,integral_Ioc_eq_integral_Ioo]

set_option maxHeartbeats 600000 in
/-- The infinite angular Parseval expansion integrates on the original
observing interval and gives the coefficient of the signed focusing density. -/
theorem weakBundle_focusing_radial_of_regular_rays {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f)) (hY : smoothList Y I.range)
    (hScalar : (Submodule.span ℝ (range (focusingScalarModeLp H))).topologicalClosure = ⊤)
    (hTensor : (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    (hRays : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O)
    (hMetric : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      metricPath c e.lift (e.flow (p.1.1 • toEnergy c f)) (U p.1.1 p.1.2 p.2) i j) O)
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let s := fun (n : Angle) t => deriv (fun r => deriv (fun a => φ a (U a n.val r)) 0) t
    let A := fun (n : Angle) t => deriv (fun r => deriv (fun a => shape (g a) (U a) n.val r) 0) t
    let G := fun n t => (I.B-t) * (t * rayFocusingQuadratic c (s n t) (A n t))
    let J := fun n => ∫ t in (0 : ℝ)..I.B, G n t
    (∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η), φExt (a,n.val,r) = φ a (U a n.val r)) →
    (∀ n, IntervalIntegrable (G n) volume 0 I.B) ∧
      Integrable J solid ∧ I.B * (∫ n, J n ∂solid) = focus I Y := by
  intro y g φ s A G J hMatch
  obtain ⟨⟨ρ,hρ,_,T,hT,hTMatch⟩,_,_,_⟩ :=
    weakBundle_focusing_of_regular_rays hBundle hε hη hO hBox hRays hMetric
  obtain ⟨S,hS,hs⟩ := radialVariation_continuous_extension hε hη
    (fun a n r => φ a (U a n r)) φExt hExt hMatch
  obtain ⟨W,hW,hA⟩ := radialVariation_continuous_extension hρ hη
    (fun a n r => shape (g a) (U a) n r) T hT hTMatch
  exact rayFocusingRadial_integral_of_angular_hasSum c I Y hY s A S W hS hW
    (fun n t ht => hs n t (Ioo_subset_Ioc_self ht))
    (fun n t ht => hA n t (Ioo_subset_Ioc_self ht))
    (fun t ht => weakBundle_focusing_hasSum_of_regular_rays hBundle hf hScalar hTensor hε hη
      hO hBox hRays hMetric φExt hExt t ht hMatch)

end QG.Scalar.Laboratory
