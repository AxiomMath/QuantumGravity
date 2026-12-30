import QG.Scalar.Geometry.Spacetime.RestartCoordinateIsometry

/-! The harmonic comparison in the original coordinates of both waits. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

/-- Pull the common harmonic patch back to the original two coordinate
systems. On the flattened slice, the corrected transition has the same
value and differential as the original prescribed identification. -/
theorem restart_chart_transition {A B : Wait}
    (R R' C D : OpenPartialHomeomorph Four Four)
    (hR : ∀ n : ℕ, ContDiffOn ℝ n R R.source ∧ ContDiffOn ℝ n R.symm R.target)
    (hR' : ∀ n : ℕ, ContDiffOn ℝ n R' R'.source ∧ ContDiffOn ℝ n R'.symm R'.target)
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hD : ∀ n : ℕ, ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target)
    (hCR : C.source ⊆ R.source) (hDR : D.source ⊆ R'.source)
    {U : Set Four} (hU : IsOpen U) (hUT : U ⊆ C.target ∩ D.target)
    (hg : EqOn (pullMetric C.symm (pullMetric R A.metric))
      (pullMetric D.symm (pullMetric R' B.metric)) U)
    (hφ : EqOn ((A.scalar ∘ R) ∘ C.symm) ((B.scalar ∘ R') ∘ D.symm) U) :
    ∃ E : OpenPartialHomeomorph Four Four,
      (∀ n : ℕ, ContDiffOn ℝ n E E.source ∧ ContDiffOn ℝ n E.symm E.target) ∧
      E.source ⊆ R.target ∧ E.target ⊆ R'.target ∧
      (∀ p ∈ E.source, A.scalar p = B.scalar (E p)) ∧
      (∀ p ∈ E.source, ∀ v w, metricPair (A.metric p) v w =
        metricPair (B.metric (E p)) (fderiv ℝ E p v) (fderiv ℝ E p w)) ∧
      ∀ q ∈ C.source ∩ D.source, q ∈ U → C q = q → D q = q →
        fderiv ℝ ((D.symm : Four → Four) ∘ C) q = ContinuousLinearMap.id ℝ Four →
        R q ∈ E.source ∧ E (R q) = R' q ∧
        (fderiv ℝ E (R q)).comp (fderiv ℝ R q) = fderiv ℝ R' q := by
  let L₀ := C.symm.restrOpen U hU
  let M₀ := D.symm.restrOpen U hU
  let L := L₀.trans R
  let M := M₀.trans R'
  let E := L.symm.trans M
  have hL₀ (n : ℕ) : ContDiffOn ℝ n L₀ L₀.source ∧ ContDiffOn ℝ n L₀.symm L₀.target :=
    ⟨(hC n).2.mono inter_subset_left,(hC n).1.mono inter_subset_left⟩
  have hM₀ (n : ℕ) : ContDiffOn ℝ n M₀ M₀.source ∧ ContDiffOn ℝ n M₀.symm M₀.target :=
    ⟨(hD n).2.mono inter_subset_left,(hD n).1.mono inter_subset_left⟩
  have hL (n : ℕ) := smooth_openPartialHomeomorph_trans L₀ R (hL₀ n) (hR n)
  have hM (n : ℕ) := smooth_openPartialHomeomorph_trans M₀ R' (hM₀ n) (hR' n)
  have hE (n : ℕ) := smooth_openPartialHomeomorph_trans L.symm M
    ⟨(hL n).2,(hL n).1⟩ (hM n)
  have hUL : U ⊆ L.source := fun q hq => ⟨⟨(hUT hq).1,hq⟩,hCR (C.map_target (hUT hq).1)⟩
  have hUM : U ⊆ M.source := fun q hq => ⟨⟨(hUT hq).2,hq⟩,hDR (D.map_target (hUT hq).2)⟩
  have hG : EqOn (pullMetric L A.metric) (pullMetric M B.metric) (L.source ∩ M.source) := by
    intro q hq
    have hqU : q ∈ U := hq.1.1.2
    have hCd := ((hC 1).2.contDiffAt (C.open_target.mem_nhds (hUT hqU).1)).differentiableAt one_ne_zero
    have hDd := ((hD 1).2.contDiffAt (D.open_target.mem_nhds (hUT hqU).2)).differentiableAt one_ne_zero
    have hRd := ((hR 1).1.contDiffAt (R.open_source.mem_nhds (hCR (C.map_target (hUT hqU).1)))).differentiableAt one_ne_zero
    have hR'd := ((hR' 1).1.contDiffAt (R'.open_source.mem_nhds (hDR (D.map_target (hUT hqU).2)))).differentiableAt one_ne_zero
    change pullMetric (R ∘ C.symm) A.metric q = pullMetric (R' ∘ D.symm) B.metric q
    rw [← pullMetric_pullMetric_at hCd hRd, ← pullMetric_pullMetric_at hDd hR'd]
    exact hg hqU
  have hΦ : EqOn (A.scalar ∘ L) (B.scalar ∘ M) (L.source ∩ M.source) :=
    fun _ hq => hφ hq.1.1.2
  obtain ⟨heφ,heg⟩ := chart_transition_isometry L.symm M.symm ⟨(hL 1).2,(hL 1).1⟩
    ⟨(hM 1).2,(hM 1).1⟩ hG hΦ
  refine ⟨E,hE,fun _ hp => hp.1.1,fun _ hp => hp.1.1,heφ,heg,?_⟩
  intro q hq hqU hCq hDq hJet
  have hBackD := D.left_inv hq.2
  rw [hDq] at hBackD
  have hBackC := C.left_inv hq.1
  rw [hCq] at hBackC
  have hEqL : L q = R q := congrArg (R : Four → Four) hBackC
  have hEqM : M q = R' q := congrArg (R' : Four → Four) hBackD
  have hSrc : L q ∈ E.source := ⟨L.map_source (hUL hqU),by
    change L.symm (L q) ∈ M.source
    rw [L.left_inv (hUL hqU)]
    exact hUM hqU⟩
  have hSrc' : R q ∈ E.source := hEqL ▸ hSrc
  have hLback : L.symm (R q) = q :=
    (congrArg (L.symm : Four → Four) hEqL.symm).trans (L.left_inv (hUL hqU))
  have hValue : E (R q) = R' q := (congrArg (M : Four → Four) hLback).trans hEqM
  refine ⟨hSrc',hValue,?_⟩
  let J : Four → Four := (D.symm : Four → Four) ∘ C
  have hJq : J q = q := (congrArg (D.symm : Four → Four) hCq).trans hBackD
  have hRdiff := ((hR 1).1.contDiffAt (R.open_source.mem_nhds (hCR hq.1))).differentiableAt one_ne_zero
  have hR'diff := ((hR' 1).1.contDiffAt (R'.open_source.mem_nhds (hDR hq.2))).differentiableAt one_ne_zero
  have hCd := ((hC 1).1.contDiffAt (C.open_source.mem_nhds hq.1)).differentiableAt one_ne_zero
  have hDd := ((hD 1).2.contDiffAt (D.open_target.mem_nhds (hUT hqU).2)).differentiableAt one_ne_zero
  have hJdiff : DifferentiableAt ℝ J q := (show DifferentiableAt ℝ D.symm (C q) from hCq.symm ▸ hDd).comp q hCd
  have hEd := ((hE 1).1.contDiffAt (E.open_source.mem_nhds hSrc')).differentiableAt one_ne_zero
  have hGerm : (E : Four → Four) ∘ R =ᶠ[𝓝 q] (R' : Four → Four) ∘ J := by
    filter_upwards [R.open_source.mem_nhds (hCR hq.1)] with p hp
    change R' (D.symm (C (R.symm (R p)))) = R' (D.symm (C p))
    rw [R.left_inv hp]
  have hR'J : DifferentiableAt ℝ R' (J q) := hJq.symm ▸ hR'diff
  have he := hGerm.fderiv_eq (𝕜 := ℝ)
  rw [(hEd.hasFDerivAt.comp q hRdiff.hasFDerivAt).fderiv,
    (hR'J.hasFDerivAt.comp q hJdiff.hasFDerivAt).fderiv,hJq] at he
  change (fderiv ℝ E (R q)).comp (fderiv ℝ R q) =
    (fderiv ℝ R' q).comp (fderiv ℝ J q) at he
  rw [show fderiv ℝ J q = ContinuousLinearMap.id ℝ Four from hJet,ContinuousLinearMap.comp_id] at he
  exact he

end QG.Scalar.Geometry
