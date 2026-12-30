import QG.Scalar.Geometry.MassVariation.MassRayStrongInputJets
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Closed agreement of bounded continuous and physical Lebesgue
representatives of differentiated strong Dirichlet scalars. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

abbrev ScalarReadout := BoundedField × RealL2

def scalarReadoutAgreement : Submodule ℝ ScalarReadout where
  carrier := {u | ⇑u.2 =ᵐ[volume] ⇑u.1}
  zero_mem' := Lp.coeFn_zero ℝ 2 volume
  add_mem' := by
    intro u v hu hv
    change ⇑u.2 =ᵐ[volume] ⇑u.1 at hu
    change ⇑v.2 =ᵐ[volume] ⇑v.1 at hv
    change ⇑(u.2 + v.2) =ᵐ[volume] ⇑(u.1 + v.1)
    filter_upwards [Lp.coeFn_add u.2 v.2,hu,hv] with x hx hu hv
    simpa only [Pi.add_apply,BoundedContinuousFunction.add_apply,hu,hv] using hx
  smul_mem' := by
    intro c u hu
    change ⇑u.2 =ᵐ[volume] ⇑u.1 at hu
    change ⇑(c • u.2) =ᵐ[volume] ⇑(c • u.1)
    filter_upwards [Lp.coeFn_smul c u.2,hu] with x hx hu
    simpa only [Pi.smul_apply,BoundedContinuousFunction.smul_apply,hu] using hx

theorem scalarReadoutAgreement_closed : IsClosed (scalarReadoutAgreement : Set ScalarReadout) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have hL : Tendsto (fun n => (u n).2) atTop (𝓝 v.2) := continuous_snd.continuousAt.tendsto.comp hv
  obtain ⟨k,hk,hLimit⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  change ⇑v.2 =ᵐ[volume] ⇑v.1
  filter_upwards [hLimit, ae_all_iff.mpr (fun n => show ⇑(u n).2 =ᵐ[volume] ⇑(u n).1 from hu n)]
    with x hLim hAgree
  have hB : Tendsto (fun n => (u (k n)).1 x) atTop (𝓝 (v.1 x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hv)).comp hk.tendsto_atTop
  exact tendsto_nhds_unique hLim (hB.congr fun n => (hAgree (k n)).symm)

/-- Ordinary first derivatives of a strong scalar agree with their
Lebesgue L² representatives, including limits of Schwartz data. -/
theorem strongScalarDerivativeOne_agrees (i : Axis) (u : ScalarCompletion 6) :
    (strongScalarDerivativeBounded [i] (by simp) u,
      strongScalarDerivativeTwo [i] (by simp) (by simp) u) ∈ scalarReadoutAgreement := by
  let B := strongScalarDerivativeBounded [i] (by simp)
  let L := strongScalarDerivativeTwo [i] (by simp) (by simp)
  refine (dense_scalar 6).induction_on u
    (scalarReadoutAgreement_closed.preimage (B.continuous.prodMk L.continuous)) ?_
  intro f
  change ⇑(L (includeScalar 6 f)) =ᵐ[volume] ⇑(B (includeScalar 6 f))
  rw [show ⇑(B (includeScalar 6 f)) = _ from strongScalarDerivativeBounded_test [i] _ f]
  exact strongScalarDerivativeTwo_test [i] _ _ f

/-- The first bounded readout is the classical derivative of the
underlying order-six physical value. -/
theorem strongScalarDerivativeOne_value (i : Axis) (u : ScalarCompletion 6) :
    ⇑(strongScalarDerivativeBounded [i] (by simp) u) = partialD (dirichletValue 4 u) i := by
  let B := strongScalarDerivativeBounded [i] (by simp)
  let D := (dirichletValue 3).comp (dirichletDeriv 5 i)
  rw [dirichletValue_partialD 3 i]
  change ⇑(B u) = ⇑(D u)
  suffices h : B u = D u from congrArg _ h
  refine (dense_scalar 6).induction_on u (isClosed_eq B.continuous D.continuous) ?_
  intro f
  ext x
  rw [show ⇑(B (includeScalar 6 f)) = _ from strongScalarDerivativeBounded_test [i] _ f]
  change partialD f i x = (dirichletValue 3 (dirichletDeriv 5 i (includeScalar 6 f))) x
  rw [dirichletDeriv_test, dirichletValue_test, testD_apply]

/-- Differentiating the shift preserves a.e. agreement at every order
that is available in the norm of the pair of readouts. -/
private theorem scalarReadout_word_contDiffAt {f : Space3 → ScalarReadout} {x : Space3}
    (l : List Axis) (n : ℕ) (hf : ContDiffAt ℝ (n+l.length : ℕ) f x) :
    ContDiffAt ℝ n (spatialDifferentialWord f l) x := by
  induction l generalizing n with
  | nil => simpa only [List.length_nil,Nat.add_zero,spatialDifferentialWord_nil] using hf
  | cons i l ih =>
    have h' := ih (n+1) (by
      rw [show n+1+l.length = n+(i :: l).length by simp only [List.length_cons]; omega]
      exact hf)
    exact (h'.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

theorem scalarReadout_word_agreement {f : Space3 → ScalarReadout} {x : Space3}
    (l : List Axis) (hf : ContDiffAt ℝ (l.length : ℕ) f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ scalarReadoutAgreement) :
    spatialDifferentialWord f l x ∈ scalarReadoutAgreement := by
  induction l generalizing x with
  | nil => exact h.self_of_nhds
  | cons i l ih =>
    obtain ⟨V,hV,hFV⟩ := hf.contDiffOn (le_refl _) (by simp)
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hV
    have hWord : ∀ᶠ y in 𝓝 x, spatialDifferentialWord f l y ∈ scalarReadoutAgreement := by
      filter_upwards [Metric.ball_mem_nhds x hr,h.eventually_nhds] with y hy hy'
      have hB := hFV.mono hSub
      exact ih ((hB.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp)) hy'
    let G := spatialDifferentialWord f l
    have hLine : HasDerivAt (fun a : ℝ => x + a • axis i) (axis i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
    have hGSmooth : ContDiffAt ℝ 1 G x :=
      scalarReadout_word_contDiffAt l 1 (by simpa only [List.length_cons,Nat.add_comm] using hf)
    have hDiff : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • axis i) := by
      rw [zero_smul, add_zero]
      exact hGSmooth.differentiableAt_one.hasFDerivAt
    have hDeriv := hDiff.comp_hasDerivAt 0 hLine
    have hMem : ∀ᶠ a : ℝ in 𝓝 0, G (x + a • axis i) ∈ scalarReadoutAgreement := by
      have hx : x + (0 : ℝ) • axis i = x := by simp
      exact hLine.continuousAt.eventually (hx.symm ▸ hWord)
    apply scalarReadoutAgreement_closed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hDeriv)
    have h₀ : G x ∈ scalarReadoutAgreement := hWord.self_of_nhds
    filter_upwards [hMem.filter_mono nhdsWithin_le_nhds] with a ha
    rw [slope_def_module,Function.comp_apply,Function.comp_apply,zero_smul,add_zero]
    exact scalarReadoutAgreement.smul_mem _ (scalarReadoutAgreement.sub_mem ha h₀)

end QG.Scalar.Geometry.Dirichlet
