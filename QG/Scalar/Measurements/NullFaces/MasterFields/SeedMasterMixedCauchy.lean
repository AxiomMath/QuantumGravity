import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSeries
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedSmooth
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Local diagonal Cauchy data for the coupled mixed equations. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- Local smooth coefficients give globally smooth Cauchy fields with
the original equations on one fixed square around the diagonal point. -/
theorem seedMasterMixedCauchy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {O : Set QuotientPoint} {r₀ : ℝ}
    {A B C : QuotientPoint → E →L[ℝ] E}
    (hO : IsOpen O) (hp : (r₀,r₀) ∈ O)
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O) (hC : ContDiffOn ℝ ∞ C O) :
    ∃ ε > 0, ball r₀ ε ×ˢ ball r₀ ε ⊆ O ∧
      ∀ f : ℝ → E, ContDiff ℝ ∞ f →
        ∃ U V : QuotientPoint → E, ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧
          (∀ p ∈ ball r₀ ε ×ˢ ball r₀ ε,
            radialSliceDeriv U p = A p (V p) ∧ angularSliceDeriv V p = B p (U p)) ∧
          (∀ r : ℝ, U (r,r) = f r) ∧
          (∀ r ∈ ball r₀ ε, V (r,r) = C (r,r) (deriv f r)) ∧
          ∀ l r : ℝ, (∀ t ∈ Icc l r, f t = 0 ∧ deriv f t = 0) →
            ∀ p ∈ Icc l r ×ˢ Icc l r, U p = 0 ∧ V p = 0 := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hO (r₀,r₀) hp
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  let β : ContDiffBump ((r₀,r₀) : QuotientPoint) :=
    ⟨ε,3*δ/4,hε,by dsimp only [ε]; linarith⟩
  have hSupport : tsupport (β : QuotientPoint → ℝ) ⊆ O := by
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (by change 3*δ/4 < δ; linarith)).trans hBall
  let cut (D : QuotientPoint → E →L[ℝ] E) (p : QuotientPoint) := β p • D p
  have hCut {D : QuotientPoint → E →L[ℝ] E} (hD : ContDiffOn ℝ ∞ D O) :
      ContDiff ℝ ∞ (cut D) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ O
    · exact β.contDiff.contDiffAt.smul (hD.contDiffAt (hO.mem_nhds hp))
    · have hn : (tsupport (β : QuotientPoint → ℝ))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => hp (hSupport h))
      refine (contDiffAt_const (c := (0 : E →L[ℝ] E))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with q hq
      simp only [cut,image_eq_zero_of_notMem_tsupport hq,zero_smul]
  have hAgree (D : QuotientPoint → E →L[ℝ] E) {p : QuotientPoint}
      (hp : p ∈ ball r₀ ε ×ˢ ball r₀ ε) : cut D p = D p := by
    rw [ball_prod_same] at hp
    exact (congrArg (fun t : ℝ => t • D p)
      (β.one_of_mem_closedBall (ball_subset_closedBall hp))).trans (one_smul ℝ (D p))
  refine ⟨ε,hε,?_,?_⟩
  · rw [ball_prod_same]
    exact (ball_subset_ball (by dsimp only [ε]; linarith)).trans hBall
  · intro f hf
    let g (r : ℝ) := cut C (r,r) (deriv f r)
    have hdf : ContDiff ℝ ∞ (deriv f) := contDiff_infty.mpr fun n =>
      (hf.of_le (show (n : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
    have hg : ContDiff ℝ ∞ g := ((hCut hC).comp (contDiff_id.prodMk contDiff_id)).clm_apply hdf
    obtain ⟨U,V,hU,hV,hEqU,hEqV,hZero⟩ :=
      seedMasterMixedSeries (hCut hA).continuous (hCut hB).continuous hf.continuous hg.continuous
    obtain ⟨hU',hV',hUy,hVx⟩ := seedMasterMixedSmooth (hCut hA) (hCut hB) hf hg hU hV hEqU hEqV
    refine ⟨U,V,hU',hV',?_,?_,?_,?_⟩
    · intro p hp
      rw [radialSliceDeriv_eq (hU'.differentiable (by simp) p),
        angularSliceDeriv_eq (hV'.differentiable (by simp) p)]
      simpa only [hAgree A hp,hAgree B hp] using And.intro (hUy p) (hVx p)
    · intro r
      simpa only [intervalIntegral.integral_same,add_zero] using hEqU r r
    · intro r hr
      simpa only [intervalIntegral.integral_same,add_zero,g,hAgree C (p := (r,r)) ⟨hr,hr⟩] using hEqV r r
    · intro l r hData
      apply hZero l r
      intro t ht
      obtain ⟨hv,hd⟩ := hData t ht
      exact ⟨hv,by simp only [g,hd,map_zero]⟩

end QG.Scalar.Laboratory
