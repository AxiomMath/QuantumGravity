import QG.Scalar.Dynamics.Radiation.Counting.ConeSpinFlat
import QG.Scalar.Dynamics.Radiation.Counting.ConeSpinRates
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpConeFlatEquiv
import QG.Geometry.Constraints.AnalyticSolve

/-! Solving the strong Witten equation near the flat fields. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c)

section

variable {X Y Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem spin_derivative {F : (X × Y) × Z → Z} (ha : AnalyticAt ℝ F 0)
    (h : ∀ᶠ p : (X × Y) × Z in 𝓝 0, p.1.1 = (0 : X) ∨ p.1.2 = (0 : Y) ∧ p.2 = (0 : Z) →
      F p = 0) :
    HasFDerivAt F (0 : (X × Y) × Z →L[ℝ] Z) 0 := by
  have hd := ha.differentiableAt.hasFDerivAt
  have step (p : (X × Y) × Z) (hp : p.1.1 = 0 ∨ p.1.2 = 0 ∧ p.2 = 0) :
      fderiv ℝ F 0 p = 0 := by
    have hline : HasDerivAt (fun t : ℝ => t • p) p 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const p
    have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto
    have hzero : F ∘ (fun t : ℝ => t • p) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ht.eventually h] with t htp
      apply htp
      rcases hp with hq | ⟨hu,hw⟩
      · exact Or.inl (show t • p.1.1 = 0 by rw [hq,smul_zero])
      · exact Or.inr (show t • p.1.2 = 0 ∧ t • p.2 = 0 by rw [hu,hw,smul_zero,smul_zero]; exact ⟨rfl,rfl⟩)
    exact (hd.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ p).symm).unique
      ((hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq hzero)
  have he : fderiv ℝ F 0 = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨⟨q,u⟩,w⟩
    have hs : (((q,0),0) : (X × Y) × Z) + ((0,u),w) = ((q,u),w) := by simp [Prod.mk_add_mk]
    rw [← hs,map_add,step _ (.inr ⟨rfl,rfl⟩),step _ (.inl rfl),zero_add]
    rfl
  rwa [he] at hd

private theorem spin_fixed_point [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (L : Z ≃L[ℝ] V) {D : (X × Y) × Z → V} (hD : AnalyticAt ℝ D 0)
    (h : ∀ᶠ p : (X × Y) × Z in 𝓝 0, p.1.1 = 0 ∨ p.1.2 = 0 ∧ p.2 = 0 → D p = L p.2) :
    ∃ w : X × Y → Z, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧ ∀ᶠ b in 𝓝 0, D (b,w b) = 0 := by
  let F (p : (X × Y) × Z) := p.2 - L.symm (D p)
  have ha : AnalyticAt ℝ F 0 := analyticAt_snd.sub
    ((L.symm.toContinuousLinearMap.analyticAt _).comp hD)
  have hf : ∀ᶠ p : (X × Y) × Z in 𝓝 0, p.1.1 = 0 ∨ p.1.2 = 0 ∧ p.2 = 0 → F p = 0 := by
    filter_upwards [h] with p hp hk
    simp only [F,hp hk,L.symm_apply_apply,sub_self]
  obtain ⟨w,hw,hwA,hfix,_⟩ := analytic_fixed_point ha
    (hf.self_of_nhds (.inl rfl)) (spin_derivative ha hf)
  refine ⟨w,hw,hwA,?_⟩
  filter_upwards [hfix] with b hb
  have hc : w b - L.symm (D (b,w b)) = w b := hb
  apply L.symm.injective
  rw [map_zero]
  exact sub_eq_self.mp hc

end

set_option synthInstance.maxHeartbeats 100000 in
/-- A small analytic spinor correction on the order-two chart, uniform
in the strong fields and the prescribed constant spinor. -/
theorem solution :
    ∃ w : FieldInput × Spinor → ConeSpin, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧
      ∀ᶠ b in 𝓝 0, ∀ᵐ x ∂volume, pauliSum (A.U (b,w b) x) = 0 := by
  obtain ⟨L,hL⟩ := cone_flat_equiv
  choose d hd hrepr using A.dirac_rate
  let D : ConeInput → SpinIndex → Rate := fun p r => d r p
  have hD : AnalyticAt ℝ D 0 := analyticAt_pi_iff.mpr hd
  have hv : ∀ᶠ p in 𝓝 0, ∀ r,
      ⇑(rateValue (D p r)) =ᵐ[volume] fun x => pauliSum (A.U p x) r :=
    eventually_all.mpr hrepr
  have hf : ∀ᶠ p : ConeInput in 𝓝 0, p.1.1 = 0 ∨ p.1.2 = 0 ∧ p.2 = 0 → D p = L p.2 := by
    filter_upwards [hv] with p hp hk
    funext r
    apply rate_ext
    apply Lp.ext
    refine (hp r).trans ?_
    rcases p with ⟨⟨q,u⟩,w⟩
    change q = 0 ∨ u = 0 ∧ w = 0 at hk
    change (fun x => pauliSum (A.U ((q,u),w) x) r) =ᵐ[volume] ⇑(rateValue (L w r))
    rcases hk with hq | ⟨hu,hw⟩
    · subst q
      rw [hL]
      exact (A.flat_dirac u w r).symm
    · subst u w
      simp only [A.zero_dirac,map_zero,Pi.zero_apply]
      exact (Lp.coeFn_zero _ _ _).symm
  obtain ⟨w,hw,hwA,hfix⟩ := spin_fixed_point L hD hf
  refine ⟨w,hw,hwA,?_⟩
  have ht : Tendsto (fun b => (b,w b)) (𝓝 0) (𝓝 (0 : ConeInput)) := by
    have hw' := hwA.continuousAt.tendsto
    rw [hw] at hw'
    exact tendsto_id.prodMk_nhds hw'
  filter_upwards [hfix,ht.eventually hv] with b hzero hv'
  have hpauli (r : SpinIndex) : ∀ᵐ x ∂volume, pauliSum (A.U (b,w b) x) r = 0 := by
    refine (hv' r).symm.trans ?_
    rw [hzero,Pi.zero_apply,map_zero]
    exact Lp.coeFn_zero _ _ _
  exact (ae_all_iff.mpr hpauli).mono fun _ hx => funext hx

end ConeFrame

end QG.Scalar.Dynamics.Radiation
