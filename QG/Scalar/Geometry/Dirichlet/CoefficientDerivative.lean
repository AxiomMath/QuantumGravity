import QG.Scalar.Geometry.Dirichlet.Coefficients

/-! Differentiating the coefficient of a rate monomial in any constant
value direction, keeping a common germ for every spatial point. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem analytic_in_parameter {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : X × ℝ → Y} (h : AnalyticAt ℝ f 0) :
    ∃ D : X → Y, AnalyticAt ℝ D 0 ∧
      ∀ᶠ z in 𝓝 0, HasDerivAt (fun t => f (z,t)) (D z) 0 := by
  let i := ContinuousLinearMap.inl ℝ X ℝ
  let v : X × ℝ := (0,1)
  let A := ContinuousLinearMap.apply ℝ Y v
  have ha := (A.analyticAt _).comp (h.fderiv.comp_of_eq (i.analyticAt 0) (map_zero i))
  refine ⟨_,ha,?_⟩
  have ht : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (i.continuous.tendsto 0)
  filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
  have hl : HasDerivAt (fun t : ℝ => (z,t)) v 0 :=
    (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id' 0)
  exact hz.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hl

theorem Coefficient.derivative {f : X × ℝ → Function3} (h : Coefficient f)
    (hc : ∀ t x, f (0,t) x = f (0,t) 0) :
    Coefficient (fun z x => deriv (fun t => f (z,t) x) 0) := by
  obtain ⟨c,u,ac,au,_,he⟩ := h
  obtain ⟨C,hC,dC⟩ := analytic_in_parameter ac
  obtain ⟨U,hU,dU⟩ := analytic_in_parameter au
  have hl : ∀ᶠ z in 𝓝 (0 : X), ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x,
      f (z,t) x = c (z,t) + scalarValue x (u (z,t)) := by
    have ht : Tendsto (fun z : X => (z, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually he.eventually_nhds] with z hz
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
  have hd : ∀ᶠ z in 𝓝 (0 : X), ∀ x,
      deriv (fun t => f (z,t) x) 0 = C z + scalarValue x (U z) := by
    filter_upwards [hl,dC,dU] with z hz h₁ h₂ x
    have ht := h₁.add ((scalarValue x).hasFDerivAt.comp_hasDerivAt 0 h₂)
    exact (ht.congr_of_eventuallyEq (hz.mono fun _ h => h x)).deriv
  refine ⟨C,U,hC,hU,?_,hd⟩
  have hu (x : Space3) : scalarValue x (U 0) = scalarValue 0 (U 0) := by
    apply add_left_cancel (a := C 0)
    rw [← hd.self_of_nhds x, ← hd.self_of_nhds 0]
    exact congrArg (fun k : ℝ → ℝ => deriv k 0) (funext fun t => hc t x)
  have hz : scalarValue 0 (U 0) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun x => (hu x).symm))
      (scalarValue_tendsto (U 0))
  exact scalar_ext fun x => by rw [hu,hz,map_zero]

end QG.Scalar.Geometry.Dirichlet
