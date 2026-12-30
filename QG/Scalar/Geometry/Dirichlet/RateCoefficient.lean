import QG.Scalar.Geometry.Dirichlet.Coefficients

/-! Multiplication of a linear rate by a nonlinear coefficient. Its
linear term contains only the constant coefficient at the vacuum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem analytic_pair_flat {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : Y →L[ℝ] Z →L[ℝ] W) {u : X → Y} {v : X → Z} (hu : AnalyticAt ℝ u 0)
    (hv : AnalyticAt ℝ v 0) (h0 : u 0 = 0) (h1 : v 0 = 0) :
    HasFDerivAt (fun z => B (u z) (v z)) (0 : X →L[ℝ] W) 0 := by
  let p := fun z => (u z,v z)
  have hp : AnalyticAt ℝ p 0 := hu.prod hv
  have hp0 : p 0 = 0 := Prod.ext h0 h1
  have hd : HasFDerivAt (fun q : Y × Z => B q.1 q.2) (0 : Y × Z →L[ℝ] W) (p 0) := by
    rw [hp0]
    exact bilinear_deriv_at_zero B
  have hc := hd.comp 0 hp.differentiableAt.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hc
  exact hc

theorem Coefficient.times_rate {f : X → Function3} (hf : Coefficient f) (A : X →L[ℝ] Rate) :
    ∃ P : X → Rate, AnalyticAt ℝ P 0 ∧ P 0 = 0 ∧
      HasFDerivAt P (f 0 0 • A) 0 ∧
      ∀ᶠ z in 𝓝 0, ⇑(rateValue (P z)) =ᵐ[volume] fun x => f z x * rateValue (A z) x := by
  obtain ⟨c,u,hc,hu,hu0,he⟩ := hf
  let P := fun z => c z • A z + rateMul (u z) (A z)
  have ha : AnalyticAt ℝ P 0 := (hc.smul (A.analyticAt 0)).add
    ((rateMul.analyticAt_bilinear _).comp (hu.prod (A.analyticAt 0)))
  refine ⟨P,ha,by simp [P],?_,?_⟩
  · have h₁ : HasFDerivAt (fun z => c z • A z) (c 0 • A) 0 := by
      have hh := hc.differentiableAt.hasFDerivAt.smul A.hasFDerivAt
      have hz : (fderiv ℝ c 0).smulRight (A 0) = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        simp
      rw [hz, add_zero] at hh
      exact hh
    have h₂ := analytic_pair_flat rateMul hu (A.analyticAt 0) hu0 (map_zero A)
    rw [he.self_of_nhds,hu0,map_zero,add_zero]
    have hd := h₁.add h₂
    rw [add_zero] at hd
    exact hd
  · filter_upwards [he] with z hz
    dsimp only [P]
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c z • rateValue (A z)) (rateValue (rateMul (u z) (A z))),
      Lp.coeFn_smul (c z) (rateValue (A z)), rateMul_ae (u z) (A z)] with x h₁ h₂ h₃
    simp only [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,hz,add_mul]

end QG.Scalar.Geometry.Dirichlet
