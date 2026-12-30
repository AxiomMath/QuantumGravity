import QG.Scalar.Geometry.Dirichlet.Coefficients

/-! Strong rate representatives for the unweighted Witten identity. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Function3}

/-- The strong H² representative is analytic. Only its zeroth spatial
component needs to agree with the given function almost everywhere. -/
def ConeRate (f : E → Function3) : Prop :=
  ∃ A : E → Rate, AnalyticAt ℝ A 0 ∧
    ∀ᶠ z in 𝓝 0, ⇑(rateValue (A z)) =ᵐ[volume] f z

namespace ConeRate

theorem of_analytic {A : E → Rate} (h : AnalyticAt ℝ A 0) :
    ConeRate (fun z => ⇑(rateValue (A z))) :=
  ⟨A,h,.of_forall fun _ => EventuallyEq.rfl⟩

theorem gradient (h : Coefficient f) (i : Axis) :
    ConeRate (fun z => partialD (f z) i) := by
  obtain ⟨c,u,_,hu,_,he⟩ := h
  refine ⟨_,((gradientRate i).analyticAt _).comp hu,?_⟩
  filter_upwards [he] with z hz
  refine (gradientRate_ae i (u z)).trans (EventuallyEq.of_eq ?_)
  rw [funext hz]
  funext x
  simp only [partialD,fderiv_const_add]

theorem add (hf : ConeRate f) (hg : ConeRate g) :
    ConeRate (fun z x => f z x + g z x) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨_,ha.fun_add hb,?_⟩
  filter_upwards [hA,hB] with z hz hz'
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (hz.add hz')

theorem sub (hf : ConeRate f) (hg : ConeRate g) :
    ConeRate (fun z x => f z x - g z x) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨_,ha.fun_sub hb,?_⟩
  filter_upwards [hA,hB] with z hz hz'
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (hz.sub hz')

theorem mul_left (hf : ConeRate f) (hg : Coefficient g) :
    ConeRate (fun z x => g z x * f z x) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨c,u,hc,hu,_,he⟩ := hg
  let B (z : E) := c z • A z + rateMul (u z) (A z)
  have hb : AnalyticAt ℝ B 0 := (hc.smul ha).add
    ((rateMul.analyticAt_bilinear _).comp (hu.prod ha))
  refine ⟨B,hb,?_⟩
  filter_upwards [hA,he] with z hz hg
  dsimp only [B]
  rw [map_add,map_smul]
  filter_upwards [hz,Lp.coeFn_add (c z • rateValue (A z)) (rateValue (rateMul (u z) (A z))),
    Lp.coeFn_smul (c z) (rateValue (A z)),rateMul_ae (u z) (A z)] with x hx h₁ h₂ h₃
  simp only [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,hg,hx,add_mul]

theorem mul_right (hf : ConeRate f) (hg : Coefficient g) :
    ConeRate (fun z x => f z x * g z x) := by
  simpa only [mul_comm] using hf.mul_left hg

theorem sum {ι : Type*} (s : Finset ι) {a : ι → E → Function3}
    (ha : ∀ i ∈ s, ConeRate (a i)) : ConeRate (fun z x => ∑ i ∈ s, a i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => 0,analyticAt_const,.of_forall fun z => ?_⟩
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

end ConeRate

end QG.Scalar.Dynamics.Radiation
