import QG.Scalar.Dynamics.Radiation.Counting.ConeRate

/-! Lebesgue integration of products of the strong spinor rates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open QG.Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Function3}

/-- Integrability persists on a neighbourhood of the flat fields. -/
def ConeIntegral (f : E → Function3) : Prop :=
  AnalyticAt ℝ (fun z => ∫ x, f z x) 0 ∧ ∀ᶠ z in 𝓝 0, Integrable (f z)

theorem ConeRate.pair (hf : ConeRate f) (hg : ConeRate g) :
    ConeIntegral (fun z x => f z x * g z x) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  have h : AnalyticAt ℝ (fun z => ⟪rateValue (A z),rateValue (B z)⟫_ℝ) 0 :=
    ((innerSL ℝ : RealL2 →L[ℝ] RealL2 →L[ℝ] ℝ).analyticAt_bilinear _).comp
      (((rateValue.analyticAt _).comp ha).prod ((rateValue.analyticAt _).comp hb))
  refine ⟨h.congr ?_,?_⟩
  · filter_upwards [hA,hB] with z h₁ h₂
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₁,h₂] with x hx hy
    rw [Real.inner_apply,hx,hy]
  filter_upwards [hA,hB] with z h₁ h₂
  exact ((Lp.memLp _).integrable_mul (Lp.memLp _)).congr (h₁.mul h₂)

namespace ConeIntegral

theorem add (hf : ConeIntegral f) (hg : ConeIntegral g) :
    ConeIntegral (fun z x => f z x + g z x) := by
  refine ⟨(hf.1.fun_add hg.1).congr ?_,(hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩
  filter_upwards [hf.2,hg.2] with z h₁ h₂
  exact (integral_add h₁ h₂).symm

theorem sub (hf : ConeIntegral f) (hg : ConeIntegral g) :
    ConeIntegral (fun z x => f z x - g z x) := by
  refine ⟨(hf.1.fun_sub hg.1).congr ?_,(hf.2.and hg.2).mono fun _ h => h.1.sub h.2⟩
  filter_upwards [hf.2,hg.2] with z h₁ h₂
  exact (integral_sub h₁ h₂).symm

theorem sum {ι : Type*} [Fintype ι] {a : ι → E → Function3}
    (ha : ∀ i, ConeIntegral (a i)) : ConeIntegral (fun z x => ∑ i, a i z x) := by
  have h := eventually_all.mpr fun i => (ha i).2
  refine ⟨(Finset.analyticAt_fun_sum Finset.univ fun i _ => (ha i).1).congr ?_,
    h.mono fun _ hz => integrable_finsetSum _ fun i _ => hz i⟩
  filter_upwards [h] with z hz
  exact (integral_finsetSum Finset.univ fun i _ => hz i).symm

end ConeIntegral

end QG.Scalar.Dynamics.Radiation
