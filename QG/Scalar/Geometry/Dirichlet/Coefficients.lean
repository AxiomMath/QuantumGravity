import QG.Scalar.Geometry.Dirichlet.ScalarCalculus
import QG.Scalar.Geometry.Dirichlet.RatePairing

/-! Analytic coefficient families near the flat metric. The uniform
representative is a spatial constant plus a B₂ correction. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Coefficient (f : X → Function3) : Prop :=
  ∃ (c : X → ℝ) (u : X → ScalarCompletion 2), AnalyticAt ℝ c 0 ∧ AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
    ∀ᶠ z in 𝓝 0, ∀ x, f z x = c z + scalarValue x (u z)

namespace Coefficient

variable {f g : X → Function3}

theorem const (c : ℝ) : Coefficient (fun (_ : X) _ => c) :=
  ⟨fun _ => c, fun _ => 0, analyticAt_const, analyticAt_const, rfl,
    .of_forall fun _ _ => by simp⟩

theorem uniform {c : X → ℝ} (hc : AnalyticAt ℝ c 0) : Coefficient (fun z _ => c z) :=
  ⟨c, fun _ => 0, hc, analyticAt_const, rfl, .of_forall fun _ _ => by simp⟩

theorem potential {u : X → ScalarCompletion 2} (ha : AnalyticAt ℝ u 0) (h : u 0 = 0) :
    Coefficient (fun z x => scalarValue x (u z)) :=
  ⟨fun _ => 0, u, analyticAt_const, ha, h, .of_forall fun _ _ => (zero_add _).symm⟩

theorem congr (hf : Coefficient f) (h : ∀ᶠ z in 𝓝 0, ∀ x, f z x = g z x) :
    Coefficient g := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  exact ⟨c,u,hc,hu,h0,(he.and h).mono fun _ hz x => (hz.2 x).symm.trans (hz.1 x)⟩

theorem comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hf : Coefficient f)
    {p : Y → X} (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 0) : Coefficient (fun y => f (p y)) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  refine ⟨c ∘ p, u ∘ p, hc.comp_of_eq hp hp0, hu.comp_of_eq hp hp0, by simp [hp0,h0], ?_⟩
  exact hp.continuousAt.tendsto.eventually (hp0.symm ▸ he)

theorem add (hf : Coefficient f) (hg : Coefficient g) :
    Coefficient (fun z x => f z x + g z x) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  obtain ⟨d,v,hd,hv,h1,hg⟩ := hg
  refine ⟨_, _, hc.fun_add hd, hu.fun_add hv, by simp [h0,h1], ?_⟩
  filter_upwards [he,hg] with z h k x
  rw [h,k,map_add]
  ring

theorem sub (hf : Coefficient f) (hg : Coefficient g) :
    Coefficient (fun z x => f z x - g z x) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  obtain ⟨d,v,hd,hv,h1,hg⟩ := hg
  refine ⟨_, _, hc.fun_sub hd, hu.fun_sub hv, by simp [h0,h1], ?_⟩
  filter_upwards [he,hg] with z h k x
  rw [h,k,map_sub]
  ring

theorem mul (hf : Coefficient f) (hg : Coefficient g) :
    Coefficient (fun z x => f z x * g z x) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  obtain ⟨d,v,hd,hv,h1,hg⟩ := hg
  let w := fun z => c z • v z + d z • u z + scalarMul (u z) (v z)
  have hw : AnalyticAt ℝ w 0 := ((hc.smul hv).add (hd.smul hu)).add
    ((scalarMul.analyticAt_bilinear _).comp (hu.prod hv))
  refine ⟨_, w, hc.fun_mul hd, hw, by simp [w,h0,h1], ?_⟩
  filter_upwards [he,hg] with z h k x
  have hh : scalarValue x (scalarMul (u z) (v z)) =
    scalarValue x (u z) * scalarValue x (v z) := scalarMul_apply _ _ _
  simp only [w, h, k, map_add, map_smul, smul_eq_mul, hh]
  ring

theorem sum {ι : Type*} (s : Finset ι) {h : ι → X → Function3}
    (hh : ∀ i ∈ s, Coefficient (h i)) : Coefficient (fun z x => ∑ i ∈ s, h i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (by simp)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem inv (hf : Coefficient f) (h : f 0 0 ≠ 0) :
    Coefficient (fun z x => (f z x)⁻¹) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  have hc0 : c 0 ≠ 0 := by simpa [he.self_of_nhds 0, h0] using h
  let w := fun z => (c z)⁻¹ • u z
  have hw : AnalyticAt ℝ w 0 := (hc.inv hc0).smul hu
  have hw0 : w 0 = 0 := by simp [w,h0]
  obtain ⟨r,hr0,hr,heq⟩ := scalar_reciprocal
  have hrw : AnalyticAt ℝ (fun z => r (w z)) 0 := hr.comp_of_eq hw hw0
  refine ⟨fun z => (c z)⁻¹, fun z => (c z)⁻¹ • r (w z), hc.inv hc0, (hc.inv hc0).smul hrw,
    by simp [hw0,hr0], ?_⟩
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.continuousAt.tendsto
  filter_upwards [he, ht.eventually heq, hc.continuousAt.eventually_ne hc0] with z hz hq hn x
  have hd : f z x = c z * (1 + scalarValue x (w z)) := by
    rw [hz]
    simp only [w, map_smul, smul_eq_mul]
    field_simp
  rw [hd, mul_inv, ← hq, map_smul, smul_eq_mul]
  ring

theorem div (hf : Coefficient f) (hg : Coefficient g) (h : g 0 0 ≠ 0) :
    Coefficient (fun z x => f z x / g z x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem sqrt (hf : Coefficient f) (h : 0 < f 0 0) :
    Coefficient (fun z x => Real.sqrt (f z x)) := by
  obtain ⟨c,u,hc,hu,h0,he⟩ := hf
  have hc0 : 0 < c 0 := by simpa [he.self_of_nhds 0, h0] using h
  have hs : AnalyticAt ℝ (fun z => Real.sqrt (c z)) 0 := by
    have hexp : AnalyticAt ℝ (fun z => Real.exp (Real.log (c z) * (1/2))) 0 :=
      analyticAt_rexp.comp (((analyticAt_id.log hc0).comp hc).fun_mul analyticAt_const)
    refine hexp.congr ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hc0)] with z hz
    exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hz _)).symm
  let w := fun z => (c z)⁻¹ • u z
  have hw : AnalyticAt ℝ w 0 := (hc.inv hc0.ne').smul hu
  have hw0 : w 0 = 0 := by simp [w,h0]
  obtain ⟨r,hr0,hr,heq⟩ := scalar_root
  have hrw : AnalyticAt ℝ (fun z => r (w z)) 0 := hr.comp_of_eq hw hw0
  refine ⟨_, fun z => Real.sqrt (c z) • r (w z), hs, hs.smul hrw, by simp [hw0,hr0], ?_⟩
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.continuousAt.tendsto
  filter_upwards [he,ht.eventually heq,hc.continuousAt.eventually (lt_mem_nhds hc0)] with z hz hq hn x
  have hd : f z x = c z * (1 + scalarValue x (w z)) := by
    rw [hz]
    simp only [w, map_smul, smul_eq_mul]
    field_simp
  rw [hd, Real.sqrt_mul hn.le, ← hq, map_smul, smul_eq_mul]
  ring

end Coefficient
end QG.Scalar.Geometry.Dirichlet
