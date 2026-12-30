import QG.Geometry.Constraints.SobFunctions
import QG.Geometry.Constraints.Representatives

/-! Analytic fields vanishing at the origin of the parameter space.
The quadratic flag also records the extra three quarters of spatial
decay from the second factor. This part of the estimate is needed for
the integral of Δu and is stronger than the source-space estimate. -/

noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t d e : ℕ} {q q' : Bool} {f g : E → Function3}

def SobGerm (s d : ℕ) (quadratic : Bool) (f : E → Function3) : Prop :=
  ∃ F : E → Sob (s+1) d, F 0 = 0 ∧ AnalyticAt ℝ F 0 ∧
    (∀ᶠ y in 𝓝 0, f y = ⇑(sobValue s d (F y))) ∧
    (quadratic = true → HasFDerivAt F (0 : E →L[ℝ] Sob (s+1) d) 0 ∧ Decay (6+4*d) f)

def WithConstant (s : ℕ) (f : E → Function3) : Prop :=
  ∃ c : ℝ, SobGerm s 0 false (fun y x => f y x - c)

namespace SobGerm

theorem congr (hf : SobGerm s d q f) (he : f =ᶠ[𝓝 0] g) : SobGerm s d q g := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  exact ⟨F, hz, ha, he.symm.trans hF, fun h => ⟨(hq h).1, (hq h).2.congr he⟩⟩

theorem of_analytic {F : E → Sob (s+1) d} (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) :
    SobGerm s d false (fun y => ⇑(sobValue s d (F y))) :=
  ⟨F, hz, ha, .of_forall fun _ => rfl, by simp⟩

theorem of_linear (L : E →L[ℝ] Sob (s+1) d) :
    SobGerm s d false (fun y => ⇑(sobValue s d (L y))) :=
  of_analytic (L.analyticAt _) (map_zero L)

theorem of_quadratic (hf : SobGerm s d true f) : SobGerm s d q f := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  exact ⟨F, hz, ha, hF, fun _ => hq rfl⟩

theorem at_zero (hf : SobGerm s d q f) : f 0 = 0 := by
  obtain ⟨F, hz, _, hF, _⟩ := hf
  rw [hF.self_of_nhds, hz, map_zero]
  rfl

theorem zero (s d : ℕ) (q : Bool) : SobGerm s d q (0 : E → Function3) :=
  ⟨fun _ => 0, rfl, analyticAt_const, .of_forall fun _ => by rw [map_zero]; rfl,
    fun _ => ⟨hasFDerivAt_const _ _, Decay.zero _⟩⟩

theorem decay (hf : SobGerm s d q f) : Decay (3+4*d) f := by
  obtain ⟨F, _, ha, hF, _⟩ := hf
  exact (sobValue_decay ha).congr (hF.mono fun _ h => h.symm)

theorem improved (hf : SobGerm s d true f) : Decay (6+4*d) f := by
  obtain ⟨_, _, _, _, hq⟩ := hf
  exact (hq rfl).2

theorem smooth (hf : SobGerm s d q f) : ∀ᶠ y in 𝓝 0, ContDiff ℝ s (f y) := by
  obtain ⟨F, _, _, hF, _⟩ := hf
  filter_upwards [hF] with y hy
  rw [hy]
  exact sobValue_smooth s d (F y)

theorem differentiable (hf : SobGerm (s+1) d q f) :
    ∀ᶠ y in 𝓝 0, Differentiable ℝ (f y) :=
  hf.smooth.mono fun _ h => h.differentiable (by simp)

theorem lower (hf : SobGerm s d q f) (h : t ≤ s) : SobGerm t d q f := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  let L := forgetOrder (s+1) d (t+1) d
  refine ⟨L ∘ F, by simp only [Function.comp_apply, hz, map_zero],
    (L.analyticAt _).comp ha, ?_, ?_⟩
  · filter_upwards [hF] with y hy
    exact hy.trans (sobValue_forget h le_rfl (F y)).symm
  · intro he
    exact ⟨by simpa only [ContinuousLinearMap.comp_zero] using
      L.hasFDerivAt.comp 0 (hq he).1, (hq he).2⟩

theorem down (hf : SobGerm (s+1) d q f) : SobGerm s d q f := hf.lower (Nat.le_succ _)

theorem diff (hf : SobGerm (s+1) d q f) (i : Axis) :
    SobGerm s (d+1) false (Geometry.diff i f) := by
  obtain ⟨F, hz, ha, hF, _⟩ := hf
  let D := sobDeriv (s+1) d i
  apply (of_analytic ((D.analyticAt _).comp ha) (by rw [Function.comp_apply, hz, map_zero])).congr
  filter_upwards [hF] with y hy
  rw [Geometry.diff, hy, sobValue_deriv]
  rfl

theorem add (hf : SobGerm s d q f) (hg : SobGerm s d q g) :
    SobGerm s d q (fun y x => f y x + g y x) := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  obtain ⟨G, hz', hb, hG, hq'⟩ := hg
  refine ⟨_, by simp only [hz, hz', add_zero], ha.fun_add hb, ?_, fun h => ⟨?_, ?_⟩⟩
  · filter_upwards [hF, hG] with y hy hy'
    rw [hy, hy', map_add]
    rfl
  · simpa only [add_zero] using (hq h).1.fun_add (hq' h).1
  · exact (hq h).2.add (hq' h).2

theorem sub (hf : SobGerm s d q f) (hg : SobGerm s d q g) :
    SobGerm s d q (fun y x => f y x - g y x) := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  obtain ⟨G, hz', hb, hG, hq'⟩ := hg
  refine ⟨_, by simp only [hz, hz', sub_zero], ha.fun_sub hb, ?_, fun h => ⟨?_, ?_⟩⟩
  · filter_upwards [hF, hG] with y hy hy'
    rw [hy, hy', map_sub]
    rfl
  · simpa only [sub_zero] using (hq h).1.fun_sub (hq' h).1
  · exact (hq h).2.sub (hq' h).2

theorem scale (hf : SobGerm s d q f) (r : ℝ) : SobGerm s d q (fun y x => r * f y x) := by
  obtain ⟨F, hz, ha, hF, hq⟩ := hf
  refine ⟨fun y => r • F y, by simp only [hz, smul_zero], ha.const_smul (c := r), ?_, fun h => ⟨?_, ?_⟩⟩
  · filter_upwards [hF] with y hy
    rw [hy, map_smul]
    rfl
  · have hm := (hq h).1.const_smul r
    rw [smul_zero] at hm
    exact hm
  · simpa only [Nat.zero_add] using (Decay.const r).mul (hq h).2

theorem mul_const (hf : SobGerm s d q f) (r : ℝ) :
    SobGerm s d q (fun y x => f y x * r) :=
  (hf.scale r).congr (.of_forall fun _ => funext fun _ => mul_comm _ _)

theorem div_const (hf : SobGerm s d q f) (r : ℝ) :
    SobGerm s d q (fun y x => f y x / r) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

theorem sum {ι : Type*} {u : ι → E → Function3} (t : Finset ι)
    (h : ∀ i ∈ t, SobGerm s d q (u i)) : SobGerm s d q (fun y x => ∑ i ∈ t, u i y x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero s d q
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul (hf : SobGerm s d q f) (hg : SobGerm s e q' g) :
    SobGerm s (d+e) true (fun y x => f y x * g y x) := by
  have hd := hf.decay.mul hg.decay
  rw [show 3+4*d+(3+4*e) = 6+4*(d+e) by omega] at hd
  obtain ⟨F, hz, ha, hF, _⟩ := hf
  obtain ⟨G, hz', hb, hG, _⟩ := hg
  let B := sobMul s d e
  have hpair := ha.prod hb
  have h0 : (F 0, G 0) = (0 : Sob (s+1) d × Sob (s+1) e) := by rw [hz, hz']; rfl
  refine ⟨fun y => B (F y) (G y), by simp [hz], (B.analyticAt_bilinear _).comp hpair,
    ?_, fun _ => ⟨?_, hd⟩⟩
  · filter_upwards [hF, hG] with y hy hy'
    rw [hy, hy']
    exact (sobValue_mul s d e (F y) (G y)).symm
  · have hB := bilinear_deriv_at_zero B
    rw [← h0] at hB
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using
      hB.comp 0 hpair.differentiableAt.hasFDerivAt

theorem diff_mul (hf : SobGerm (s+1) d q f) (hg : SobGerm (s+1) e q' g) (i : Axis) :
    SobGerm s (d+e+1) true (Geometry.diff i (fun y x => f y x * g y x)) := by
  have h := hf.down.mul (hg.diff i)
  have h' := hg.down.mul (hf.diff i)
  rw [← Nat.add_assoc] at h
  rw [← Nat.add_assoc, Nat.add_comm e d] at h'
  apply (h.add h').congr
  filter_upwards [hf.differentiable, hg.differentiable] with y hy hy'
  exact funext fun x => (partialD_mul (hy x) (hy' x) i).symm

end SobGerm
end QG.Geometry
