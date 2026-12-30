import QG.Geometry.Constraints.SobGerm

/-! Adjoining spatial constants at offset zero. The analytic inverse
and square root are taken around one. The decaying part stays in the
same weighted space and its value at the parameter origin is zero. -/

noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t d : ℕ} {q : Bool} {f g : E → Function3}

theorem SobGerm.mul_right (hf : SobGerm s d q f) (hg : WithConstant s g) :
    SobGerm s d q (fun y x => f y x * g y x) := by
  obtain ⟨r, hr⟩ := hg
  apply (((hf.mul hr).of_quadratic).add (hf.mul_const r)).congr
  exact .of_forall fun _ => funext fun _ => by ring

theorem WithConstant.mul_left (hf : WithConstant s f) (hg : SobGerm s d q g) :
    SobGerm s d q (fun y x => f y x * g y x) :=
  (hg.mul_right hf).congr (.of_forall fun _ => funext fun _ => mul_comm _ _)

theorem SobGerm.adjoin (hf : SobGerm s 0 false f) : WithConstant s f :=
  ⟨0, hf.congr (.of_forall fun _ => funext fun _ => (sub_zero _).symm)⟩

namespace WithConstant

theorem congr (hf : WithConstant s f) (he : f =ᶠ[𝓝 0] g) : WithConstant s g := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨r, hr.congr ?_⟩
  filter_upwards [he] with y hy
  rw [hy]

theorem const (s : ℕ) (r : ℝ) : WithConstant s (fun (_ : E) (_ : Space3) => r) :=
  ⟨r, (SobGerm.zero s 0 false).congr (.of_forall fun _ => funext fun _ => (sub_self _).symm)⟩

theorem subtract (hf : WithConstant s f) {r : ℝ} (h : ∀ x, f 0 x = r) :
    SobGerm s 0 false (fun y x => f y x - r) := by
  obtain ⟨c, hc⟩ := hf
  have he : f 0 0 - c = 0 := congrFun hc.at_zero 0
  rw [h] at he
  rwa [sub_eq_zero.mp he]

theorem lower (hf : WithConstant s f) (h : t ≤ s) : WithConstant t f := by
  obtain ⟨r, hr⟩ := hf
  exact ⟨r, hr.lower h⟩

theorem down (hf : WithConstant (s+1) f) : WithConstant s f := hf.lower (Nat.le_succ _)

theorem decay (hf : WithConstant s f) : Decay 0 f := by
  obtain ⟨r, hr⟩ := hf
  apply ((hr.decay.weaken (Nat.zero_le _)).add (Decay.const r)).congr
  exact .of_forall fun _ => funext fun _ => sub_add_cancel _ _

theorem smooth (hf : WithConstant s f) : ∀ᶠ y in 𝓝 0, ContDiff ℝ s (f y) := by
  obtain ⟨r, hr⟩ := hf
  filter_upwards [hr.smooth] with y hy
  simpa only [sub_add_cancel] using hy.add (contDiff_const (c := r))

theorem diff (hf : WithConstant (s+1) f) (i : Axis) :
    SobGerm s 1 false (Geometry.diff i f) := by
  obtain ⟨r, hr⟩ := hf
  apply (hr.diff i).congr
  exact .of_forall fun _ => funext fun _ => by simp [Geometry.diff, partialD, fderiv_sub_const]

theorem add (hf : WithConstant s f) (hg : WithConstant s g) :
    WithConstant s (fun y x => f y x + g y x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c+d, (hc.add hd).congr (.of_forall fun _ => funext fun _ => by ring)⟩

theorem sub (hf : WithConstant s f) (hg : WithConstant s g) :
    WithConstant s (fun y x => f y x - g y x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c-d, (hc.sub hd).congr (.of_forall fun _ => funext fun _ => by ring)⟩

theorem mul (hf : WithConstant s f) (hg : WithConstant s g) :
    WithConstant s (fun y x => f y x * g y x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c*d, ((hc.mul_right ⟨d, hd⟩).add (hd.scale c)).congr ?_⟩
  exact .of_forall fun _ => funext fun _ => by ring

theorem sum {ι : Type*} {u : ι → E → Function3} (t : Finset ι)
    (h : ∀ i ∈ t, WithConstant s (u i)) : WithConstant s (fun y x => ∑ i ∈ t, u i y x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const s 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} {u : ι → E → Function3} (t : Finset ι)
    (h : ∀ i ∈ t, WithConstant s (u i)) : WithConstant s (fun y x => ∏ i ∈ t, u i y x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const s 1
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem inv (hf : WithConstant s f) (h : ∀ x, f 0 x = 1) :
    WithConstant s (fun y x => (f y x)⁻¹) := by
  obtain ⟨F, hz, ha, hF, _⟩ := hf.subtract h
  obtain ⟨R, hr, hb, hR⟩ := sob_reciprocal s
  refine ⟨1, (SobGerm.of_analytic (hb.comp_of_eq ha hz) (by simp [hz, hr])).congr ?_⟩
  have ht : Tendsto F (𝓝 0) (𝓝 0) := hz ▸ ha.continuousAt.tendsto
  filter_upwards [hF, ht.eventually hR] with y hy hv
  funext x
  have he := congrArg (fun u => sobValue s 0 u x) hv
  simp only [map_add, map_zero, BoundedContinuousFunction.add_apply] at he
  rw [congrFun (sobValue_mul s 0 0 (F y) (R (F y))) x,
    show (0 : BoundedField) x = 0 from rfl] at he
  have hx : f y x - 1 = sobValue s 0 (F y) x := congrFun hy x
  have hi : f y x * (1 + sobValue s 0 (R (F y)) x) = 1 := by rw [← hx] at he; linarith
  rw [inv_eq_of_mul_eq_one_right hi, Function.comp_apply]
  ring

theorem sqrt (hf : WithConstant s f) (h : ∀ x, f 0 x = 1) :
    WithConstant s (fun y x => Real.sqrt (f y x)) := by
  obtain ⟨F, hz, ha, hF, _⟩ := hf.subtract h
  obtain ⟨S, hr, hb, hS⟩ := sob_square_root s
  have hs := hb.comp_of_eq ha hz
  refine ⟨1, (SobGerm.of_analytic hs (by simp [hz, hr])).congr ?_⟩
  let G := fun y => 1 + sobValue s 0 (S (F y))
  have hp := eventually_positive (F := G) (y := 0)
    (continuousAt_const.add (((sobValue s 0).analyticAt _).comp hs).continuousAt)
    (by simp [G, hz, hr])
  have ht : Tendsto F (𝓝 0) (𝓝 0) := hz ▸ ha.continuousAt.tendsto
  filter_upwards [hF, ht.eventually hS, hp] with y hy hv hpos
  funext x
  have he := congrArg (fun u => sobValue s 0 u x) hv
  simp only [map_add, map_smul, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul] at he
  rw [congrFun (sobValue_mul s 0 0 (S (F y)) (S (F y))) x] at he
  have hx : f y x - 1 = sobValue s 0 (F y) x := congrFun hy x
  have hp' : 0 < 1 + sobValue s 0 (S (F y)) x := hpos x
  have hi : f y x = (1 + sobValue s 0 (S (F y)) x)^2 := by linarith
  rw [hi, Real.sqrt_sq hp'.le, Function.comp_apply]
  ring

end WithConstant
end QG.Geometry
