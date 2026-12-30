import QG.Geometry.Constraints.Weights
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Analytic germs with a spatial majorant. The decay index counts
quarters of one power of ⟨x⟩. All neighborhoods are in the parameter
space, uniformly over the whole coordinate space. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

abbrev BoundedField := Space3 →ᵇ ℝ

def weight (d : ℕ) (x : Space3) := (1 + ‖x‖ ^ 2) ^ (-((d : ℝ) / 4) / 2)

@[simp] theorem weight_zero (x : Space3) : weight 0 x = 1 := by simp [weight]

theorem weight_add (d e : ℕ) (x : Space3) :
    weight (d+e) x = weight d x * weight e x := by
  unfold weight
  rw [← Real.rpow_add (by positivity), Nat.cast_add]
  congr 1
  ring

theorem weight_bound (d : ℕ) (x : Space3) : ‖weight d x‖ ≤ 1 := by
  rw [weight, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith [(d.cast_nonneg (α := ℝ))])

def weightBCF (d : ℕ) : BoundedField :=
  BoundedContinuousFunction.ofNormedAddCommGroup (weight d)
    (by
      unfold weight
      apply Continuous.rpow_const (by fun_prop)
      intro x
      exact Or.inl (by positivity)) 1 (weight_bound d)

theorem weight_integrable {d : ℕ} (hd : 12 < d) : Integrable (weight d) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simp only [Space3, finrank_euclideanSpace, Fintype.card_fin]
  rw [lt_div_iff₀ (by norm_num)]
  exact_mod_cast hd

variable {g : Function3}

theorem integrable_bounded (hg : Integrable g) (F : BoundedField) :
    Integrable (fun x => g x * F x) :=
  hg.mul_bdd F.continuous.aestronglyMeasurable (.of_forall F.norm_coe_le_norm)

/-- Testing against any L¹ function is continuous for the supremum norm. -/
def testIntegral (hg : Integrable g) : BoundedField →L[ℝ] ℝ := by
  let L : BoundedField →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∫ x, g x * F x
      map_add' := fun F G => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact integral_add (integrable_bounded hg F) (integrable_bounded hg G)
      map_smul' := fun r F => by
        simp only [BoundedContinuousFunction.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_left_comm _ r, integral_const_mul] }
  refine L.mkContinuous (∫ x, ‖g x‖) fun F => ?_
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.norm.mul_const _) (.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d e : ℕ} {f h : E → Function3}

/-- Each derivative can have its own analytic radius. -/
def Decay (d : ℕ) (f : E → Function3) : Prop :=
  ∃ F : E → BoundedField, AnalyticAt ℝ F 0 ∧
    ∀ᶠ y in 𝓝 (0 : E), ∀ x, f y x = weight d x * F y x

theorem Decay.congr (hf : Decay d f) (he : f =ᶠ[𝓝 0] h) : Decay d h := by
  obtain ⟨F, ha, hF⟩ := hf
  refine ⟨F, ha, ?_⟩
  filter_upwards [he, hF] with y hy hfy
  rwa [← hy]

theorem Decay.zero (d : ℕ) : Decay d (0 : E → Function3) :=
  ⟨fun _ => 0, analyticAt_const, .of_forall fun _ _ => by simp⟩

theorem Decay.const (r : ℝ) : Decay 0 (fun (_ : E) (_ : Space3) => r) :=
  ⟨fun _ => BoundedContinuousFunction.const _ r, analyticAt_const, .of_forall fun _ _ => by simp⟩

theorem Decay.add (hf : Decay d f) (hh : Decay d h) :
    Decay d (fun y x => f y x + h y x) := by
  obtain ⟨F, ha, hF⟩ := hf
  obtain ⟨H, hb, hH⟩ := hh
  refine ⟨_, ha.fun_add hb, ?_⟩
  filter_upwards [hF, hH] with y hy hy' x
  rw [hy, hy', BoundedContinuousFunction.add_apply, mul_add]

theorem Decay.sub (hf : Decay d f) (hh : Decay d h) :
    Decay d (fun y x => f y x - h y x) := by
  obtain ⟨F, ha, hF⟩ := hf
  obtain ⟨H, hb, hH⟩ := hh
  refine ⟨_, ha.fun_sub hb, ?_⟩
  filter_upwards [hF, hH] with y hy hy' x
  rw [hy, hy', BoundedContinuousFunction.sub_apply, mul_sub]

theorem Decay.mul (hf : Decay d f) (hh : Decay e h) :
    Decay (d+e) (fun y x => f y x * h y x) := by
  obtain ⟨F, ha, hF⟩ := hf
  obtain ⟨H, hb, hH⟩ := hh
  refine ⟨_, ha.fun_mul hb, ?_⟩
  filter_upwards [hF, hH] with y hy hy' x
  rw [hy, hy', BoundedContinuousFunction.mul_apply, weight_add]
  ring

theorem Decay.weaken (hf : Decay d f) (hle : e ≤ d) : Decay e f := by
  obtain ⟨F, ha, hF⟩ := hf
  refine ⟨_, (analyticAt_const (v := weightBCF (d-e))).fun_mul ha, ?_⟩
  filter_upwards [hF] with y hy x
  rw [hy, BoundedContinuousFunction.mul_apply, ← mul_assoc]
  change _ = weight e x * weight (d-e) x * F y x
  rw [← weight_add, Nat.add_sub_of_le hle]

theorem Decay.sum {ι : Type*} {u : ι → E → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Decay d (u i)) : Decay d (fun y x => ∑ i ∈ s, u i y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Decay.zero d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Decay.prod {ι : Type*} {u : ι → E → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Decay 0 (u i)) : Decay 0 (fun y x => ∏ i ∈ s, u i y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Decay.const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hi := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ht := Decay.mul (h a (Finset.mem_insert_self _ _)) hi
    simpa only [Nat.add_zero] using ht

theorem Decay.eval (hf : Decay d f) (x : Space3) : AnalyticAt ℝ (fun y => f y x) 0 := by
  obtain ⟨F, ha, hF⟩ := hf.weaken (Nat.zero_le d)
  apply (((BoundedContinuousFunction.evalCLM ℝ x).analyticAt _).comp ha).congr
  filter_upwards [hF] with y hy
  simp [hy]

theorem Decay.integral (hf : Decay d f) (hd : 12 < d) :
    (∀ᶠ y in 𝓝 0, Integrable (f y)) ∧ AnalyticAt ℝ (fun y => ∫ x, f y x) 0 := by
  obtain ⟨F, ha, hF⟩ := hf
  have hi := weight_integrable hd
  constructor
  · filter_upwards [hF] with y hy
    rw [funext hy]
    exact integrable_bounded hi _
  · apply (((testIntegral hi).analyticAt _).comp ha).congr
    filter_upwards [hF] with y hy
    rw [funext hy]
    rfl

def variation (f : E → Function3) {n : ℕ} (v : Fin n → E) : Function3 :=
  fun x => iteratedFDeriv ℝ n (fun y => f y x) 0 v

theorem variation_weight {n : ℕ} {F : E → BoundedField} (ha : AnalyticAt ℝ F 0)
    (hF : ∀ᶠ y in 𝓝 (0 : E), ∀ x, f y x = weight d x * F y x) (v : Fin n → E) (x : Space3) :
    variation f v x = weight d x * iteratedFDeriv ℝ n F 0 v x := by
  let L := weight d x • (BoundedContinuousFunction.evalCLM (β := ℝ) ℝ x)
  have he : (fun y => f y x) =ᶠ[𝓝 0] L ∘ F := hF.mono fun y hy => hy x
  rw [Geometry.variation, (he.iteratedFDeriv ℝ n).eq_of_nhds,
    L.iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  rfl

/-- All mixed derivatives may pass under the integral. The differentiated
density itself is integrable for each tuple of directions. -/
theorem Decay.integral_variation (hf : Decay d f) (hd : 12 < d) {n : ℕ} (v : Fin n → E) :
    Integrable (variation f v) ∧
      iteratedFDeriv ℝ n (fun y => ∫ x, f y x) 0 v = ∫ x, variation f v x := by
  obtain ⟨F, ha, hF⟩ := hf
  have hi := weight_integrable hd
  have he : (fun y => ∫ x, f y x) =ᶠ[𝓝 0] testIntegral hi ∘ F := by
    filter_upwards [hF] with y hy
    rw [funext hy]
    rfl
  rw [funext (variation_weight ha hF v), (he.iteratedFDeriv ℝ n).eq_of_nhds,
    (testIntegral hi).iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  exact ⟨integrable_bounded hi _, rfl⟩

end QG.Geometry
