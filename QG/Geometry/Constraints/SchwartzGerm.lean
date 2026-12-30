import QG.Geometry.Constraints.WeightedDensity
import QG.Geometry.Constraints.BranchRadius
import QG.Geometry.Constraints.RayCoeff

/-! Schwartz continuity across planes, for the triangular step in Volume I. A single
weighted analytic extension supplies every Taylor order, even at degrees strictly greater
than the original arity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {s j : ℕ} {c : Constants} {f g : Label → ℝ}

/-- A germ in the Schwartz topology that factors through the weighted
norm with s+3 derivatives on Q and s+2 on P. -/
def WeightedGerm (s : ℕ) (f : Label → ℝ) : Prop :=
  ∃ F : FreeData s → ℝ, AnalyticAt ℝ F 0 ∧ f =ᶠ[𝓝 0] F ∘ includeLabel s

theorem SolutionGerm.agrees_schwartz (S : SolutionGerm c s) (C : Chart c) (hs : 5 ≤ s) :
    S.atLabel =ᶠ[𝓝 0] C.solve := by
  have ht := (includeLabel s).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually (S.near hs C.radii.2), smallData_nhds C.radii.1] with z hz hz'
  obtain ⟨hr, hn, hc⟩ := hz z rfl
  exact (C.branch z hz').2.2.2 _ hr hn hc

theorem energy_germ (C : Chart c) (hs : 5 ≤ s) : WeightedGerm s C.energy := by
  let S := einsteinGerm c s
  refine ⟨S.energy, S.energy_analytic, ?_⟩
  exact (S.agrees_schwartz C hs).symm.mono fun _ h => congrArg (adm c) h

theorem density_germ (C : Chart c) (ν : Contraction j) (hj : 2 ≤ j)
    (hs : 5 ≤ s) (hν : ∀ a ∈ ν.factors, a.derivatives ≤ s) :
    WeightedGerm s (fun z => ∫ x, ν.density C z x) := by
  let S := einsteinGerm c s
  let F (Z : FreeData s) := ∫ x, (readData Z).density c (readPotential (S.solve Z)) ν x
  refine ⟨F, ((S.bounds.density c ν hν).integral (by omega)).2, ?_⟩
  filter_upwards [S.agrees_schwartz C hs] with z hz
  change _ = ∫ x, (readData (includeLabel s z)).density c (S.atLabel z) ν x
  rw [readData_include, hz, Fields.density_label]

namespace WeightedGerm

theorem zero (s : ℕ) : WeightedGerm s 0 :=
  ⟨fun _ => 0, analyticAt_const, .of_forall fun _ => rfl⟩

theorem add (hf : WeightedGerm s f) (hg : WeightedGerm s g) :
    WeightedGerm s (fun z => f z + g z) := by
  obtain ⟨F, ha, hF⟩ := hf
  obtain ⟨G, hb, hG⟩ := hg
  exact ⟨_, ha.fun_add hb, hF.add hG⟩

theorem scale (hf : WeightedGerm s f) (r : ℝ) : WeightedGerm s (fun z => r * f z) := by
  obtain ⟨F, ha, hF⟩ := hf
  exact ⟨_, (analyticAt_const (v := r)).fun_mul ha, hF.mono fun _ h => congrArg (r * ·) h⟩

/-- A single continuous multilinear map on Schwartz labels gives all
mixed derivatives on arbitrary finite planes. -/
theorem mixed (hf : WeightedGerm s f) (n : ℕ) :
    ∃ A : Label [×n]→L[ℝ] ℝ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Label) (v : Fin n → E),
      iteratedFDeriv ℝ n (fun y => f (L y)) 0 v = A (fun i => L (v i)) := by
  obtain ⟨F, ⟨p, r, hp⟩, he⟩ := hf
  refine ⟨(iteratedFDeriv ℝ n F 0).compContinuousLinearMap (fun _ => includeLabel s), ?_⟩
  intro E _ _ _ L v
  let B := includeLabel s ∘L L.toContinuousLinearMap
  have ht := L.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero L)
  have he' : (fun y => f (L y)) =ᶠ[𝓝 0] F ∘ B := ht.eventually he
  have h : HasFPowerSeriesAt F p (B 0) := by rw [map_zero]; exact ⟨r, hp⟩
  obtain ⟨_, hb⟩ := h.compContinuousLinearMap
  rw [(he'.iteratedFDeriv ℝ n).eq_of_nhds, hb.iteratedFDeriv_eq_sum_of_completeSpace,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  rfl

theorem ray (hf : WeightedGerm s f) (n : ℕ) :
    ∃ A : Label [×n]→L[ℝ] ℝ, ∀ z : Label,
      iteratedDeriv n (fun t : ℝ => f (t • z)) 0 = A (fun _ => z) := by
  obtain ⟨F, ha, he⟩ := hf
  refine ⟨(iteratedFDeriv ℝ n F 0).compContinuousLinearMap (fun _ => includeLabel s), fun z => ?_⟩
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ z)
  have he' : (fun t : ℝ => f (t • z)) =ᶠ[𝓝 0] fun t : ℝ => F (t • includeLabel s z) := by
    filter_upwards [ht.eventually he] with t h
    rw [h, Function.comp_apply, map_smul]
  rw [he'.iteratedDeriv_eq, iteratedDeriv_ray ha]
  rfl

theorem continuous_deriv (hf : WeightedGerm s f) (n : ℕ) :
    Continuous (fun z : Label => iteratedDeriv n (fun t : ℝ => f (t • z)) 0) := by
  obtain ⟨A, hA⟩ := hf.ray n
  rw [funext hA]
  exact A.cont.comp (continuous_pi fun _ => continuous_id)

theorem continuous_ray (hf : WeightedGerm s f) (n : ℕ) :
    Continuous (fun z : Label => rayCoeff n (fun t : ℝ => f (t • z))) :=
  (hf.continuous_deriv n).div_const _

end WeightedGerm

theorem density_germ_eventually (C : Chart c) (ν : Contraction j) (hj : 2 ≤ j) :
    ∀ᶠ s in atTop, WeightedGerm s (fun z => ∫ x, ν.density C z x) := by
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (ν.factors.map Factor.derivatives).sum]
    with s hs h
  exact density_germ C ν hj hs fun a ha =>
    (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans h

private theorem block_germ (C : Chart c) (l : List (ℝ × Contraction j)) (hj : ∀ _a ∈ l, 2 ≤ j) :
    ∀ᶠ s in atTop, WeightedGerm s
      (fun z => (l.map fun a => a.1 * ∫ x, a.2.density C z x).sum) := by
  induction l with
  | nil => exact .of_forall WeightedGerm.zero
  | cons a l ih =>
    filter_upwards [density_germ_eventually C a.2 (hj a (by simp)),
      ih (fun b hb => hj b (List.mem_cons_of_mem _ hb))] with s ha hl
    exact (ha.scale a.1).add hl

theorem series_germ_eventually (C : Chart c) (b : Series) (d : ℕ) :
    ∀ᶠ s in atTop, WeightedGerm s (b.germ C d) := by
  induction d with
  | zero =>
    rw [germ_protected b C (by decide : 0 ≤ 4)]
    exact (eventually_ge_atTop 5).mono fun _ hs => energy_germ C hs
  | succ d ih =>
    have hj (a) (ha : a ∈ b.coeff (d+1)) : 2 ≤ d+1 := by
      by_contra! ht
      rw [b.protect _ (by omega)] at ha
      exact List.not_mem_nil ha
    filter_upwards [ih, block_germ C (b.coeff (d+1)) hj] with s hd hl
    have he : b.germ C (d+1) = fun z => b.germ C d z +
        ((b.coeff (d+1)).map fun a => a.1 * ∫ x, a.2.density C z x).sum := by
      funext z
      rw [Series.germ, Series.germ, Finset.sum_range_succ, add_assoc]
    rw [he]
    exact hd.add hl

theorem energy_ray_continuous (C : Chart c) (n : ℕ) :
    Continuous (fun z : Label => rayCoeff n (fun t : ℝ => C.energy (t • z))) :=
  (energy_germ C le_rfl).continuous_ray n

theorem density_ray_continuous (C : Chart c) (ν : Contraction j) (hj : 2 ≤ j) (n : ℕ) :
    Continuous (fun z : Label => rayCoeff n (fun t : ℝ => ∫ x, ν.density C (t • z) x)) :=
  (density_germ_eventually C ν hj).exists.choose_spec.continuous_ray n

theorem series_ray_continuous (C : Chart c) (b : Series) (d n : ℕ) :
    Continuous (fun z : Label => rayCoeff n (fun t : ℝ => b.germ C d (t • z))) :=
  (series_germ_eventually C b d).exists.choose_spec.continuous_ray n

end QG.Geometry
