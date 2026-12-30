import QG.ScalarModel.WordArray
import QG.Foundations.Targets

/-! Compact uniformity via the product of the cutoff filter and the neighbourhood
filter of each time. The reverse implication uses the finite subcover theorem. -/

noncomputable section
open Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace QG.Recognition

variable {ι T V : Type*} {l : Filter ι} [TopologicalSpace T] {K : Set T}

theorem moving {Y : Type*} [PseudoMetricSpace Y] {F : ι → T → Y} {f : T → Y}
    (h : TendstoUniformlyOn F f l K) (hf : ContinuousOn f K) {t : T} (ht : t ∈ K) :
    Tendsto (fun p : ι × T => F p.1 p.2) (l ×ˢ 𝓝[K] t) (𝓝 (f t)) := by
  have hdist := tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    h.tendstoLocallyUniformlyOn t ht
  exact ((hf t ht).tendsto.comp tendsto_snd).congr_dist
    (tendsto_uniformity_iff_dist_tendsto_zero.mp hdist)

theorem compactUniform {Y : Type*} [PseudoMetricSpace Y] {F : ι → T → Y} {f : T → Y}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ t ∈ K, Tendsto (fun p : ι × T => F p.1 p.2) (l ×ˢ 𝓝[K] t) (𝓝 (f t))) :
    TendstoUniformlyOn F f l K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  simpa only [Function.comp_apply, dist_self] using
    (((hf t ht).tendsto.comp (tendsto_snd (f := l))).dist (h t ht))

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Pass a bounded sequence of operators to a moving vector. -/
theorem movingInput {A : ι → V →L[ℂ] V} {B : V →L[ℂ] V} {c : ℝ}
    (bound : ∀ i, ‖A i‖ ≤ c) (conv : ∀ v, Tendsto (fun i => A i v) l (𝓝 (B v)))
    {v : ι → V} {x : V} (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (B x)) := by
  apply (conv x).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (show Tendsto (fun i => c * dist x (v i)) l (𝓝 0) from ?_)
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _))
  · simpa using ((tendsto_const_nhds (x := x)).dist hv).const_mul c

/-- Unitaries with strongly continuous orbits act continuously on varying inputs. -/
theorem continuousAction (A : T → (V ≃ₗᵢ[ℂ] V)) (hc : ∀ v, Continuous fun t => A t v)
    {v : T → V} (hv : Continuous v) : Continuous fun t => A t (v t) := by
  refine continuous_iff_continuousAt.mpr fun t => ((hc (v t)).tendsto t).congr_dist ?_
  simp only [show ∀ s, dist (A s (v t)) (A s (v s)) = dist (v t) (v s) from
    fun s => (A s).isometry.dist_eq _ _]
  simpa using (tendsto_const_nhds (x := v t)).dist (hv.tendsto t)

variable {Z : Type*} [AddCommGroup Z] {hbar : ℝ}

/-- Joint continuity of all patterns in a regular system. -/
theorem patternContinuous [TopologicalSpace Z] (S : System Z V hbar)
    (hd : ∀ v, Continuous fun z => S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v)
    {d n : ℕ} (p : List (Slot Z d n)) :
    Continuous fun x : (Fin d → Z) × (Fin n → ℝ) => S.column (fill p x.1 x.2) := by
  induction p with
  | nil => exact continuous_const
  | cons b p ih =>
    cases b with
    | fixed b => exact (S.act b).continuous.comp ih
    | disp i =>
      let f := fun x : (Fin d → Z) × (Fin n → ℝ) => x.1 i
      have hf : Continuous f := by unfold f; fun_prop
      exact continuousAction (fun x => S.act (.disp (f x))) (fun v => (hd v).comp hf) ih
    | wait i =>
      let f := fun x : (Fin d → Z) × (Fin n → ℝ) => x.2 i
      have hf : Continuous f := by unfold f; fun_prop
      exact continuousAction (fun x => S.act (.wait (f x))) (fun v => (hu v).comp hf) ih

theorem columnUnit (S : System Z V hbar) (w : Word Z) :
    ‖S.column w‖ ^ 2 = 1 := by
  induction w with
  | nil =>
    rw [System.column, ← inner_self_eq_norm_sq (𝕜 := ℂ), S.normalized]
    rfl
  | cons b w ih => rwa [System.column, LinearIsometryEquiv.norm_map]

theorem columnDistance (S : System Z V hbar) (w u : Word Z) :
    dist (S.column w) (S.column u) =
      Real.sqrt (2 - 2 * (⟪S.column w, S.column u⟫_ℂ).re) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ),
    columnUnit, columnUnit, RCLike.re_to_complex]
  congr 1
  ring

end QG.Recognition
