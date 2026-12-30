import QG.Cutoffs.Counts
import QG.Recognition.Selection

/-! Select one onto unitary per site. The predicates used for this
choice depend only on the actual vector lists. Their verification
may use different count thresholds for different shape boxes. -/

noncomputable section
open Filter Finsupp TopologicalSpace
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar}

theorem registerSites (v : ∀ a, ℕ → (r.H a).E) (w : ℕ → C.H.E)
    (hg : ∀ bg bs j k, Tendsto
      (fun i : Setting bg bs r.series.threshold => ⟪v (site i) j,v (site i) k⟫_ℂ)
      (Setting.removal bg bs r.series.threshold) (𝓝 ⟪w j,w k⟫_ℂ)) :
    ∃ U : Placement r C, ∀ bg bs j, Tendsto
      (fun i : Setting bg bs r.series.threshold => U (site i) (v (site i) j))
      (Setting.removal bg bs r.series.threshold) (𝓝 (w j)) := by
  classical
  have hE (a : Site) : ¬FiniteDimensional ℂ (r.H a).E :=
    oscillatorInfinite (r.law a none) a.hg
  have hH : ¬FiniteDimensional ℂ C.H.E := by
    apply infiniteOfPair C.D.S
    · rw [C.skew]; exact sigmaSkew
    · rw [C.skew]; exact sigmaScale
    · rw [C.skew]; exact physicalPair (r.array 1 1 actualLevel)
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let P := fun a n => ∃ J : Unitary (r.H a) C.H, ∀ j : Fin n, ‖J (v a j) - w j‖ < δ n
  have h0 (a) : P a 0 := ⟨Registration.equivOfSeparableInfinite (hE a) hH,fun j => Fin.elim0 j⟩
  have hp (bg bs n : ℕ) :
      ∀ᶠ i in Setting.removal bg bs r.series.threshold, P (site i) n :=
    Registration.finiteRegistration (fun i => (r.H (site i)).E)
      (Setting.removal bg bs r.series.threshold) (fun _ => inferInstance) (fun _ => inferInstance)
      inferInstance inferInstance inferInstance (fun i => hE (site i)) hH n
      (fun i j => v (site i) j) (fun j => w j) (fun j k => hg bg bs j k) (δ n)
      (by unfold δ; positivity)
  let N (a : Site) := Nat.findGreatest (P a) (min a.g a.s)
  have hN (a) : P a (N a) := Nat.findGreatest_spec (Nat.zero_le _) (h0 a)
  choose U hu using hN
  refine ⟨U,fun bg bs j => ?_⟩
  have hlim : Tendsto (fun i => N (site i)) (Setting.removal bg bs r.series.threshold) atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    have hi : ∀ᶠ i in Setting.removal bg bs r.series.threshold, n ≤ min i.g i.s :=
      Setting.eventually_removal.mpr ⟨n,fun _ => le_min⟩
    filter_upwards [hi,hp bg bs n] with i h₁ h₂
    exact Nat.le_findGreatest h₁ h₂
  have he : Tendsto (fun i => δ (N (site i))) (Setting.removal bg bs r.series.threshold) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hlim
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (eventually_ge_atTop (j+1)),he.eventually_lt_const hε]
    with i hi hi'
  rw [dist_eq_norm]
  exact lt_trans (hu (site i) ⟨j,hi⟩) hi'

theorem totalLabels (r : Regulator c) (C : Continuum c.hbar) :
    ∃ f : ℕ → Label, Total (C.D.displaced ∘ f) := by
  let := labelSeparable r.original
  refine ⟨denseSeq Label, (totalSpan _).mpr ?_⟩
  apply Dense.of_closure
  apply ((totalSpan _).mp (coreTotal C.core)).mono
  rw [← Submodule.topologicalClosure_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  apply closure_mono (Submodule.subset_span (R := ℂ))
  rw [Set.range_comp]
  exact mem_closure_image (C.strong C.D.S.vacuum).continuousAt (denseRange_denseSeq Label z)

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {l : Filter ι} {x : ι → V} {y : V} {v : ι → ℕ → V} {w : ℕ → V}

/-- The moving probes need only be total in the limit. Every norm is
the Hilbert norm. No operator on a completed word space is assumed. -/
theorem tendstoOnMovingTotal (hw : Total w) (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 (w j)))
    (hn : Tendsto (fun i => ‖x i‖) l (𝓝 ‖y‖))
    (hp : ∀ j, Tendsto (fun i => ⟪v i j,x i⟫_ℂ) l (𝓝 ⟪w j,y⟫_ℂ)) :
    Tendsto x l (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp hw y (ε / 3) (by positivity)
  let a (i : ι) := linearCombination ℂ (v i) f
  let b := linearCombination ℂ w f
  have ha : Tendsto a l (𝓝 b) := by
    simp only [a,b,linearCombination_apply,Finsupp.sum]
    exact tendsto_finsetSum _ fun j _ => (hv j).const_smul (f j)
  have hi : Tendsto (fun i => ⟪a i,x i⟫_ℂ) l (𝓝 ⟪b,y⟫_ℂ) := by
    simp only [a,b,linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left]
    exact tendsto_finsetSum _ fun j _ => (hp j).const_mul _
  have hd : Tendsto (fun i => dist (a i) (x i)) l (𝓝 (dist b y)) := by
    have hs : Tendsto (fun i => dist (a i) (x i) ^ 2) l (𝓝 (dist b y ^ 2)) := by
      simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
      exact ((ha.norm.pow 2).sub (((Complex.continuous_re.tendsto _).comp hi).const_mul 2)).add
        (hn.pow 2)
    simpa only [Real.sqrt_sq dist_nonneg] using hs.sqrt
  change dist y b < ε / 3 at hf
  rw [dist_comm] at hf
  filter_upwards [hd.eventually_lt_const hf, Metric.tendsto_nhds.mp ha (ε / 3) (by positivity)]
    with i hi hi'
  apply lt_of_le_of_lt (dist_triangle4 _ (a i) b _)
  rw [dist_comm _ (a i)]
  linarith

end QG.Witness
