import QG.Boson.Motion
import QG.Boson.GraphCore

/-! Strong continuity for all boosts in the finite-matrix topology and
all positive dilations. The continuous test sections suffice by totality.
The a.e. convergence argument uses the exact invariant norm, so no
uniform compact support after transport is needed. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition

private theorem integral_fibreNormSq {f : Amp} (hf : Amplitude f) :
    (∫ k, fibreNormSq (f k)) = ‖ampLp f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ampLp_inner hf hf, pairAmp,
    ← integral_re (amplitude_integrable hf hf)]
  exact integral_congr_ae (Eventually.of_forall fun k => (pairFibre_self_re (f k)).symm)

/-- Lower semicontinuity of the squared norm of the sum, with the
parallelogram law, gives convergence in the one-particle norm. -/
private theorem ampLp_of_ae {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Amp} {v : Amp} (hu : ∀ i, Amplitude (u i)) (hv : Amplitude v)
    (he : ∀ i, pairAmp (u i) (u i) = pairAmp v v)
    (ht : ∀ᵐ k ∂volume, ∀ a, Tendsto (fun i => u i k a) l (𝓝 (v k a))) :
    Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp v)) := by
  let b (k : Space3) := fibreNormSq ((v + v) k)
  let g (i : ι) (k : Space3) := min (fibreNormSq ((u i + v) k)) (b k)
  have hb : Integrable b volume := integrable_fibreNormSq (amplitude_add hv hv)
  have hg (i : ι) : Integrable (g i) volume :=
    (integrable_fibreNormSq (amplitude_add (hu i) hv)).inf hb
  have hlim : Tendsto (fun i => ∫ k, g i k) l (𝓝 (∫ k, b k)) := by
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun i => (hg i).aestronglyMeasurable) ?_ hb ?_
    · refine Eventually.of_forall fun i => Eventually.of_forall fun k => ?_
      have hn (f : Fibre) : 0 ≤ fibreNormSq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (show 0 ≤ g i k from le_min (hn _) (hn _))]
      exact min_le_right _ _
    filter_upwards [ht] with k hk
    have hn : Tendsto (fun i => fibreNormSq ((u i + v) k)) l (𝓝 (b k)) := by
      unfold b fibreNormSq
      simp only [Pi.add_apply]
      exact tendsto_finsetSum _ fun a _ => ((hk a).add_const _).norm.pow 2
    simpa only [min_self] using hn.min (tendsto_const_nhds (x := b k))
  have hd : Tendsto (fun i => ‖ampLp (u i) - ampLp v‖ ^ 2) l (𝓝 0) := by
    have h0 := hlim.const_sub (∫ k, b k)
    rw [sub_self] at h0
    refine squeeze_zero (fun _ => sq_nonneg _) (fun i => ?_) h0
    have hle := integral_mono (hg i) (integrable_fibreNormSq (amplitude_add (hu i) hv))
      (fun k => min_le_left _ _)
    have hn : ‖ampLp (u i)‖ ^ 2 = ‖ampLp v‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (ampLp v),
        ampLp_inner (hu i) (hu i), ampLp_inner hv hv, he]
    have hp := parallelogram_law_with_norm ℂ (ampLp (u i)) (ampLp v)
    have hp' := parallelogram_law_with_norm ℂ (ampLp v) (ampLp v)
    rw [sub_self, norm_zero, zero_pow (by decide), add_zero] at hp'
    rw [integral_fibreNormSq (amplitude_add (hu i) hv), ampLp_add (hu i) hv] at hle
    dsimp only [b]
    rw [integral_fibreNormSq (amplitude_add hv hv), ampLp_add hv hv]
    linarith
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hd.sqrt

private theorem amplitude_at {k : Space3} (hk : k ≠ 0) (z : Label) (a : Component) :
    ContinuousAt (fun p => amplitude 1 z p a) k := by
  have hf (s : Slice) : Continuous (fun p => fourierSlice s p a) := by
    simp_rw [Labels.fourierSlice_component]
    exact SchwartzMap.continuous _
  unfold amplitude
  apply ContinuousAt.div
  · exact (((Complex.continuous_ofReal.comp continuous_norm).mul (hf z.1)).add
      (continuous_const.mul (hf z.2))).continuousAt
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul continuousAt_id.norm).sqrt)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (norm_pos_iff.mpr hk))).ne'

/-- Use the ordinary finite-dimensional operator norm topology. -/
def boostMatrix (A : Lorentz) : Four →L[ℝ] Four :=
  A.L.toLinearMap.toContinuousLinearMap

private theorem preimage_component (A : Lorentz) (k : Space3) (j : Axis) :
    momentumMap (inverseBoost A) k j = minkowski (nullVec k) (A.L (0, axis j)) := by
  have h := A.metric (A.L.symm (nullVec k)) (0,axis j)
  rw [A.L.apply_symm_apply] at h
  rw [h]
  simp [minkowski, axis, EuclideanSpace.inner_single_right, momentumMap, inverseBoost]

variable {X : Type} [TopologicalSpace X] {g : X → Lorentz}

private theorem preimage_continuous (hg : Continuous (boostMatrix ∘ g)) (k : Space3) :
    Continuous fun x => momentumMap (inverseBoost (g x)) k := by
  apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    (f := fun x j => momentumMap (inverseBoost (g x)) k j)
  refine continuous_pi fun j => ?_
  simp only [preimage_component]
  have hl : Continuous (fun x => (g x).L (0,axis j)) :=
    hg.clm_apply continuous_const
  exact (continuous_const.mul hl.fst).add (continuous_const.inner hl.snd)

private theorem moving_screen (hg : Continuous (boostMatrix ∘ g)) {x : X}
    {k : X → Space3} (hk : ContinuousAt k x) (hn : k x ≠ 0) (r i : Axis) :
    ContinuousAt (fun y => screenMap (g y) (k y) r i) x := by
  let v (y : X) := axis r - (k y r / ‖k y‖ ^ 2) • k y
  have hcoord : ContinuousAt (fun y => k y r) x :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) r).continuousAt.comp hk
  have hv : ContinuousAt v x :=
    continuousAt_const.sub ((hcoord.div (hk.norm.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul hk)
  have ha : ContinuousAt (fun y => (g y).L (0, v y)) x :=
    hg.continuousAt.clm_apply (continuousAt_const.prodMk hv)
  have hp : ContinuousAt (fun y => (g y).L (nullVec (k y))) x :=
    hg.continuousAt.clm_apply (hk.norm.prodMk hk)
  have he : ContinuousAt (fun y => ((g y).L (0, v y)).2 -
      (((g y).L (0,v y)).1 / ((g y).L (nullVec (k y))).1) • ((g y).L (nullVec (k y))).2) x :=
    ha.snd.sub ((ha.fst.div hp.fst (momentum_time_pos _ hn).ne').smul hp.snd)
  exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).continuousAt.comp he

private theorem moving_boost (hg : Continuous (boostMatrix ∘ g)) {k : Space3} (hk : k ≠ 0)
    (z : Label) (a : Component) (x : X) :
    ContinuousAt (fun y => transformAmp (g y) (amplitude 1 z) k a) x := by
  let p (y : X) := momentumMap (inverseBoost (g y)) k
  have hp : ContinuousAt p x := (preimage_continuous hg k).continuousAt
  have hn : p x ≠ 0 := momentum_ne_zero _ hk
  have hv (b : Component) : ContinuousAt (fun y => amplitude 1 z (p y) b) x :=
    (amplitude_at hn z b).comp hp
  have hM (r i : Axis) := moving_screen hg hp hn r i
  unfold transformAmp
  apply ContinuousAt.mul
  · exact Complex.continuous_ofReal.continuousAt.comp
      (hp.norm.div continuousAt_const (norm_ne_zero_iff.mpr hk)).sqrt
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change Tendsto (fun y => ∑ r, ∑ s, (↑(screenMap (g y) (p y) r i *
        screenMap (g y) (p y) s j) : ℂ) * amplitude 1 z (p y) (tt r s)) (𝓝 x) _
    exact tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ =>
      ((hM r i).mul (hM s j)).tendsto.ofReal.mul (hv _).tendsto
  · exact hv sc

private theorem moving_scaling {k : Space3} (hk : k ≠ 0)
    (z : Label) (a : Component) (x : Set.Ioi (0 : ℝ)) :
    ContinuousAt (fun y : Set.Ioi (0 : ℝ) => dilate y (amplitude 1 z) k a) x := by
  have ht : ContinuousAt (fun y : Set.Ioi (0 : ℝ) => (y : ℝ)) x :=
    continuous_subtype_val.continuousAt
  have hx : (x : ℝ) ≠ 0 := (show 0 < (x : ℝ) from x.property).ne'
  exact Tendsto.mul ((ht.tendsto.rpow_const (p := 3/2) (.inl hx)).ofReal)
    ((amplitude_at (smul_ne_zero hx hk) z a).comp (f := fun t : Set.Ioi (0 : ℝ) => (t : ℝ) • k)
      (ht.smul continuousAt_const)).tendsto

namespace Sectors
variable {H : Hilbert} (S : Sectors H)

private theorem motion_total :
    Total (fun z : Label => S.expVec (amplitude 1 z)) := by
  rw [totalSpan]
  apply (S.annular_dense one_pos).mono
  exact Submodule.span_mono (Set.image_subset_range _ _)

private theorem boost_family [FirstCountableTopology X] (hg : Continuous (boostMatrix ∘ g))
    (v : H.E) : Continuous fun x => S.boost (g x) v := by
  refine continuous_iff_continuousAt.mpr fun x =>
    unitary_tendsto_of_total S.motion_total (fun y => S.boost (g y)) (S.boost (g x)) ?_ v
  intro z
  have hz := amplitude_valid one_pos z
  simp only [S.helicity _ _ hz]
  have ha (y : X) := transform_valid (g y) hz
  apply S.expVec_tendsto ha (ha x)
  refine ampLp_of_ae ha (ha x) (fun i => ?_) ?_
  · rw [transform_pair _ hz hz, transform_pair _ hz hz]
  filter_upwards [ae_momentum_ne_zero] with k hk
  exact fun a => (moving_boost hg hk z a x).tendsto

/-- Strong continuity along every continuous family of Lorentz matrices. -/
theorem boost_continuous (hg : Continuous (boostMatrix ∘ g)) (v : H.E) :
    Continuous fun x => S.boost (g x) v := by
  let _ := TopologicalSpace.induced boostMatrix inferInstance
  have hind : Topology.IsInducing boostMatrix := ⟨rfl⟩
  let _ := hind.firstCountableTopology
  have h : Continuous fun A => S.boost A v := S.boost_family (g := id) hind.continuous v
  exact h.comp (hind.continuous_iff.mpr hg)

theorem scaling_continuous (v : H.E) :
    ContinuousOn (fun t => S.scaling t v) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x =>
    unitary_tendsto_of_total S.motion_total (fun y : Set.Ioi (0 : ℝ) => S.scaling y)
      (S.scaling x) ?_ v
  intro z
  have hz := amplitude_valid one_pos z
  have hp (i : Set.Ioi (0 : ℝ)) : 0 < (i : ℝ) := i.property
  simp only [S.scalingLaw _ (hp _) _ hz]
  have ha (i : Set.Ioi (0 : ℝ)) := dilate_valid (hp i) hz
  apply S.expVec_tendsto ha (ha x)
  refine ampLp_of_ae ha (ha x) (fun i => ?_) ?_
  · rw [dilate_pair (hp i), dilate_pair (hp x)]
  filter_upwards [ae_momentum_ne_zero] with k hk
  exact fun a => (moving_scaling hk z a x).tendsto

end Sectors

end QG.Boson
