import QG.Boson.LabelBounds.Schwartz
import QG.Boson.LabelShift

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology
namespace QG.Boson
open ScalarModel Labels LabelBounds

/-- Pointwise multiplication of a screen amplitude by a real weight. -/
def weightAmp (w : Space3 → ℝ) (f : Amp) : Amp :=
  fun k => (w k : ℂ) • f k

private def positionWeightedLp (m : ℕ) :=
  weightedSchwartz m measurable_positionWeight positionWeight_le_radialBound

private def momentumWeightedLp (m : ℕ) :=
  weightedSchwartz m measurable_momentumWeight momentumWeight_le_radialBound

private def weightedCoordinate (m : ℕ) (h : ℝ) (a : Component) (z : Label) : MomentumLp :=
  fieldScale h •
    (positionWeightedLp m (transformSchwartz (sliceComponent a z.1)) +
      Complex.I • momentumWeightedLp m (transformSchwartz (sliceComponent a z.2)))

private theorem weightedCoordinate_coe (m : ℕ) {h : ℝ} (hh : 0 < h) (a : Component) (z : Label) :
    (weightedCoordinate m h a z : Space3 → ℂ) =ᵐ[volume]
      fun k => weightAmp (labelWeight m) (amplitude h z) k a := by
  let p := positionWeightedLp m (transformSchwartz (sliceComponent a z.1))
  let q := momentumWeightedLp m (transformSchwartz (sliceComponent a z.2))
  filter_upwards [
    weightedSchwartz_coe m measurable_positionWeight positionWeight_le_radialBound
      (transformSchwartz (sliceComponent a z.1)),
    weightedSchwartz_coe m measurable_momentumWeight momentumWeight_le_radialBound
      (transformSchwartz (sliceComponent a z.2)),
    Lp.coeFn_smul (fieldScale h) (p + Complex.I • q), Lp.coeFn_add p (Complex.I • q),
    Lp.coeFn_smul Complex.I q] with k hp hq hscale hadd hsmul
  change (fieldScale h • (p + Complex.I • q) : MomentumLp) k = _
  rw [hscale, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
    show p k = _ from hp, show q k = _ from hq,
    ← fourierSlice_component, ← fourierSlice_component, amplitude_eq_weighted hh]
  simp only [weightAmp, weightedSlice, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem weightedCoordinate_continuous (m : ℕ) (h : ℝ) (a : Component) :
    Continuous (fun z => weightedCoordinate m h a z) := by
  have hp : Continuous (fun z : Label => positionWeightedLp m
      (transformSchwartz (sliceComponent a z.1))) :=
    (positionWeightedLp m).continuous.comp <| transformSchwartz.continuous.comp <|
      (sliceComponent a).continuous.comp continuous_fst
  have hq : Continuous (fun z : Label => momentumWeightedLp m
      (transformSchwartz (sliceComponent a z.2))) :=
    (momentumWeightedLp m).continuous.comp <| transformSchwartz.continuous.comp <|
      (sliceComponent a).continuous.comp continuous_snd
  exact (hp.add (hq.const_smul Complex.I)).const_smul (fieldScale h)

/-- The weighted label amplitude belongs to the screen amplitude subspace. -/
theorem weighted_amplitude_valid (m : ℕ) {h : ℝ} (hh : 0 < h) (z : Label) :
    Amplitude (weightAmp (labelWeight m) (amplitude h z)) := by
  refine ⟨fun a => MemLp.ae_eq (weightedCoordinate_coe m hh a z)
    (Lp.memLp (weightedCoordinate m h a z)), ?_⟩
  filter_upwards [(amplitude_valid hh z).2] with k hk
  exact screen_smul (labelWeight m k : ℂ) hk

private theorem weighted_amplitude_norm_continuous (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Continuous (fun z : Label => normAmp (weightAmp (labelWeight m) (amplitude h z))) := by
  have hnorm (z : Label) : normAmp (weightAmp (labelWeight m) (amplitude h z)) =
      Real.sqrt (∑ a : Component, ‖weightedCoordinate m h a z‖ ^ 2) := by
    let f := weightAmp (labelWeight m) (amplitude h z)
    have hpair (a : Component) :
        (∫ k, conj (f k a) * f k a) = ((‖weightedCoordinate m h a z‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = ⟪weightedCoordinate m h a z, weightedCoordinate m h a z⟫_ℂ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [weightedCoordinate_coe m hh a z] with k hk
          rw [hk, RCLike.inner_apply']
        _ = _ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm
    change normAmp f = _
    simp only [normAmp, pairAmp]
    rw [integral_finsetSum]
    · simp only [hpair, Complex.re_sum, Complex.ofReal_re]
    · intro a _
      have hLp := (weighted_amplitude_valid m hh z).1 a
      exact hLp.star.integrable_mul hLp
  simp_rw [hnorm]
  exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun a _ =>
    (weightedCoordinate_continuous m h a).norm.pow 2

theorem weightAmp_sub (w : Space3 → ℝ) (f g : Amp) :
    weightAmp w (f - g) = weightAmp w f - weightAmp w g := by
  funext k
  exact smul_sub (w k : ℂ) (f k) (g k)

/-- The amplitude map is continuous in the weighted (L^2) norm. -/
theorem weighted_amplitude_continuous (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Continuous (fun z : Label => ampLp (weightAmp (labelWeight m) (amplitude h z))) := by
  let f (z : Label) := weightAmp (labelWeight m) (amplitude h z)
  have hf (z : Label) := weighted_amplitude_valid m hh z
  have hd (y z : Label) : dist (ampLp (f y)) (ampLp (f z)) = normAmp (f (y - z)) := by
    rw [dist_eq_norm, ← ampLp_sub (hf y) (hf z), ampLp_norm (amplitude_sub (hf y) (hf z))]
    simp only [f, amplitude_sub_label, weightAmp_sub]
  change Continuous (fun z => ampLp (f z))
  apply continuous_iff_continuousAt.2
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hn : Continuous (fun y : Label => normAmp (f (y - z))) :=
    (weighted_amplitude_norm_continuous m hh).comp (continuous_id.sub continuous_const)
  have hzero : normAmp (f (z - z)) = 0 := (hd z z).symm.trans (dist_self _)
  simpa only [ContinuousAt, hd, hzero] using hn.continuousAt (x := z)

theorem label_weight_bounds (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∀ z : Label, Amplitude (weightAmp (labelWeight m) (amplitude h z))) ∧
      Continuous (fun z : Label => ampLp (weightAmp (labelWeight m) (amplitude h z))) :=
  ⟨weighted_amplitude_valid m hh, weighted_amplitude_continuous m hh⟩

end QG.Boson
