import QG.Scalar.Measurements.Area.Traces.Scalar
import QG.Scalar.Measurements.Area.Traces.Response
import QG.Scalar.Measurements.Area.Traces.TensorDuality

/-! The marked flat inverse in every harmonic on the original smooth
domain. Tensor tests of zero integral retain compact transformed support.
The frame jet fixes both integration constants. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Cone Barriers

variable {c : Constants} {x : Realized c} {I : Band}

theorem mode_duality (c : Constants) (I : Band) :
    (markedModeInverse c I).ModeDuality modes :=
  markedModeInverse_modeDuality_of_rays c I (fun _ hz => annular_rays c I hz)

private theorem tensor_pair (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {J : Band} {G : Profile} (hG : smoothList G J.range) {j : ModeIndex} (hj : j.type ≠ .scalar)
    (hg : Test (G j)) (hm : (∫ t, G j t) = 0) :
    c.hbar * (pairAmp z (modeAmp c I j (transformShape G j))).im =
      -(∫ t,(flatObserver c I hz).response j t * deriv (G j) t) := by
  have hU := Observer.flat_rays c I hz
  obtain ⟨hF,hP⟩ := markedModeInverse_tensorFlux_otherBand c I hz hU hG hj
  simp only [transformShape,hj,ite_false] at hF hP
  have he := hP.symm.trans (tensor_flux_test hz hU hj hg hm hF)
  rw [transformShape, ite_eq_right hj]
  refine he.trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  by_cases ht : 0 < t
  · rw [Observer.response_flat c I hz j ht]
  · simp [image_eq_zero_of_notMem_tsupport (f := deriv (G j))
      (fun h => ht (hg.derivative.positive h))]

theorem tensor_read (e : Canonical.Background x) (I : Band) : TensorRead e I := by
  intro Y hY hy t ht j hj
  let o := physicalObserver e I hy
  obtain ⟨z,hz,hp,hl⟩ := annular_approx ((markedModeInverse c I).finite hY).1 hy
  have hlim := o.response_limit hz hl j
  have hzero : o.response j 0 = 0 := by simp [Observer.response]
  have he : o.response j t = Y j t := by
    refine tensor_test_unique hY j hlim.continuous hzero (o.response_tip j) ?_ t ht
    intro g hg hm
    obtain ⟨J,G,hIJ,hG,rfl⟩ := hg.profile I j
    have h₁ := (mode_pair_limit hY hIJ hG j hz hp).neg
    rw [neg_neg] at h₁
    exact tendsto_nhds_unique (hlim.test hg.derivative) (h₁.congr fun n => by
      rw [tensor_pair c I (hz n) hG hj hg hm,neg_neg])
  exact (o.response_eq j ht).symm.trans he

/-- The one inverse for a band is selected before all species, letters,
exhaustions, scales and priors. -/
def inverse (e : Canonical.Background x) (I : Band) : FlatInverse e modes I :=
  (markedModeInverse c I).toFlatInverse (observerRays e I) (mode_duality c I)
    (fun _ hY hy => weak_bundle e (scalar_read c I) (tensor_read e I) hY hy)

theorem inverse_eq (e : Canonical.Background x) (I : Band) :
    (inverse e I).inverse = (markedModeInverse c I).inverse := rfl

end QG.Scalar.Measurements.Area.Sky
