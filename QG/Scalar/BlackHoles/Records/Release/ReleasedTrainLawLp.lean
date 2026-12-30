import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasuredComparison

/-! Joint measurable kernels give measurable momentum L² classes. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology
open QG.ScalarModel QG.Boson

namespace QG.Scalar.Records

/-- A jointly measurable kernel with square-integrable sections gives a
Borel family in the corresponding separable L² space. -/
theorem releaseKernel_measurable_toLp {Z X E : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure X} [SFinite ν] [SecondCountableTopology (Lp E 2 ν)]
    {f : Z → X → E} (hf : Measurable (Function.uncurry f)) (hf₂ : ∀ z, MemLp (f z) 2 ν) :
    @Measurable Z (Lp E 2 ν) _ (borel _) (fun z => (hf₂ z).toLp (f z)) := by
  let : MeasurableSpace ↥(Lp E 2 ν) := borel _
  let L := fun z => (hf₂ z).toLp (f z)
  have hDist (v : Lp E 2 ν) : Measurable (fun z => dist (L z) v) := by
    let D : Z × X → E := fun p => f p.1 p.2 - v p.2
    have hD : Measurable D := hf.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    have hFormula (z : Z) : dist (L z) v =
        ((∫⁻ k, ‖D (z,k)‖ₑ ^ (2 : ℝ) ∂ν) ^ ((2 : ℝ)⁻¹)).toReal := by
      rw [dist_eq_norm, show v = (Lp.memLp v).toLp v from (Lp.toLp_coeFn v (Lp.memLp v)).symm,
        ← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      · simp only [D, Pi.sub_apply, ENNReal.toReal_ofNat, one_div]
      · exact ((hf₂ z).sub (Lp.memLp v)).aestronglyMeasurable
    simp_rw [hFormula]
    exact ((hD.enorm.pow_const _).lintegral_prod_right'.pow_const _).ennreal_toReal
  let balls : Set (Set (Lp E 2 ν)) := {s | ∃ v r, s = Metric.ball v r}
  have hBasis : IsTopologicalBasis balls := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro s ⟨v, r, rfl⟩
      exact Metric.isOpen_ball
    · intro v U hv hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU v hv
      exact ⟨Metric.ball v r, ⟨v, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  change @Measurable Z (Lp E 2 ν) _ (borel _) L
  rw [hBasis.borel_eq_generateFrom]
  refine measurable_generateFrom ?_
  rintro s ⟨v, r, rfl⟩
  exact measurableSet_lt (hDist v) measurable_const

/-- Joint measurability of the finitely many momentum components suffices
for measurability of their packed momentum L² class. -/
theorem releaseAmp_measurable_ampLp {Z : Type*} [MeasurableSpace Z] {a : Z → Amp}
    (ha : ∀ z, Amplitude (a z))
    (hComp : ∀ i, Measurable (fun p : Z × Space3 => a p.1 p.2 i)) :
    @Measurable Z RealFrameAmbient _ (borel _) (fun z => ampLp (a z)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  have hPack : Measurable (fun p : Z × Space3 => packFrame (a p.1) p.2) :=
    (EuclideanSpace.equiv Component ℂ).symm.continuous.measurable.comp (measurable_pi_iff.mpr hComp)
  simpa only [ampLp, dite_eq_left (ha _)] using
    (releaseKernel_measurable_toLp hPack (fun z => packFrame_memLp (a z) (ha z)))

end QG.Scalar.Records
