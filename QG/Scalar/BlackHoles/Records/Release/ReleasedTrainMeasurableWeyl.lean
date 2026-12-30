import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainNativeChart

/-! Strong measurability of the actual right Weyl given measurability of
its Hilbert-space amplitude, with the inverse on the same split. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.Boson QG.Oscillator QG.Witness QG.Recognition

namespace QG.Scalar.Records

variable {A H K : Hilbert}

private theorem liftRight_inverse (P : Split A H K) (U : Unitary H H) :
    (P.right.pull (unitaryOp U.symm)).comp (P.right.pull (unitaryOp U)) = 1 := by
  apply onTotal (pairTotal P)
  rintro ⟨v, w⟩
  simp only [ContinuousLinearMap.comp_apply, P.second, one_apply_eq_self]
  exact congrArg (P.pair v) (U.symm_apply_apply w)

private def liftRight (P : Split A H K) (U : Unitary H H) : Unitary K K where
  toFun := P.right.pull (unitaryOp U)
  invFun := P.right.pull (unitaryOp U.symm)
  left_inv := fun v => DFunLike.congr_fun (liftRight_inverse P U) v
  right_inv := fun v => DFunLike.congr_fun (liftRight_inverse P U.symm) v
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr (by
    rw [← pullAdjoint P.right.toOperation,
      show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
    exact liftRight_inverse P U)

/-- The original right displacement lifted to the full split carrier. -/
def releasedRightWeyl (P : Split A H K) (S : Sectors H) (a : Amp) : Unitary K K :=
  liftRight P (S.displacement a)

theorem releasedRightWeyl_apply (P : Split A H K) (S : Sectors H) (a : Amp) (v : K.E) :
    releasedRightWeyl P S a v = P.right.pull (unitaryOp (S.displacement a)) v := rfl

private theorem releasedRightWeyl_pair (P : Split A H K) (S : Sectors H)
    (a : Amp) (v : A.E) (w : H.E) :
    releasedRightWeyl P S a (P.pair v w) = P.pair v (S.displacement a w) :=
  P.second _ v w

/-- The inverse on this same carrier is the right Weyl with the opposite
physical amplitude. -/
theorem releasedRightWeyl_neg (P : Split A H K) (S : Sectors H) (a : Amp)
    (ha : Amplitude a) :
    (releasedRightWeyl P S a).symm = releasedRightWeyl P S (-a) := by
  apply unitaryOnTotal (pairTotal P)
  rintro ⟨v, w⟩
  apply (releasedRightWeyl P S a).injective
  rw [LinearIsometryEquiv.apply_symm_apply, releasedRightWeyl_pair, releasedRightWeyl_pair,
    S.displacement_inv ha]

private abbrev ValidWeylAmps := Set.range (fun a : ValidAmp => ampLp a.val)

private def representativeWeylAmp (ξ : ValidWeylAmps) : ValidAmp :=
  Classical.choose ξ.property

private theorem representativeWeylAmp_spec (ξ : ValidWeylAmps) :
    ampLp (representativeWeylAmp ξ).val = ξ.val :=
  Classical.choose_spec ξ.property

private theorem releasedRightWeyl_continuous (P : Split A H K) (S : Sectors H) :
    Continuous (fun q : ValidWeylAmps × K.E =>
      releasedRightWeyl P S (representativeWeylAmp q.1).val q.2) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  change Tendsto (fun p : ValidWeylAmps × K.E =>
    releasedRightWeyl P S (representativeWeylAmp p.1).val p.2) (𝓝 q)
    (𝓝 (releasedRightWeyl P S (representativeWeylAmp q.1).val q.2))
  apply unitary_tendsto_apply _ (continuous_snd.tendsto q)
  intro v
  refine unitary_tendsto_of_total (pairTotal P) _ _ ?_ v
  rintro ⟨x, w⟩
  simp only [releasedRightWeyl_pair]
  apply ((pairWith (swapLegs P) x).continuous.tendsto _).comp
  apply S.displacement_tendsto (fun p : ValidWeylAmps × K.E =>
    (representativeWeylAmp p.1).property) (representativeWeylAmp q.1).property _
  simpa only [representativeWeylAmp_spec, Function.comp_def] using
    (continuous_subtype_val.comp continuous_fst).tendsto q

/-- The actual right Weyl acts measurably on measurable sections whenever
the physical amplitude has a measurable momentum L² representative. -/
theorem releasedRightWeyl_aestronglyMeasurable {Z : Type} [MeasurableSpace Z]
    {μ : Measure Z} (P : Split A H K) (S : Sectors H)
    (a : Z → Amp) (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) μ)
    {v : Z → K.E} (hV : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun z => releasedRightWeyl P S (a z) (v z)) μ := by
  let : MeasurableSpace RealFrameAmbient := borel (RealFrameAmbient : Type)
  let : BorelSpace RealFrameAmbient := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let ξ (z : Z) : ValidWeylAmps := ⟨ampLp (a z), ⟨⟨a z, ha z⟩, rfl⟩⟩
  have hξ : AEStronglyMeasurable ξ μ := hAmp.aemeasurable.subtype_mk.aestronglyMeasurable
  have hMeas := (releasedRightWeyl_continuous P S).comp_aestronglyMeasurable (hξ.prodMk hV)
  refine hMeas.congr (ae_of_all _ fun z => ?_)
  have hRep : (representativeWeylAmp (ξ z)).val =ᵐ[volume] a z := by
    have h := frameRep_ampLp (representativeWeylAmp (ξ z)).property
    rw [representativeWeylAmp_spec] at h
    exact h.symm.trans (frameRep_ampLp (ha z))
  exact congrArg (fun U : Unitary H H => liftRight P U (v z))
    (S.displacement_congr (representativeWeylAmp (ξ z)).property (ha z) hRep)

/-- The fibrewise physical Weyl preserves the L² cost of the section. -/
theorem releasedRightWeyl_memLp {Z : Type} [MeasurableSpace Z]
    {μ : Measure Z} (P : Split A H K) (S : Sectors H)
    (a : Z → Amp) (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) μ)
    {v : Z → K.E} (hV : MemLp v 2 μ) :
    MemLp (fun z => releasedRightWeyl P S (a z) (v z)) 2 μ := by
  have hMeas := releasedRightWeyl_aestronglyMeasurable P S a ha hAmp hV.aestronglyMeasurable
  rw [memLp_iff]
  rwa [eLpNorm_congr_norm_ae hMeas hV.aestronglyMeasurable
    (ae_of_all _ fun z => (releasedRightWeyl P S (a z)).norm_map (v z))]

end QG.Scalar.Records
