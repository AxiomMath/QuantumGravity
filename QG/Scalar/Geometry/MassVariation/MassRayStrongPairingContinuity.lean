import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

/-! Continuity of compact weak pairings on the completed strong parameter
space, including increments outside the Schwartz comparison set. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace ENNReal BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private strongRayValue_eq auxValueSlot freeMetricValues_jets from
  QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private freeMetricValues from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private jet_continuous jet_zero_outside from QG.Scalar.Geometry.Dirichlet.PerturbNearby

@[reducible] private local instance strongPairingWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance strongPairingWeakInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- Continuity of a compactly restricted spatial integral over an
arbitrary metrizable parameter space. Compactness is needed in space. -/
private theorem compact_parametric_integral_continuous {X : Type*} [PseudoMetricSpace X]
    {F : X → Space3 → ℝ} (hF : Continuous (Function.uncurry F))
    {K : Set Space3} (hK : IsCompact K) :
    Continuous (fun z => ∫ x in K, F z x) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hf (w : X) : Continuous (F w) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hf z).continuousOn
  have htube : {p : X × Space3 | ‖F p.1 p.2‖ < M+1} ∈ (𝓝 z) ×ˢ (𝓝ˢ K) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    exact (isOpen_lt hF.norm continuous_const).mem_nhds
      ((hM x hx).trans_lt (lt_add_one _))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp htube
  refine continuousAt_of_dominated (μ := volume.restrict K) (bound := fun _ => M+1)
    (.of_forall fun w => (hf w).aestronglyMeasurable) ?_
    (integrableOn_const hK.measure_ne_top) ?_
  · filter_upwards [hU] with w hw
    rw [ae_restrict_iff' hK.measurableSet]
    exact .of_forall fun x hx => by
      have hPoint := hUV (show (w,x) ∈ U ×ˢ V from ⟨hw,subset_of_mem_nhdsSet hV hx⟩)
      exact (show ‖F w x‖ < M+1 from hPoint).le
  · exact .of_forall fun x => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem strongNativeAux_continuous (q : AuxiliarySlot) :
    Continuous (fun p : StrongRayParameter × Space3 =>
      auxiliarySlot (nativeAuxiliaryIncrement p.1.2) q p.2) := by
  simp only [nativeAuxiliaryIncrement_slot]
  exact ((dirichletValue 4).continuous.comp
    ((continuous_apply q).comp (continuous_snd.comp continuous_fst))).eval continuous_snd

private theorem strongNativeAux_partial_continuous (q : AuxiliarySlot) (i : Axis) :
    Continuous (fun p : StrongRayParameter × Space3 =>
      partialD (auxiliarySlot (nativeAuxiliaryIncrement p.1.2) q) i p.2) := by
  simp only [nativeAuxiliaryIncrement_slot, dirichletValue_partialD]
  exact ((dirichletValue 3).continuous.comp ((dirichletDeriv 5 i).continuous.comp
    ((continuous_apply q).comp (continuous_snd.comp continuous_fst)))).eval continuous_snd

private theorem strongRayValues_continuous {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (hA : Continuous (fun x => (baseDensityValues units y a x).coords)) :
    Continuous (fun p : StrongRayParameter × Space3 =>
      (baseDensityValues units (y + p.1.1 • w) (strongRayAuxiliary a p.1) p.2).coords) := by
  have he (p : StrongRayParameter × Space3) :=
    congrFun (strongRayValue_eq hy hw a p.1) p.2
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply] at he
  simp_rw [he]
  exact ((hA.comp continuous_snd).add ((continuous_fst.comp continuous_fst).smul
    (((freeMetricValues_jets hw).1.smooth 0).continuous.comp continuous_snd))).add
    (continuous_finsetSum _ fun q _ => (auxValueSlot q).continuous.comp (strongNativeAux_continuous q))

private theorem strongRayRate_continuous {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (ha : ∀ q : AuxiliarySlot, ContDiff ℝ 2 (auxiliarySlot a q)) (i : RateIndex) :
    Continuous (fun p : StrongRayParameter × Space3 =>
      (baseDensityRates units (y + p.1.1 • w) (strongRayAuxiliary a p.1) p.2).entry i) := by
  let b (z : StrongRayParameter) := nativeAuxiliaryIncrement z.2
  have hb (z : StrongRayParameter) (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (b z) q) := by
    change Differentiable ℝ (auxiliarySlot (nativeAuxiliaryIncrement z.2) q)
    rw [nativeAuxiliaryIncrement_slot]
    change Differentiable ℝ (⇑(scalarDerivativeBCF [] (by simp) (dirichletForget (by decide) (z.2 q))))
    exact (scalarDerivativeBCF_contDiff _).differentiable one_ne_zero
  have hab (z : StrongRayParameter) (q : AuxiliarySlot) :
      Differentiable ℝ (auxiliarySlot (strongRayAuxiliary a z) q) := by
    rw [auxiliarySlot_strongRayAuxiliary]
    exact ((ha q).differentiable (by decide)).add (hb z q)
  have hdiff (z : StrongRayParameter) (f : Function3) (hf : f ∈ auxFields (strongRayAuxiliary a z)) :
      Differentiable ℝ f := by
    simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl) | ⟨k,rfl⟩) | ⟨k,rfl⟩
    · exact hab z (false,none)
    · exact hab z (true,none)
    · exact hab z (false,some k)
    · exact hab z (true,some k)
  have he (z : StrongRayParameter) (x : Space3) :
      (baseDensityRates units (y + z.1 • w) (strongRayAuxiliary a z) x).entry i =
        freeMassRate y i x + z.1 * freeMassRate w i x +
          ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i *
            (partialD (auxiliarySlot a l.1) l.2 x + partialD (auxiliarySlot (b z) l.1) l.2 x) := by
    rw [baseDensityRates_eq_free_add (fun n => x_add (hy n) (x_smul _ (hw n))) (hdiff z),
      freeMassRate_affine hy hw]
    have h := congrFun (rateDirection_eq_sum (strongRayAuxiliary a z) i) x
    rw [h, Finset.sum_apply]
    apply congrArg ((freeMassRate y i x + z.1 * freeMassRate w i x) + ·)
    apply Finset.sum_congr rfl
    intro l _
    rw [auxiliarySlot_strongRayAuxiliary, Pi.smul_apply, smul_eq_mul]
    have hb' : Differentiable ℝ (auxiliarySlot (nativeAuxiliaryIncrement z.2) l.1) := hb z l.1
    simp only [partialD, fderiv_add (((ha l.1).differentiable (by decide)) x) (hb' x), add_apply, b]
  simp_rw [he]
  have hs (l : AuxiliarySlot × Axis) : Continuous (partialD (auxiliarySlot a l.1) l.2) :=
    (partialD_smooth (m := 1) (ha l.1) l.2).continuous
  exact (((freeMassRate_continuous hy i).comp continuous_snd).add
    ((continuous_fst.comp continuous_fst).mul ((freeMassRate_continuous hw i).comp continuous_snd))).add
    (continuous_finsetSum _ fun l _ => continuous_const.mul
      (((hs l).comp continuous_snd).add (strongNativeAux_partial_continuous l.1 l.2)))

/-- The original compact weak variation is continuous on the full strong
chart wherever the spatial determinant has a common positive interval. -/
theorem weakVariation_continuousOn_strongRay {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (ha : ∀ q : AuxiliarySlot, ContDiff ℝ 2 (auxiliarySlot a q))
    (hA : Continuous (fun x => (baseDensityValues units y a x).coords))
    {U : Set StrongRayParameter} {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hdet : ∀ z ∈ U, ∀ x, let d := (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).metric.det
      m ≤ d ∧ d ≤ M)
    (v : TestAux) (hv : compactAux v) :
    ContinuousOn (fun z : StrongRayParameter =>
      weakVariation units (y + z.1 • w) (strongRayAuxiliary a z) (testAux v)) U := by
  let V (z : StrongRayParameter) (x : Space3) := (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords
  let R (z : StrongRayParameter) (x : Space3) (i : RateIndex) :=
    (baseDensityRates units (y + z.1 • w) (strongRayAuxiliary a z) x).entry i
  have hV : Continuous (Function.uncurry V) := strongRayValues_continuous hy hw a hA
  have hR (i : RateIndex) : Continuous (fun p : StrongRayParameter × Space3 => R p.1 p.2 i) :=
    strongRayRate_continuous hy hw a ha i
  choose G hG hGe using fun i j : RateIndex => rateEntry_smooth_extension units i j hm hM
  choose H hH hHe using fun l : AuxiliarySlot => fun i j : RateIndex =>
    rateEntryVariation_smooth_extension units l i j hm hM
  let B (z : StrongRayParameter) (x : Space3) :=
    (∑ l : AuxiliarySlot, ∑ i, ∑ j, H l i j (V z x) * R z x i * R z x j *
      auxiliaryJet (testAux v) (.inl l) x) +
    (∑ l : AuxiliarySlot × Axis, ∑ i, ∑ j, G i j (V z x) *
      (rateGradientEntry l i * R z x j + R z x i * rateGradientEntry l j) *
      auxiliaryJet (testAux v) (.inr l) x)
  have hB : Continuous (Function.uncurry B) := by
    change Continuous (fun p : StrongRayParameter × Space3 => B p.1 p.2)
    apply Continuous.add
    · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ =>
          ((((hH l i j 0).continuous.comp hV).mul (hR i)).mul (hR j)).mul
            ((jet_continuous hv (.inl l)).comp continuous_snd)
    · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (((hG i j 0).continuous.comp hV).mul
          ((continuous_const.mul (hR j)).add ((hR i).mul continuous_const))).mul
            ((jet_continuous hv (.inr l)).comp continuous_snd)
  let K := auxiliarySupport (testAux v)
  have hK : IsCompact K := auxiliarySupport_compact hv
  refine (compact_parametric_integral_continuous hB hK).continuousOn.congr fun z hz => ?_
  change weakVariation units (y + z.1 • w) (strongRayAuxiliary a z) (testAux v) = ∫ x in K, B z x
  rw [weakVariation, ← integral_indicator hK.measurableSet]
  apply integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    have hre (W : DensityValues) : DensityValues.ofCoords W.coords = W := by cases W; rfl
    have hp := hm.trans_le (hdet z hz x).1
    have hg (i j : RateIndex) : G i j (V z x) =
        rateEntry units (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x) i j := by
      simpa only [V, hre] using hGe i j (V z x)
        (by simpa only [V, hre] using (hdet z hz x).1)
        (by simpa only [V, hre] using (hdet z hz x).2)
    have hh (l : AuxiliarySlot) (i j : RateIndex) : H l i j (V z x) =
        rateEntryVariation units (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x) l i j := by
      simpa only [V, hre] using hHe l i j (V z x)
        (by simpa only [V, hre] using (hdet z hz x).1)
        (by simpa only [V, hre] using (hdet z hz x).2)
    rw [densityJet_first_expand _ _ _ _ hp]
    simp only [B,R,hg,hh,auxiliaryJetAt]
  · rw [indicator_of_notMem hx]
    have hzero : auxiliaryJetAt (testAux v) x = 0 :=
      funext fun i => jet_zero_outside hx i
    rw [hzero, map_zero]

/-- The Schwartz comparison parameters are dense, with the real free
parameter and all eight completed auxiliary slots retained. -/
theorem dense_schwartzAuxiliaryParameters : Dense SchwartzAuxiliaryParameters := by
  let T (b : AuxiliarySlot → Test) := fun q => includeScalar 6 (b q)
  have hT : DenseRange T := DenseRange.piMap fun _ => dense_scalar 6
  have h := Dense.prod (dense_univ : Dense (univ : Set ℝ)) hT
  refine h.mono fun z hz => ?_
  obtain ⟨b,hb⟩ := hz.2
  exact ⟨b,fun q => congrFun hb.symm q⟩

/-- Equality of the completed residual's weak pairing with the canonical
variation extends from Schwartz increments to the whole open chart. -/
theorem strongResidual_pairing_extend {U : Set StrongRayParameter} (hU : IsOpen U)
    (F : StrongRayParameter → (AuxiliarySlot → ScalarCompletion 6)) (hF : ContinuousOn F U)
    (L : StrongRayParameter → ℝ) (hL : ContinuousOn L U) (v : TestAux)
    (hpair : ∀ z ∈ U, z ∈ SchwartzAuxiliaryParameters →
      ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ = L z) :
    ∀ z ∈ U, ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ = L z := by
  have hc : ContinuousOn (fun z => ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ) U :=
    (strongAuxiliaryForget.continuous.comp_continuousOn hF).inner continuousOn_const
  have he : Set.EqOn (fun z => ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ) L
      (U ∩ SchwartzAuxiliaryParameters) := fun z hz => hpair z hz.1 hz.2
  exact he.of_subset_closure hc hL inter_subset_left
    (dense_schwartzAuxiliaryParameters.open_subset_closure_inter hU)

end QG.Scalar.Geometry.Dirichlet
