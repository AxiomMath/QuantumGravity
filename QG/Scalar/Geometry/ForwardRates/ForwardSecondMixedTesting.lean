import QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual
import QG.Scalar.Geometry.Dirichlet.PerturbIntegration
import QG.Scalar.Geometry.Dirichlet.PerturbMixed
import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedLoad

/-! Compact testing of the literal differentiated canonical load. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private densityAtJet_first_sum from QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual
open private auxiliaryJet_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction
open private auxJet_eq_zero_off_support from QG.Scalar.Geometry.Dirichlet.PerturbMixed

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- Differentiating the physical canonical load coefficients against a
compact test agrees with differentiating the original weak variation. -/
theorem weak_variation_hasDerivAt_of_mixed_load_coefficients
    (c : Constants) (y w : Amp) (a : Aux) (f : ℝ → AuxiliaryJet → Function3)
    {r : ℝ} (hr : 0 < r) (v : TestAux) (hv : compactAux v)
    (hCont : ∀ i, ContinuousOn (fun p : ℝ × Space3 =>
      canonicalLoadCoefficient c (y + p.1 • w) a i p.2) (Icc (-r) r ×ˢ auxiliarySupport (testAux v)))
    (hCont' : ∀ i, ContinuousOn (fun p : ℝ × Space3 => f p.1 i p.2)
      (Icc (-r) r ×ˢ auxiliarySupport (testAux v)))
    (hDer : ∀ i x, x ∈ auxiliarySupport (testAux v) → ∀ s ∈ Icc (-r) r,
      HasDerivAt (fun z => canonicalLoadCoefficient c (y + z • w) a i x) (f s i x) s) :
    HasDerivAt (fun z : ℝ => weakVariation c (y + z • w) a (testAux v))
      (∫ x, ∑ i, f 0 i x * auxiliaryJet (testAux v) i x) 0 := by
  let K := auxiliarySupport (testAux v)
  have hK : IsCompact K := auxiliarySupport_compact hv
  let F (s : ℝ) (x : Space3) :=
    ∑ i, canonicalLoadCoefficient c (y + s • w) a i x * auxiliaryJet (testAux v) i x
  let D (s : ℝ) (x : Space3) := ∑ i, f s i x * auxiliaryJet (testAux v) i x
  have hJet (i : AuxiliaryJet) : Continuous (auxiliaryJet (testAux v) i) := auxiliaryJet_continuous hv i
  have hF : ContinuousOn (fun p : ℝ × Space3 => F p.1 p.2) (Icc (-r) r ×ˢ K) :=
    continuousOn_finsetSum Finset.univ fun i _ => (hCont i).mul ((hJet i).comp continuous_snd).continuousOn
  have hD : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (Icc (-r) r ×ˢ K) :=
    continuousOn_finsetSum Finset.univ fun i _ => (hCont' i).mul ((hJet i).comp continuous_snd).continuousOn
  have hFD (x : Space3) (hx : x ∈ K) (s : ℝ) (hs : s ∈ Icc (-r) r) :
      HasDerivAt (fun z => F z x) (D s x) s :=
    HasDerivAt.fun_sum fun i _ => (hDer i x hx s hs).mul_const _
  have h := compact_integral_hasDerivAt hK (t := 0) (by simp [hr]) hF hD hFD
  have hOff (x : Space3) (hx : x ∉ K) (i : AuxiliaryJet) : auxiliaryJet (testAux v) i x = 0 :=
    auxJet_eq_zero_off_support hx i
  have hFint (z : ℝ) : (∫ x in K, F z x) = weakVariation c (y + z • w) a (testAux v) := by
    rw [← integral_indicator hK.measurableSet]
    unfold weakVariation
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [densityAtJet_first_sum]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx]
      simp only [auxiliaryJetAt,hOff x hx,mul_zero,Finset.sum_const_zero]
  have hDint : (∫ x in K, D 0 x) = ∫ x, D 0 x := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [D,hOff x hx,mul_zero,Finset.sum_const_zero]
  rw [hDint] at h
  exact h.congr_of_eventuallyEq (.of_forall fun z => (hFint z).symm)

/-- Once the differentiated coefficient words have the order-two Lebesgue
price, the strong mixed load follows with its exact compact test pairings. -/
theorem canonical_mixed_load_of_order_two_coefficients
    (c : Constants) (y w : Amp) (a : Aux) (f : ℝ → AuxiliaryJet → Function3)
    {r B : ℝ} (hr : 0 < r)
    (hf : ∀ i, SpatialJetMemLp (loadExponent i) (f 0 i))
    (hB : ∀ l : Orders 2, ∀ i,
      lpNorm (spatialDerivative (f 0 i) (List.ofFn l.2)) (loadExponent i) volume ≤ B * xNorm 2 w)
    (hCont : ∀ i, ContinuousOn (fun p : ℝ × Space3 =>
      canonicalLoadCoefficient c (y + p.1 • w) a i p.2) (Icc (-r) r ×ˢ univ))
    (hCont' : ∀ i, ContinuousOn (fun p : ℝ × Space3 => f p.1 i p.2) (Icc (-r) r ×ˢ univ))
    (hDer : ∀ i x, ∀ s ∈ Icc (-r) r,
      HasDerivAt (fun z => canonicalLoadCoefficient c (y + z • w) a i x) (f s i x) s) :
    ∃ L : AuxiliarySlot → ScalarCompletion 2, ‖L‖ ≤ (‖radialAuxiliaryLoadAtOrder (m := 2)‖ * B) * xNorm 2 w ∧
      ∀ test : TestAux, compactAux test → HasDerivAt
        (fun z : ℝ => weakVariation c (y + z • w) a (testAux test))
        ⟪forwardStrongForget L, includeWeakAux test⟫_ℝ 0 := by
  obtain ⟨L,hL,hTest⟩ := radial_auxiliary_load_at_order_price (m := 2) (f 0) hf hB
  refine ⟨L,hL.trans_eq (mul_assoc _ _ _).symm,fun test ht => ?_⟩
  rw [hTest test ht]
  exact weak_variation_hasDerivAt_of_mixed_load_coefficients c y w a f hr test ht
    (fun i => (hCont i).mono (prod_mono_right (subset_univ _)))
    (fun i => (hCont' i).mono (prod_mono_right (subset_univ _))) (fun i x _ => hDer i x)

end QG.Scalar.Geometry.Dirichlet
