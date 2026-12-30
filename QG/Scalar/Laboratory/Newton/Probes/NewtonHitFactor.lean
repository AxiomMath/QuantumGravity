import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCoherent
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

/-! The finite selected occupation projection acts as a band operator
when its prescribed modes are all supported in the band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open private middleModes middleRemainder middleRemainder_pair middleCoefficient middleColumn_adjoint_coherent
  middleMode_pair_indicator middlePair_indicator_split from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenMiddle
open private remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private countMiddleOccupations countMiddleEmbedding from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private indicator_amp from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private wickOccupationCut from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private hitColumns from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem hit_cut_coherent_pair {H : Hilbert} (S : Sectors H) (m : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec f, newton_hit_occupation_cut S e he ho m (S.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f g - pairAmp (middleModes e f) (middleModes e g)) *
        ∑ a ∈ countMiddleOccupations m, conj (middleCoefficient e f a) * middleCoefficient e g a := by
  simp only [newton_hit_occupation_cut,wickOccupationCut,sum_apply,ContinuousLinearMap.comp_apply,
    inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let T := hitColumns S e he ho
  let V := countMiddleEmbedding T a
  change ⟪S.expVec f,V (V.adjoint (S.expVec g))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪(countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint (S.expVec f),
    (countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint (S.expVec g)⟫_ℂ = _
  rw [middleColumn_adjoint_coherent S e he ho a hf,middleColumn_adjoint_coherent S e he ho a hg]
  let u : T.rem.E := remainderCoherent e S (middleRemainder e he ho hf)
  let v : T.rem.E := remainderCoherent e S (middleRemainder e he ho hg)
  change ⟪middleCoefficient e f a • u,middleCoefficient e g a • v⟫_ℂ = _
  have h : ⟪u,v⟫_ℂ = Complex.exp (pairAmp f g - pairAmp (middleModes e f) (middleModes e g)) := by
    rw [← middleRemainder_pair e he ho hf hg]
    exact S.coherent_pair (middleRemainder e he ho hf).val.property
      (middleRemainder e he ho hg).val.property
  rw [inner_smul_right,inner_smul_left,h]
  ring

/-- The selected occupation cut acts only on the band factor of the
coherent pairing when all selected modes are supported in that band. -/
theorem newton_hit_occupation_cut_coherent_factor {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (m : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let S := completedSectors
    let P := newton_hit_occupation_cut S e he ho m
    ⟪S.expVec f,P (S.expVec g)⟫_ℂ =
      ⟪S.expVec (Vᶜ.indicator f),S.expVec (Vᶜ.indicator g)⟫_ℂ *
        ⟪S.expVec (V.indicator f),P (S.expVec (V.indicator g))⟫_ℂ := by
  dsimp only
  have hm (p : Amp) : middleModes e (V.indicator p) = middleModes e p := by
    simp only [middleModes, middleMode_pair_indicator e hs]
  have hc (p : Amp) (a : Occupation d) : middleCoefficient e (V.indicator p) a = middleCoefficient e p a := by
    simp only [middleCoefficient, middleMode_pair_indicator e hs]
  rw [hit_cut_coherent_pair e he ho completedSectors m hf hg,
    hit_cut_coherent_pair e he ho completedSectors m (indicator_amp hV hf) (indicator_amp hV hg),
    completedSectors.coherent_pair (indicator_amp hV.compl hf) (indicator_amp hV.compl hg),
    hm,hm,middlePair_indicator_split hV hf hg,add_sub_assoc,Complex.exp_add,mul_assoc]
  simp only [hc]

/-- The high selected occupation test lifts from a bounded operator on the
band itself and acts as the identity on the exterior tensor factor. -/
theorem newton_hit_occupation_tail_bandLift (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (m : ℕ) :
    ∃ K : Op (bandSpace c V), 1 - newton_hit_occupation_cut completedSectors e he ho m = bandLift c hV K := by
  let S := completedSectors
  let P := newton_hit_occupation_cut S e he ho m
  apply newton_hidden_coherent_bandLift c hV (1 - P)
  intro f g hf hg
  have hId : ⟪S.expVec f,S.expVec g⟫_ℂ =
      ⟪S.expVec (Vᶜ.indicator f),S.expVec (Vᶜ.indicator g)⟫_ℂ *
        ⟪S.expVec (V.indicator f),S.expVec (V.indicator g)⟫_ℂ := by
    rw [S.coherent_pair hf hg,
      S.coherent_pair (indicator_amp hV.compl hf) (indicator_amp hV.compl hg),
      S.coherent_pair (indicator_amp hV hf) (indicator_amp hV hg),
      middlePair_indicator_split hV hf hg,Complex.exp_add]
  have hCut := newton_hit_occupation_cut_coherent_factor e he ho hV hs m hf hg
  change ⟪S.expVec f,(1-P) (S.expVec g)⟫_ℂ =
    ⟪S.expVec (Vᶜ.indicator f),S.expVec (Vᶜ.indicator g)⟫_ℂ *
      ⟪S.expVec (V.indicator f),(1-P) (S.expVec (V.indicator g))⟫_ℂ
  simp only [sub_apply,one_apply_eq_self,inner_sub_right,mul_sub]
  rw [hId,hCut]

end QG.Scalar.Laboratory
