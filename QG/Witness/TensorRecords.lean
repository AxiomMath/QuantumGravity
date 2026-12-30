import QG.Witness.Split
import QG.ScalarModel.AdaptiveRead

/-! Retain the idle leg of arbitrary supplied splits, including all
its off-diagonal readings. Global input and output coordinates may
differ from the countable direct sums used for amplification. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K R P Q : Hilbert} {S Y ι : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]

private def sendOutput (V : Iso K Q) (M : Operation H K) : Operation H Q where
  pull := M.pull.comp (sandwich V.toContinuousLinearMap)
  cp n B h := M.cp n (fun i j => sandwich V.toContinuousLinearMap (B i j)) fun x => by
    simp only [sandwichEntry]
    exact h (V ∘ x)
  normal ρ := by
    obtain ⟨v,hs,hb,he⟩ := M.normal ρ
    refine ⟨V ∘ v,?_,?_,fun T => ?_⟩
    · simpa only [Function.comp_apply,V.norm_map] using hs
    · simpa only [Function.comp_apply,V.norm_map] using hb
    simp only [ContinuousLinearMap.comp_apply,he,sandwichEntry]
    rfl

private def betweenSystems (U : Iso P H) (V : Iso K Q) (I : Instrument H K S Y) :
    Instrument P Q S Y where
  event s E := feed (inclusionChannel U) (sendOutput V (I.event s E))
  total s := by
    have hv : sandwich V.toContinuousLinearMap 1 = 1 :=
      operatorDiag fun x => (sandwichEntry _ _ x x).trans (V.inner_map_map x x)
    change (inclusionChannel U).pull ((I.event s Set.univ).pull
      (sandwich V.toContinuousLinearMap 1)) = _
    rw [hv,I.total,(inclusionChannel U).total]
  countable s D hd ha ρ T := by
    obtain ⟨τ,he⟩ := channelState (inclusionChannel U) ρ
    simp only [feed,sendOutput,ContinuousLinearMap.comp_apply,he]
    exact I.countable s D hd ha τ _
  settings D hd ρ T := by
    obtain ⟨τ,he⟩ := channelState (inclusionChannel U) ρ
    simp only [feed,sendOutput,ContinuousLinearMap.comp_apply,he]
    exact I.settings D hd τ _

private theorem betweenEntry (U : Iso P H) (V : Iso K Q) (I : Instrument H K S Y)
    (s : S) (E : Set Y) (T : Op Q) (x y : P.E) :
    ⟪x,((betweenSystems U V I).event s E).pull T y⟫_ℂ =
    ⟪U x,(I.event s E).pull (sandwich V.toContinuousLinearMap T) (U y)⟫_ℂ := by
  change ⟪x,(inclusionChannel U).pull ((I.event s E).pull _) y⟫_ℂ = _
  simp only [inclusionChannel,twoBranch,add_apply,sandwichZero,add_zero,sandwichEntry]
  rfl

variable [Countable ι] (b : HilbertBasis ι ℂ R.E)

private theorem splitCoordinates (A : Split H R P) :
    ∃ U : Unitary P (joint H ι), ∀ x z, U (A.pair x z) = tensorVector b x z := by
  obtain ⟨U,hU⟩ := totalEquiv (pairTotal A) (tensorTotal H b) (by
    ext p q
    simp only [Matrix.gram_apply,A.inner,tensorInner])
  exact ⟨U,fun x z => hU (x,z)⟩

private theorem tensorEntry (M : Operation H K) (X : Op K) (U : Op R)
    (T : Op (joint K ι)) (hT : ∀ x y z w,
      ⟪tensorVector b x y,T (tensorVector b z w)⟫_ℂ = ⟪x,X z⟫_ℂ * ⟪y,U w⟫_ℂ)
    (x z : H.E) (y w : R.E) :
    ⟪tensorVector b x y,(extendOp ι M).pull T (tensorVector b z w)⟫_ℂ =
      ⟪x,M.pull X z⟫_ℂ * ⟪y,U w⟫_ℂ := by
  let k := Classical.choice (hasKraus M)
  have he (i : k.index) (v : H.E) (r : R.E) :
      amplify ι (k.V i) (tensorVector b v r) = tensorVector b (k.V i v) r :=
    lp.ext (funext fun j => map_smul (k.V i) ⟪b j,r⟫_ℂ v)
  apply (dilatedPair (H := joint H ι) (k.column ι) T (tensorVector b x y)
    (tensorVector b z w)).unique
  refine ((k.pair X x z).mul_right ⟪y,U w⟫_ℂ).congr_fun fun i => ?_
  change ⟪amplify ι (k.V i) (tensorVector b x y),
    T (amplify ι (k.V i) (tensorVector b z w))⟫_ℂ = _
  rw [he,he,hT]

omit [Countable ι] in
theorem retainsInstrument (A : Split H R P) (B : Split K R Q) (I : Instrument H K S Y) :
    ∃ V, Transport.retains A B I V := by
  obtain ⟨ι,d,_⟩ := exists_hilbertBasis ℂ R.E
  let _ := Registration.countableBasisIndex d
  obtain ⟨U,hU⟩ := splitCoordinates d A
  obtain ⟨W,hW⟩ := splitCoordinates d B
  refine ⟨betweenSystems U.toLinearIsometry W.symm.toLinearIsometry (extendInstrument ι I),
    fun s E _ X T => ?_⟩
  let Z := sandwich W.symm.toLinearIsometry.toContinuousLinearMap (B.left.pull X * B.right.pull T)
  have hz (x : K.E) (y : R.E) (z : K.E) (w : R.E) :
      ⟪tensorVector d x y,Z (tensorVector d z w)⟫_ℂ = ⟪x,X z⟫_ℂ * ⟪y,T w⟫_ℂ := by
    rw [← hW,← hW,sandwichEntry]
    change ⟪W.symm (W _),(B.left.pull X * B.right.pull T) (W.symm (W _))⟫_ℂ = _
    rw [W.symm_apply_apply,W.symm_apply_apply,mul_apply_eq_comp,B.second,B.first,B.inner]
  apply onTotal (pairTotal A)
  rintro ⟨z,w⟩
  apply eqByTotal (pairTotal A)
  rintro ⟨x,y⟩
  rw [betweenEntry]
  change ⟪U (A.pair x y),(extendOp ι (I.event s E)).pull Z (U (A.pair z w))⟫_ℂ = _
  rw [hU,hU,tensorEntry d _ X T Z hz,mul_apply_eq_comp,A.second,A.first,A.inner]

end QG.Witness
