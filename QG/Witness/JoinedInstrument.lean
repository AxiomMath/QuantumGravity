import QG.Witness.JoinedEvents

/-! Bundled adaptive composition on arbitrary standard Borel
records. The first marginal and every later conditional reading
refer to the same instrument. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel

variable {H K L : Hilbert} {S Y Z : Type}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (I : Instrument H K S Y) (J : Instrument K L (S × Y) Z)

theorem joinedFirst (s : S) (E : Set Y) (he : MeasurableSet E) :
    (joinedEvent I J s (Prod.fst ⁻¹' E)).pull 1 = (I.event s E).pull 1 := by
  apply operatorReadExt
  intro ρ
  rw [joinedEventRead I J (measurable_fst he),← outcomeRead I s ρ he]
  rw [show Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set Z) by ext p; simp]
  rw [twoReadings,advanceRectangle _ _ he .univ]
  simp only [controlled,J.total,Ensemble.read]

def joined : Instrument H L S (Y × Z) where
  event := joinedEvent I J
  total s := by simpa only [Set.preimage_univ,I.total] using joinedFirst I J s _ .univ
  countable s D hd ha ρ B := by
    have hr (i) := joinedEventRead I J (hd i) s ρ B
    simp only [hr,joinedEventRead I J (MeasurableSet.iUnion hd)]
    exact hasSum_integral_iUnion hd ha ((twoReadings I J s ρ).integrable B).integrableOn
  settings _ := joinedSetting I J

theorem joinedField {D : Set (Y × Z)} (hd : MeasurableSet D) (B : Op L) :
    FieldRead I (fun p => (nextEvent J D p).pull B) (fun s => ((joined I J).event s D).pull B) :=
  fun s ρ => (joinedEventRead I J hd s ρ B).trans (twoReadingsEq I J hd s ρ B)

theorem joinedLaw : Transport.joins I J (joined I J) := by
  refine ⟨joinedFirst I J,fun s ρ =>
    ⟨_,_,disintegration I s ρ,fun D hd B => ⟨?_,joinedField I J hd B s ρ⟩⟩⟩
  exact observedInt (outcome I s ρ) (controlled J (Prod.mk s) measurable_prodMk_left) hd B

end QG.Witness
