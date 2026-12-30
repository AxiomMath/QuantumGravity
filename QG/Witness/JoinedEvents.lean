import QG.Witness.FieldPull
import QG.Witness.Global

/-! A normal CP event on the product record, with settings in S.
The second event depends on the complete earlier outcome. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K L : Hilbert} {S Y Z : Type}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (I : Instrument H K S Y) (J : Instrument K L (S × Y) Z)

def nextEvent (D : Set (Y × Z)) (p : S × Y) : Operation K L :=
  J.event p (Prod.mk p.2 ⁻¹' D)

def twoReadings (s : S) (ρ : State H) : Ensemble L (Y × Z) :=
  advance (outcome I s ρ) (controlled J (Prod.mk s) measurable_prodMk_left)

variable {D : Set (Y × Z)} (hd : MeasurableSet D)
include hd

theorem nextMeasurable (B : Op L) (u v : K.E) :
    Measurable fun p => ⟪u,(nextEvent J D p).pull B v⟫_ℂ :=
  eventOnMeas J ((measurable_fst.snd.prodMk measurable_snd) hd) B u v

theorem twoReadingsEq (s : S) (ρ : State H) (B : Op L) :
    (twoReadings I J s ρ).read D B = ∫ y,
      Transport.nextReading J s (outcome I s ρ).state D B y ∂(outcome I s ρ).law :=
  advanceRead _ _ hd B

private theorem joinedExists :
    ∃ E : S → Operation H L,
      (∀ s ρ B, ρ.read ((E s).pull B) = (twoReadings I J s ρ).read D B) ∧
      ∀ (ρ : State H) B, Measurable fun s => ρ.read ((E s).pull B) := by
  let T (B : Op L) (p) := (nextEvent J D p).pull B
  choose A hA hb hm using fun B : Op L =>
    fieldPull I (T B) (nextMeasurable J hd B) (norm_nonneg B) (fun _ => pullNorm _ _)
  have he (s : S) (ρ : State H) (B : Op L) :
      ρ.read (A B s) = (twoReadings I J s ρ).read D B :=
    (hA B s ρ).trans (twoReadingsEq I J hd s ρ B).symm
  have ha (s : S) (B C) : A (B+C) s = A B s + A C s := by
    apply operatorReadExt
    intro ρ
    let V := twoReadings I J s ρ
    rw [readAdd,he,he,he]
    simp only [Ensemble.read,readAdd]
    exact integral_add (V.integrable B).integrableOn (V.integrable C).integrableOn
  have hs (s : S) (z : ℂ) (B) : A (z • B) s = z • A B s := by
    apply operatorReadExt
    intro ρ
    rw [readScale,he,he]
    simp only [Ensemble.read,readScale,integral_const_mul]
  let F (s) : Op L →ₗ[ℂ] Op H := ⟨⟨fun B => A B s,ha s⟩,hs s⟩
  refine ⟨fun s =>
    ⟨(F s).mkContinuous 1 (fun B => (hb B s).trans_eq (one_mul _).symm),?_,?_⟩,
    he,fun ρ B => hm B ρ⟩
  · intro n B hB
    exact fieldPositive (fun i j => T (B i j)) (fun i j => nextMeasurable J hd (B i j))
      (fun i j => ‖B i j‖) (fun _ _ _ => pullNorm _ _) (fun p => (nextEvent J D p).cp n B hB)
      (fun i j => A (B i j)) (fun i j => hA _) s
  intro ρ
  obtain ⟨v,hv,hb',hr⟩ := (twoReadings I J s ρ).eventNormal hd
  exact ⟨v,hv,hb',fun B => (he s ρ B).trans (hr B)⟩

omit hd in
def joinedEvent (s : S) (D : Set (Y × Z)) : Operation H L :=
  if h : MeasurableSet D then (joinedExists I J h).choose s else noOutput H L

theorem joinedEventRead (s : S) (ρ : State H) (B : Op L) :
    ρ.read ((joinedEvent I J s D).pull B) = (twoReadings I J s ρ).read D B := by
  rw [joinedEvent,dite_eq_left hd]
  exact (joinedExists I J hd).choose_spec.1 s ρ B

theorem joinedSetting (ρ : State H) (B : Op L) :
    Measurable fun s => ρ.read ((joinedEvent I J s D).pull B) := by
  simp only [joinedEvent,dite_eq_left hd]
  exact (joinedExists I J hd).choose_spec.2 ρ B

end QG.Witness
