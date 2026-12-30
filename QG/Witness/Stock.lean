import QG.Witness.IdleHistories
import QG.Construction.Elementary

/-! Descent through square presentations. The first event of a history is precisely the
operation, even when it has mass zero. Admission of equivalent requests is separate from
evaluation of the instrument. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Recognition Construction

variable {H K L : Hilbert} {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {n : ℕ}

theorem firstRead (I : Instrument H K X Y) (s : X) (ρ : State H)
    {D : Set Y} (hd : MeasurableSet D) (T : Op K) :
    (advance (initial s ρ) I).read (Set.univ ×ˢ D) T = ρ.read ((I.event s D).pull T) := by
  rw [advanceRectangle _ I .univ hd, setIntegral_univ]
  simp only [initial, integral_dirac]

theorem firstPrints (I : Instrument H K X Y) (P : Adaptive K (X × Y) L Z n)
    (s : X) (ρ : State H) :
    Prints I s ρ (((Adaptive.step I P).records ρ s).map (Prod.snd ∘ P.prior)) := by
  change Prints _ _ _ (((P.run (advance (initial s ρ) I)).law).map _)
  rw [← Measure.map_map measurable_snd P.priorMeasurable, P.marginal]
  refine ⟨⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩,
    fun D hd => ?_⟩
  have he : Prod.snd ⁻¹' D = (Set.univ : Set X) ×ˢ D := by ext x; simp
  have hp := firstRead I s ρ hd 1
  rw [Ensemble.readUnit] at hp
  rw [measureReal_def, Measure.map_apply measurable_snd hd, he]
  exact congrArg Complex.re hp

omit [StandardBorelSpace Y] in
/-- Equality outside a single null set, simultaneously for all bounded tests. -/
theorem Ensemble.sameOfReadings {V W : Ensemble K Y}
    (he : ∀ D, MeasurableSet D → ∀ T, V.read D T = W.read D T) :
    V.law = W.law ∧ ∀ᵐ y ∂V.law, SameState (V.state y) (W.state y) := by
  have hp : V.law = W.law := by
    apply finiteMeasureExt
    intro D hd
    apply Complex.ofReal_injective
    rw [← V.readUnit, ← W.readUnit, he D hd]
  have hT (T : Op K) : ∀ᵐ y ∂V.law, (V.state y).read T = (W.state y).read T := by
    have hi := W.integrable T
    rw [← hp] at hi
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (V.integrable T) hi
      fun D hd _ => ?_
    have h := he D hd T
    rwa [Ensemble.read, Ensemble.read, ← hp] at h
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ K.E
  let _ := Registration.countableBasisIndex b
  have hall : ∀ᵐ y ∂V.law, ∀ i j,
      (V.state y).read (matrixUnit b i j) = (W.state y).read (matrixUnit b i j) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => hT _
  exact ⟨hp, hall.mono fun _ hy => sameAtBasis b hy⟩

theorem Adaptive.conditionalPresentation (P : Adaptive H X K Y n) (s : X)
    {ρ σ : State H} (he : SameState ρ σ) :
    ∀ᵐ y ∂P.records ρ s, SameState ((P.output s ρ).state y) ((P.output s σ).state y) :=
  (Ensemble.sameOfReadings (V := P.output s ρ) (W := P.output s σ)
    (fun D hd T => (P.readings D hd T).same s he)).2

theorem Adaptive.jointPresentation (P : Adaptive H X K Y n) (s : X)
    {R : Type} [Countable R] {ρ σ : Density (Idle H R)}
    (he : ∀ i j T, block ρ i j T = block σ i j T) :
    (P.idle R).records ρ s = (P.idle R).records σ s ∧
    ∀ᵐ y ∂(P.idle R).records ρ s, SameState (H := joint K R)
      (((P.idle R).output s ρ).state y) (((P.idle R).output s σ).state y) :=
  ⟨(P.idle R).presentation (sameReadings.mp he) s,
    (P.idle R).conditionalPresentation s (sameReadings.mp he)⟩

variable {c : Constants} {x : Realized c}

/-- A change of square presentation preserves every conditional output
relation. For a non-global prescription, test admission at the actual
request before using this. -/
theorem stockDescent (r : Request x.H) {ρ σ : State x.H} (he : SameState ρ σ)
    (ok : Installed x {r with stock := ρ})
    (ha : Installed x {r with stock := ρ} ↔ Installed x {r with stock := σ})
    (P : Adaptive r.port ((ℕ × (ℕ → ℝ)) × r.outcome) L Z n) :
    x.Q.operation {r with stock := ρ} = some r.proposed ∧
    x.Q.operation {r with stock := σ} = some r.proposed ∧
    (∀ D, MeasurableSet D →
      let M := r.proposed.event r.history D
      M.probability ρ = M.probability σ ∧ (∀ T, ρ.read (M.pull T) = σ.read (M.pull T)) ∧
      ∀ τ, M.conditionalState ρ τ ↔ M.conditionalState σ τ) ∧
    (Adaptive.step r.proposed P).records ρ r.history =
      (Adaptive.step r.proposed P).records σ r.history := by
  refine ⟨ok,ha.mp ok,fun D _ => ?_,(Adaptive.step r.proposed P).presentation he _⟩
  let M := r.proposed.event r.history D
  have hp : M.probability ρ = M.probability σ := congrArg Complex.re (he _)
  exact ⟨hp,fun _ => he _,fun _ => by
    simp only [Operation.conditionalState, Operation.probability, he _]⟩

theorem elementaryStock (a : ElementaryInputs c) (r : Request a.witness.H)
    {ρ σ : State a.witness.H} (he : SameState ρ σ)
    (P : Adaptive r.port ((ℕ × (ℕ → ℝ)) × r.outcome) L Z n) :
    let μ := (Adaptive.step r.proposed P).records ρ r.history
    a.witness.Q.operation {r with stock := ρ} = some r.proposed ∧
    a.witness.Q.operation {r with stock := σ} = some r.proposed ∧
    μ = (Adaptive.step r.proposed P).records σ r.history ∧
    Prints r.proposed r.history ρ (μ.map (Prod.snd ∘ P.prior)) ∧
    Prints r.proposed r.history σ (μ.map (Prod.snd ∘ P.prior)) := by
  have h := alwaysInstalled (x := a.witness) a.realizes.1.2.2.2.1
  obtain ⟨hi,hj,_,hp⟩ := stockDescent (x := a.witness) r he (h _)
    (iff_of_true (h _) (h _)) P
  exact ⟨hi,hj,hp,firstPrints _ P _ ρ, hp.symm ▸ firstPrints _ P _ σ⟩

end QG.Witness
