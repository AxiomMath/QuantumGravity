import QG.Witness.Histories

/-! Marginalization commutes with every adaptive step and every event.
Use all joint blocks for amplification and a countable test family to
obtain one conditional marginal equality outside a null set. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {R X Y ι : Type} [Countable R]

omit [Countable R] in
theorem marginalIff {ρ : Density (Idle H R)} {τ : State H} :
    HasMarginal ρ τ ↔ ∀ T, ρ.read (amplify R T) = τ.read T := by
  simp only [HasMarginal, (sumBlocks _ _).tsum_eq, eq_comm]

theorem extendedTest (M : Operation H K) {ρ : Density (Idle H R)} {τ : State H}
    (h : HasMarginal ρ τ) (T : Op K) :
    ρ.read ((extendOp R M).pull (amplify R T)) = τ.read (M.pull T) := by
  have he (i : R) : ρ.read ((extendOp R M).pull (unitBlock i i T)) = block ρ i i (M.pull T) := by
    rw [extendedBlock,← readBlock]
    rfl
  rw [h]
  rcases (probabilityBounds (extendOp R M) ρ).1.eq_or_lt with hp | hp
  · simp only [← he, zeroProbability (extendOp R M) ρ hp.symm, tsum_zero]
  obtain ⟨σ,_,hs⟩ := conditionalOfPositive _ _ hp
  have hb (i : R) : block ρ i i (M.pull T) = (extendOp R M).probability ρ • block σ i i T := by
    rw [← he,hs,← readBlock]
    rfl
  rw [hs]
  simp_rw [hb]
  exact ((sumBlocks σ T).const_smul _).tsum_eq.symm

theorem sameAtBasis (b : HilbertBasis ι ℂ H.E) {ρ τ : State H}
    (h : ∀ i j, ρ.read (matrixUnit b i j) = τ.read (matrixUnit b i j)) : SameState ρ τ := by
  intro T
  apply tendsto_nhds_unique (densityLimit b ρ T)
  simpa only [compressRead,h] using densityLimit b τ T

variable [MeasurableSpace X] [MeasurableSpace Y]

def IsMarginal (V : Ensemble (joint H R) X) (W : Ensemble H X) : Prop :=
  V.law = W.law ∧ ∀ᵐ x ∂W.law, HasMarginal (V.state x) (W.state x)

theorem marginalOfEvents {V : Ensemble (joint H R) X} {W : Ensemble H X}
    (h : ∀ D, MeasurableSet D → ∀ T, V.read D (amplify R T) = W.read D T) :
    IsMarginal V W := by
  have he : V.law = W.law := by
    apply Measure.ext
    intro D hd
    have h1 := h D hd 1
    rw [show amplify R (1 : Op H) = 1 from ContinuousLinearMap.ext
      fun _ => lp.ext (funext fun _ => rfl), Ensemble.readUnit, Ensemble.readUnit] at h1
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (Complex.ofReal_injective h1)
  have hT (T : Op H) : ∀ᵐ x ∂W.law, (V.state x).read (amplify R T) = (W.state x).read T := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (he ▸ V.integrable _) (W.integrable T)
      fun D hd _ => ?_
    have hi := h D hd T
    rwa [Ensemble.read,Ensemble.read,he] at hi
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  have hall : ∀ᵐ x ∂W.law, ∀ i j, (V.state x).read (amplify R (matrixUnit b i j)) =
      (W.state x).read (matrixUnit b i j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hT _
  refine ⟨he,hall.mono fun x hx => ?_⟩
  obtain ⟨τ,hτ⟩ := marginalExists (V.state x)
  have hs : SameState τ (W.state x) :=
    sameAtBasis b fun i j => ((marginalIff.mp hτ _).symm.trans (hx i j))
  exact marginalIff.mpr fun T => (marginalIff.mp hτ T).trans (hs T)

variable [StandardBorelSpace X] [StandardBorelSpace Y]

theorem IsMarginal.next {V : Ensemble (joint H R) X} {W : Ensemble H X}
    (h : IsMarginal V W) (I : Instrument H K X Y) :
    IsMarginal (advance V (extendInstrument R I)) (advance W I) := by
  apply marginalOfEvents
  intro D hd T
  rw [advanceRead _ _ hd,advanceRead _ _ hd,h.1]
  apply integral_congr_ae
  filter_upwards [h.2] with x hx
  exact extendedTest _ hx T

variable {n : ℕ}

theorem Adaptive.idleResult (P : Adaptive H X K Y n)
    {V : Ensemble (joint H R) X} {W : Ensemble H X} (h : IsMarginal V W) :
    IsMarginal ((P.idle R).run V) (P.run W) := by
  induction P with
  | done => exact h
  | step I _ ih => exact ih (h.next I)

theorem Adaptive.idleRecords (P : Adaptive H X K Y n) (s : X)
    {ρ : Density (Idle H R)} {τ : State H} (h : HasMarginal ρ τ) :
    (P.idle R).records ρ s = P.records τ s ∧
    ∀ᵐ y ∂P.records τ s,
      HasMarginal (((P.idle R).output s ρ).state y) ((P.output s τ).state y) :=
  P.idleResult (V := initial s ρ) (W := initial s τ) ⟨rfl,ae_of_all _ fun _ => h⟩

end QG.Witness
