import QG.Scalar.Measurements.Survey.Estimation.PilotPrediction

/-! Transfer the finite causal fits to the installed canonical pilot. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations.PilotPrediction

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm domain)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The installation uses the same family of arms, predictions, reference
pulse and terminal estimate as the prior prediction table. -/
structure Matches (D : PilotPrediction w P N L C) (T : PilotPlan w P N L C) : Prop where
  arms_eq : ∀ i r, T.arms i r = D.arms i (D.predict i r)
  carrier_eq : T.K = D.K
  bump_eq : T.h₀ = D.h₀
  predict_eq : T.predict = D.predict
  estimate_eq : T.estimate = D.estimate

variable {D : PilotPrediction w P N L C} {T : PilotPlan w P N L C}

theorem fit_eq_objective (hT : D.Matches T) (l : Fin 3) (r : Record) (β : Param) :
    fit D.S T r (leftArm l) (rightArm l) β =
      D.objective l (D.predict (leftArm l) r) (r (leftArm l)) (r (rightArm l)) β := by
  have hLeft := hT.arms_eq (leftArm l) r
  have hRight := (hT.arms_eq (rightArm l) r).trans
    (congrArg (D.arms (rightArm l)) (D.predict_pair l r))
  simp only [fit, QG.Canonical.Stations.phaseRead, rimDenominator, objective, armChord, hLeft, hRight,
    hT.carrier_eq, hT.bump_eq]

private theorem mem_domain (hT : D.Matches T) (l : Fin 3) (r : Record) (β : P.box) :
    β.val ∈ domain T l r ↔ D.inside l (D.predict (leftArm l) r) β := by
  exact ⟨fun h => by simpa only [inside, ← hT.predict_eq, ← hT.carrier_eq] using h.2,
    fun h => ⟨β.property, by simpa only [inside, hT.predict_eq, hT.carrier_eq] using h⟩⟩

/-- In the installed plan each exact minimum is a minimum for the canonical
`fit`, on the literal admissible part of the grid. -/
theorem literal_fit (hT : D.Matches T) (l : Fin 3) (r : Record) :
    D.y l r ∈ D.grid ∧ (D.y l r).val ∈ domain T l r ∧
      ∀ u ∈ D.grid, u.val ∈ domain T l r →
        fit D.S T r (leftArm l) (rightArm l) (D.y l r).val ≤ fit D.S T r (leftArm l) (rightArm l) u.val := by
  obtain ⟨hGrid, hInside, hMin⟩ := D.y_minimizes l r
  refine ⟨hGrid, (mem_domain hT l r _).2 hInside, fun u hu hdom => ?_⟩
  rw [fit_eq_objective hT, fit_eq_objective hT]
  exact hMin u hu ((mem_domain hT l r u).1 hdom)

/-- The prediction table supplies the grid, prefix, estimate and fit clauses
of `Calibrated`. The physical arm tests and the rank on each fitting domain
are separate inputs from the installed pilot. -/
theorem calibrated (hT : D.Matches T) (hN : 0 < N) {ε : ℝ}
    (hPhysical : ∀ i r, (T.authorized i r →
        Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) ∧
      pairedFlight D.S T i r ∧ (∀ β : P.box, returnedBand D.S T i r β) ∧
      (T.arms i r).sample = (T.arms i 0).sample ∧
      (i.val < 2 → ∀ β, QG.Canonical.Stations.rim D.S T i (T.arms i r) β ε))
    (hRank : ∀ r ∈ T.records, ∀ (l : Fin 3) (β : P.box), β.val ∈ domain T l r →
      let a := fun γ => (QG.Canonical.Stations.phase D.S P (T.arms (leftArm l) r) γ,
        QG.Canonical.Stations.phase D.S P (T.arms (rightArm l) r) γ)
      DifferentiableAt ℝ a β.val ∧ (fderiv ℝ a β.val).ker = ⊥) : Calibrated D.S T ε := by
  refine ⟨D.grid, D.y, pilotGrid_near hN D.rim, hPhysical, ?_⟩
  intro r hr
  refine ⟨congrFun hT.estimate_eq r, fun l => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hl
    have hPred := D.predict_left_eq_earlier l hl r
    have hPair := D.predict_pair l r
    rw [hT.predict_eq]
    exact ⟨hPred, hPair⟩
  · exact fun β hInside => hRank r hr l β ⟨β.property, hInside⟩
  · intro _
    obtain ⟨hGrid, hInside, hMin⟩ := literal_fit hT l r
    refine ⟨hGrid, hInside.2, fun u hu hdom => ?_⟩
    exact (hMin u hu ⟨u.property, hdom⟩).trans (le_add_of_nonneg_right (by positivity))

end QG.Scalar.Measurements.Stations.PilotPrediction
