import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalAmplifiedAdditiveForm
import QG.Spectral.Translations
import QG.Witness.PlacedResolution

/-! Exact ordinary number reduction for continuous functions of the amplified spectrum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral QG.Witness
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private bbSub boundedSub boundedSmul from QG.Spectral.Continuous

variable {H : Hilbert} {hbar : ℝ}

/-- The original number projection on one occupation. -/
abbrev enclosureOccupation (F : Fock H hbar) (n : ℕ) : Op H :=
  F.number.P ({(n : ℝ)} : Set ℝ)

private theorem occupation_preserves_weightGraph (F : Fock H hbar)
    (A : PartialOp areaEnclosureScreenHilbert) (W : Spectrum H)
    (hGraph : coherentWeightGraph F A = (W.operator.graph : Set (H.E × H.E)))
    (n : ℕ) {x y : H.E} (hxy : Graph W.operator x y) :
    Graph W.operator (enclosureOccupation F n x) (enclosureOccupation F n y) := by
  let P := enclosureOccupation F n
  let M := Submodule.span ℂ {p | ∃ a b, Graph A a b ∧ p = (screenExp F a,screenExp F b)}
  let U : H.E × H.E →L[ℂ] H.E × H.E := P.prodMap P
  have hClosed : IsClosed (U ⁻¹' (W.operator.graph : Set (H.E × H.E))) :=
    (multClosed W freqMeas).preimage U.continuous
  have hle : M ≤ W.operator.graph.comap U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    change (screenExpOccupation F n a,screenExpOccupation F n b) ∈ (W.operator.graph : Set _)
    rw [← hGraph]
    exact coherentWeightGraph_occupation F A h n
  have hmem : (x,y) ∈ closure (M : Set _) := by
    change (x,y) ∈ coherentWeightGraph F A
    rw [hGraph]
    exact graphMem.mp hxy
  have hout := closure_minimal (show (M : Set _) ⊆ U ⁻¹' (W.operator.graph : Set _) from hle) hClosed hmem
  change (P x,P y) ∈ (W.operator.graph : Set _) at hout
  exact graphMem.mpr hout

private def occupationReflectionSymbol (n : ℕ) : ℝ → ℂ :=
  1 - (2 : ℂ) • ind ({(n : ℝ)} : Set ℝ)

private theorem occupationReflectionSymbol_bb (n : ℕ) : IsBoundedBorel (occupationReflectionSymbol n) :=
  bbSub bbOne (bbSmul _ (indBB (measurableSet_singleton _)))

private theorem occupationReflectionSymbol_unitary (n : ℕ) :
    star (occupationReflectionSymbol n) * occupationReflectionSymbol n = 1 := by
  funext x
  change star (1 - (2 : ℂ) * ({(n : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℂ)) x) *
       (1 - (2 : ℂ) * ({(n : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℂ)) x) = 1
  by_cases h : x ∈ ({(n : ℝ)} : Set ℝ)
  · rw [indicator_of_mem h]
    norm_num
  · rw [indicator_of_notMem h]
    norm_num

private def occupationReflection (F : Fock H hbar) (n : ℕ) : Unitary H H :=
  unitaryPhase F.number (occupationReflectionSymbol_bb n) (occupationReflectionSymbol_unitary n)

private theorem occupationReflection_apply (F : Fock H hbar) (n : ℕ) (v : H.E) :
    occupationReflection F n v = v - (2 : ℂ) • enclosureOccupation F n v := by
  change F.number.bounded (occupationReflectionSymbol n) v = _
  rw [occupationReflectionSymbol, boundedSub F.number bbOne (bbSmul _ (indBB (measurableSet_singleton _))),
    boundedOne, boundedSmul F.number _ (indBB (measurableSet_singleton _)),
    boundedInd F.number (measurableSet_singleton _)]

private theorem resolvent_commutes_of_preservesGraph (W : Spectrum H) (U : Unitary H H)
    (hU : ∀ {x y}, Graph W.operator x y → Graph W.operator (U x) (U y)) (v : H.E) :
    W.bounded (inverseShift id) (U v) = U (W.bounded (inverseShift id) v) := by
  have h := hU (inverseGraph W continuous_id v)
  have he := (graphResolvent W continuous_id _ _).mp h
  simpa only [map_add, map_smul, add_sub_cancel_right] using he

private theorem bounded_commutes_of_preservesGraph (W : Spectrum H) (U : Unitary H H)
    (hU : ∀ {x y}, Graph W.operator x y → Graph W.operator (U x) (U y))
    {f : ℝ → ℂ} (hf : Continuous f) (hfb : IsBoundedBorel f) (v : H.E) :
    W.bounded f (U v) = U (W.bounded f v) := by
  let W' := (placedPVM U W).spectral
  have hResolvent (x : H.E) : W'.bounded (inverseShift id) x = W.bounded (inverseShift id) x := by
    obtain ⟨y,rfl⟩ := U.surjective x
    rw [placedBounded U W (inverseBB continuous_id), carryAt,
      resolvent_commutes_of_preservesGraph W U hU]
  have hT := boundedContinuousLimits (A := fun _ : ℕ => W') (B := W) (l := atTop)
    (fun x => by rw [hResolvent]; exact tendsto_const_nhds) hf hfb (U v)
  have he := tendsto_nhds_unique (tendsto_const_nhds (x := W'.bounded f (U v))) hT
  rw [placedBounded U W hfb, carryAt] at he
  exact he.symm

/-- The physical occupation projection commutes with every bounded
continuous multiplier on the exact amplified spectrum. -/
theorem amplifiedOccupation_bounded_commutes (F : Fock H hbar)
    (A : PartialOp areaEnclosureScreenHilbert) (W : Spectrum H)
    (hGraph : coherentWeightGraph F A = (W.operator.graph : Set (H.E × H.E)))
    (n : ℕ) {f : ℝ → ℂ} (hf : Continuous f) (hfb : IsBoundedBorel f) (v : H.E) :
    W.bounded f (enclosureOccupation F n v) = enclosureOccupation F n (W.bounded f v) := by
  let U := occupationReflection F n
  have hU {x y} (hxy : Graph W.operator x y) : Graph W.operator (U x) (U y) := by
    rw [show U = occupationReflection F n from rfl, occupationReflection_apply, occupationReflection_apply]
    have hP := occupation_preserves_weightGraph F A W hGraph n hxy
    exact graphSub hxy (graphMem.mpr (W.operator.graph.smul_mem (2 : ℂ) (graphMem.mp hP)))
  have he := bounded_commutes_of_preservesGraph W U hU hf hfb v
  simp only [U, occupationReflection_apply, map_sub, map_smul] at he
  have h₂ := (sub_right_inj.mp he)
  exact (smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp h₂

end QG.Scalar.Laboratory.Enlargement
