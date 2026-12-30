import QG.Scalar.Integration.SlowRows.RegisteredSlowJoinAverage

/-! The exact physical symmetry preserves the join rule on the same
total-count windows. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private slowJoin_average from QG.Scalar.Integration.SlowRows.RegisteredSlowJoinAverage
open private fieldJoinProjection_transform fieldJoinProjection_pull_norm
  from QG.Scalar.Scattering.DatedPackets.FieldJoinProjection
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ}

private theorem slowJoin_conjugate {σ σ' : ℂ →+* ℂ}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (T : x.H.E ≃ₛₗᵢ[σ] x.H.E) (q : ℂ →+* ℂ) (hq : Continuous q)
    (hInner : ∀ u v, ⟪u, v⟫_ℂ = q ⟪T u, T v⟫_ℂ)
    {A B : Op x.H} (hA : SlowJoinRule x S L A)
    (hT : ∀ v, T (B v) = A (T v)) (τ : ℝ → ℝ)
    (hτ : Function.Involutive τ) (hProper : Tendsto τ (cocompact ℝ) (cocompact ℝ))
    (hFlight : ∀ t v, T (fieldFlight x (τ t) v) = fieldFlight x t (T v))
    (hJoin : ∀ r s u v, T (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (T u) (T v)))
    (hLow : ∀ r v, v ∈ orderedLow S r → T v ∈ orderedLow S r) :
    SlowJoinRule x S L B := by
  intro r s R hWindow hReserve u v z hu hv hBdd
  let a (t : ℝ) := T (u (τ t))
  let b (t : ℝ) := T (v (τ t))
  let d (t : ℝ) := T (z (τ t))
  have hAttach (u v : x.H.E) : T (fieldAttach S R u v) = fieldAttach S R (T u) (T v) := by
    simp only [fieldAttach_apply, hJoin]
  have hTest : ∃ C : ℝ, ∀ t, ‖d t‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBdd
    exact ⟨C, fun t => by simpa only [d, T.norm_map] using hC (τ t)⟩
  have hBase := hA r s R hWindow hReserve a b d
    (fieldJoinProjection_transform T τ hFlight hJoin hLow hu)
    (fieldJoinProjection_transform T τ hFlight hJoin hLow hv) hTest
  have hError (v u : x.H.E) :
      T (fieldJoinError S R B v u) = fieldJoinError S R A (T v) (T u) := by
    simp only [fieldJoinError, map_sub, hT, hAttach]
  have hLim := (hq.continuousAt.tendsto.comp hBase).comp hProper
  rw [map_zero] at hLim
  refine hLim.congr fun t => ?_
  simp only [Function.comp_apply, a, b, d, hτ t, ← hError, ← hInner]

private theorem slowJoin_unitary (T : Unitary x.H x.H)
    {A B : Op x.H} (hA : SlowJoinRule x S L A)
    (hT : ∀ v, T (B v) = A (T v))
    (hFlight : ∀ t v, T (fieldFlight x t v) = fieldFlight x t (T v))
    (hJoin : ∀ r s u v, T (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (T u) (T v)))
    (hLow : ∀ r v, v ∈ orderedLow S r → T v ∈ orderedLow S r) :
    SlowJoinRule x S L B :=
  slowJoin_conjugate T (RingHom.id ℂ) continuous_id
    (fun u v => (T.inner_map_map u v).symm) hA hT id
    (fun _ => rfl) tendsto_id hFlight hJoin hLow

private theorem slowJoin_Haar (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : SlowJoinRule x S L A) :
    SlowJoinRule x S L (wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
      (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) A) := by
  let V := wickVertexDyadic_physicalRotation S
  let B (g : Rotation) := pullOp (V g).symm A
  have hOrbit (g : Rotation) (u : x.H.E) : B g u = wickVertexDyadic_rotationOrbit V A u g := rfl
  have hB (g : Rotation) : SlowJoinRule x S L (B g) := by
    apply slowJoin_unitary (V g).symm hA
    · intro v
      rw [hOrbit]
      exact (V g).symm_apply_apply _
    · intro t v
      simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        (fieldWindowFlight_rotation S hF t g⁻¹ v).symm
    · intro r s u v
      simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        fieldWindowJoin_rotation S g⁻¹ r s u v
    · simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        (fieldWindowJoin_rotation_support S c.hbar g⁻¹).1
  refine slowJoin_average rotationHaar _ B (fun _ => ‖A‖) hB ?_ (integrable_const _) ?_ ?_
  · intro v
    simpa only [hOrbit] using wickVertexDyadic_rotation_integrable V
      (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) A v
  · exact fun g => fieldJoinProjection_pull_norm (V g).symm A
  · exact fun v => rfl

private theorem slowJoin_sign (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : SlowJoinRule x S L A) : SlowJoinRule x S L (wickVertexDyadic_signConjugate S A) :=
  slowJoin_unitary S.sign hA (fun v => S.sign_sq (A (S.sign v)))
    (fun t v => (fieldWindowFlight_sign S hF t v).symm)
    (fieldWindowJoin_sign S) (fieldWindowJoin_sign_support S c.hbar).1

private theorem slowJoin_mate (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : SlowJoinRule x S L A) : SlowJoinRule x S L (wickVertexDyadic_mateConjugate S A) :=
  slowJoin_conjugate S.mateEquiv (starRingEnd ℂ) continuous_star
    (fun u v => by change _ = conj ⟪S.mate u, S.mate v⟫_ℂ; rw [S.anti, Complex.conj_conj])
    hA (fun v => S.mate_sq (A (S.mate v))) (fun t => -t) neg_neg
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
    (fun t v => (fieldWindowFlight_mate S hF t v).symm)
    (fieldWindowJoin_mate S) (fieldWindowJoin_mate_support S c.hbar).1

/-- The normalized Haar, scalar-even and mate-odd projection preserves
the original count windows and allows any bounded dual test. -/
theorem SlowJoinRule.symmetry {A : Op x.H} (h : SlowJoinRule x S L A)
    (hF : x.F = S.fock c.hbar) : SlowJoinRule x S L (wickVertexDyadic_physicalSymmetry S A) := by
  have hR := slowJoin_Haar hF h
  have hEven := (hR.add (slowJoin_sign hF hR)).smul (2⁻¹ : ℂ)
  have hMate := (slowJoin_mate hF hEven).smul (-1 : ℂ)
  simpa only [wickVertexDyadic_physicalSymmetry, wickVertexDyadic_symmetryProjection,
    neg_one_smul, ← sub_eq_add_neg] using (hEven.add hMate).smul (2⁻¹ : ℂ)

end QG.Scalar.Integration.RegisteredSplitting
