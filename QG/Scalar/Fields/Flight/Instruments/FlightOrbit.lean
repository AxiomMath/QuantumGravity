import QG.Scalar.Fields.Flight.Instruments.FlightRotationCompact
import QG.Scalar.Fields.Operators.Continuity

/-! Enlarge compact test sets before choosing the physical fit. -/

noncomputable section

open Set
namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Binding FlightRotationCompact
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

set_option autoImplicit false

/-- All interpolations to zero and their proper spatial rotations. -/
def flightOrbit (K : Set Amp) : Set Amp :=
  {a | ∃ f ∈ K, ∃ s ∈ Icc (0:ℝ) 1, a = s • f} ∪
    {a | ∃ f ∈ K, ∃ g : VacancySO3, ∃ s ∈ Icc (0:ℝ) 1,
      a = s • transformAmp (wickVertexDyadic_restFrame g) f}

theorem flight_orbit {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) :
    IsCompact (ampLp '' flightOrbit K) ∧ (∀ f ∈ flightOrbit K, Amplitude f) ∧ K ⊆ flightOrbit K := by
  let F := fun p : ℝ × RealFrameAmbient => (p.1 : ℂ) • p.2
  have hc : Continuous F := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  have hs : ampLp '' {a : Amp | ∃ f ∈ K, ∃ s ∈ Icc (0:ℝ) 1, a = s • f} =
      F '' ((Icc (0:ℝ) 1) ×ˢ (ampLp '' K)) := by
    ext v
    constructor
    · rintro ⟨_,⟨f,hf,s,ht,rfl⟩,rfl⟩
      exact ⟨(s,ampLp f),⟨ht,mem_image_of_mem _ hf⟩,(ampLp_smul s (hValid f hf)).symm⟩
    · rintro ⟨⟨s,v⟩,⟨ht,⟨f,hf,rfl⟩⟩,rfl⟩
      exact ⟨s • f,⟨f,hf,s,ht,rfl⟩,ampLp_smul s (hValid f hf)⟩
  refine ⟨?_,?_,?_⟩
  · rw [flightOrbit,image_union,hs]
    exact ((isCompact_Icc.prod hK).image hc).union (flight_rotation_compact hK hValid)
  · rintro _ (⟨f,hf,s,_,rfl⟩ | ⟨f,hf,g,s,_,rfl⟩)
    · exact line_valid (hValid f hf) s
    exact line_valid (transform_valid _ (hValid f hf)) s
  · intro f hf
    exact Or.inl ⟨f,hf,1,⟨zero_le_one,le_rfl⟩,(one_smul ℝ _).symm⟩

end QG.Scalar.Fields
