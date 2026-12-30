import QG.Scalar.Integration.Splitting.RegisteredGroupActive
import QG.Scalar.Integration.Splitting.RegisteredGroupTransport
import QG.Scalar.Integration.Splitting.RegisteredGroupLift
import QG.Scalar.Integration.Splitting.RegisteredGroupCollision

/-! One-to-many replacements and their actual adjoints on the completed Fock sector.
`sp:I:qu:group-rules` and `sp:I:qu:outer-bands`. The raising direction always transports
the phase. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Scattering RegisteredSpeciesMotion
open ScalarConversion (spectatorFibres)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- With one incoming active leg all affected momenta belong to a
single positive group. In the reverse row either the spatial phase is
transported, possibly into the free orbit, or the fibre norm vanishes. -/
theorem groupConversion_pair {c : Constants} (x : Realized c) {k n : ℕ}
    (A : Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm (k+1)))
    (T : Lp ℂ 2 (dm (1+n)) →L[ℂ] Lp ℂ 2 (dm (k+1+n)))
    (hA : ∀ y, TransferMotion (.spatial y) c A)
    (hT : ∀ u, ∀ᵐ z ∂dm n, spectatorFibres (k+1) n (T u) z = A (spectatorFibres 1 n u z))
    (out : Bool) :
    FieldAction out (fieldFamilies x) (groupFamilies x) (hardFockCollision x.F T) ∧
      FieldAction out (fieldFamilies x) (groupFamilies x) (hardFockCollision x.F T.adjoint) := by
  constructor
  · apply groupCollision_field
    rintro π ⟨g, hp, hg, _⟩
    obtain ⟨X, ⟨hX, hx⟩, _⟩ := hp.1.2.1 ((0 : Fin 1).castAdd n)
    have hAll (j : Fin 1) : j.castAdd n ∈ X.1 := Subsingleton.elim (0 : Fin 1) j ▸ hx
    obtain ⟨ρ, hρ, he⟩ := groupOneTransport c (b := k+1) (by decide : 0 < 1)
      (Nat.succ_pos k) hp X hX hAll
    refine Or.inr ⟨ρ, ⟨g, hρ, hg⟩, groupLift_transport c A T hT π ρ ?_⟩
    exact groupActive_transport c A (fun _ => transferMotion_spatialCut c A hA) π ρ he
  · apply groupCollision_field
    intro π hp
    have hadj := groupSpectator_adjoint A T hT
    have hcut := fun B (hB : MeasurableSet B) => transferMotion_adjoint_spatialCut c A hA hB
    rcases groupSpatialTransport c (Nat.succ_pos k) (by decide : 0 < 1) hp with
      hac | ⟨ρ, hρ, he⟩
    · exact Or.inl (groupLift_decay c A.adjoint T.adjoint hadj π out fun w =>
        groupActive_decay c A.adjoint hcut π w (hac w) out)
    · exact Or.inr ⟨ρ, hρ, groupLift_transport c A.adjoint T.adjoint hadj π ρ
        (groupActive_transport c A.adjoint hcut π ρ he)⟩

end QG.Scalar.Integration.RegisteredSplitting
