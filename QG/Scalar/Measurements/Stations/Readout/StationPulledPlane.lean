import QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame
import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

/-! The generated algebra of pulled Weyls and the symplectic complement. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open private interval_generated_idem from QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
open private generatedStarAlgebra generatedStarAlgebra_coe from
  QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
open private markPull_adjoint markPull_commute from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame
open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

set_option autoImplicit false

/-- The pulled Weyl generators belong to their generated algebra with any
scalar prefactor. Weyls from the symplectic complement commute with that
whole algebra, including after the same pull and scalar multiplication. -/
theorem stationPulledPlane {c : Constants} {x : Realized c} (w : Field x)
    (U : Unitary x.H x.H) {α : Type} (f : α → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    let M := generated (Set.range fun i => pullOp U (unitaryOp (w.W (f i))))
    generated M = M ∧
      (∀ i, ∀ z : ℂ, z • pullOp U (unitaryOp (w.W (f i))) ∈ M) ∧
      (∀ g : Amp, Amplitude g → (∀ i, (pairAmp g (f i)).im = 0) →
        ∀ z : ℂ, z • pullOp U (unitaryOp (w.W g)) ∈ commutant M) := by
  intro M
  refine ⟨interval_generated_idem _, ?_, ?_⟩
  · intro i z
    let A : Algebra x.H := Set.range fun j => pullOp U (unitaryOp (w.W (f j)))
    have hA : pullOp U (unitaryOp (w.W (f i))) ∈ generatedStarAlgebra A := by
      change pullOp U (unitaryOp (w.W (f i))) ∈ (generatedStarAlgebra A : Set (Op x.H))
      rw [generatedStarAlgebra_coe]
      exact mem_generated_of_mem (Set.mem_range_self i)
    change z • pullOp U (unitaryOp (w.W (f i))) ∈ generated A
    rw [← generatedStarAlgebra_coe]
    exact (generatedStarAlgebra A).smul_mem hA z
  · intro g hg hPair z T hT
    have hComm : Commute (pullOp U (unitaryOp (w.W g))) T := by
      apply Commute.symm
      apply hT
      rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact markPull_commute U (fixed_mark_commute w hg (hf i) (hPair i))
      · simpa only [markPull_adjoint] using markPull_commute U
          (patch_adjoint_commute_left _ _ (fixed_mark_commute w hg (hf i) (hPair i)).symm).symm
    exact hComm.smul_left z


end QG.Scalar.Measurements.Stations
