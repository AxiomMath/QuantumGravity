import QG.Scalar.Measurements.NullFaces.Operators.FaceDamping
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

/-! A finite register preserves all tested matrix entries exactly. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Scalar.Laboratory QG.Scalar.Records
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Compression to a nonempty finite register followed by inclusion preserves
every matrix entry between the designated vectors. -/
theorem stationFiniteHead {H : Hilbert} [Nontrivial H.E] (s : Finset H.E) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (A : Channel (Dits n) H) (B : Channel H (Dits n)),
      ∀ u ∈ s, ∀ v ∈ s, ∀ T : Op H, ⟪u, B.pull (A.pull T) v⟫_ℂ = ⟪u, T v⟫_ℂ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H.E)
  let K := Submodule.span ℂ (↑(insert w s) : Set H.E)
  let _ : FiniteDimensional ℂ K := FiniteDimensional.span_finset ℂ (insert w s)
  let wK : K := ⟨w, Submodule.subset_span (Finset.mem_insert_self w s)⟩
  let _ : Nontrivial K := nontrivial_of_ne wK 0 (fun h => hw (congrArg Subtype.val h))
  obtain ⟨hn, I, hI⟩ := faceRegister_of_finite_subspace K
  let τ : State (Dits (Module.finrank ℂ K)) := stateAt (Classical.choice hn)
  have hFixed (a : H.E) (ha : a ∈ s) : I (I.toContinuousLinearMap.adjoint a) = a := by
    change projector I a = a
    rw [hI]
    exact K.starProjection_eq_self_iff.mpr (Submodule.subset_span (Finset.mem_insert_of_mem ha))
  refine ⟨_, hn, inclusionChannel I, inverseChannel I τ, ?_⟩
  intro u hu v hv T
  calc
    _ = ⟪u, (inverseChannel I τ).pull ((inclusionChannel I).pull T)
        (I (I.toContinuousLinearMap.adjoint v))⟫_ℂ := by rw [hFixed v hv]
    _ = ⟪I.toContinuousLinearMap.adjoint u,
        (inclusionChannel I).pull T (I.toContinuousLinearMap.adjoint v)⟫_ℂ := by
      rw [inverseChannel_on_range]
      exact (ContinuousLinearMap.adjoint_inner_left I.toContinuousLinearMap _ _).symm
    _ = ⟪u, T v⟫_ℂ := by
      rw [station_inclusion_pull]
      change ⟪I.toContinuousLinearMap.adjoint u,
        sandwich I.toContinuousLinearMap T (I.toContinuousLinearMap.adjoint v)⟫_ℂ = _
      rw [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap, hFixed u hu, hFixed v hv]

end QG.Scalar.Measurements.Stations
